#!/usr/bin/env python3
"""Verify the whole repository in one command:  python3 tools/verify.py

1. Repository rules: every .lean file under lean/P196 is a module of at least
   one registered project, no two files have identical content, the registry
   lists no missing module, and no source (outside comments and strings) uses
   sorry, admit, native_decide or declares an axiom, and none uses meta-programming that
   can bypass the kernel (debug options, run_cmd/run_elab, addDecl, implemented_by, unsafe, #eval, ...).
2. `lake build` of every module (Lean 4.19.0, pinned in lean/lean-toolchain), then
   lean4checker on every built module: the kernel re-checks every stored declaration
   (modules whose build output is unchanged since lean4checker last accepted them are
   skipped; see lean/.lake/kernel-replay-ok.json).
3. `#print axioms` for every registered endpoint; only propext,
   Classical.choice and Quot.sound are allowed (so no sorry, no custom axiom,
   no native_decide).
Exit status 0 means everything passed.

Add --report-json <path> to write source hashes and separate rule, build, kernel
replay and endpoint-audit outcomes. Interrupted runs remain explicitly incomplete.
--rules-only runs only the source/registry checks and explicitly reports that no
Lean compilation, kernel replay, or endpoint audit was performed.

Faster check of only what changed (what agents run before pushing):

    python3 tools/verify.py --changed            # compared with origin/main
    python3 tools/verify.py --changed <commit>   # compared with any commit

Step 1 still checks the whole repository (it takes seconds). Step 2 builds the
Lean files that are new or changed, every surviving file that imports a changed,
deleted or renamed module, and the imports needed by the selected axiom audits
(Lake also builds their dependencies). Step 3 audits projects containing those
files or whose registry entry changed. A change to the verifier, toolchain, Lake
configuration, dependency manifest or allowed-axiom policy requires a full check.

Source rules only (no compilation, kernel replay or endpoint audit):

    python3 tools/verify.py --rules-only
"""
import atexit, collections, datetime, hashlib, json, os, re, selectors, stat, subprocess, sys, tempfile
from lean_source import banned_matches, imports as source_imports, meta_matches, strip
from registry_fragments import RegistryError, decode_registry, fragment_paths, parse_fragment

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
print("[rules] reading registries and source files", flush=True)
REG = decode_registry(open(os.path.join(LEAN, "registry.json"), encoding="utf-8").read(), "lean/registry.json")
ALLOWED = set(REG["allowed_axioms"])
fail = []

# Optional durable evidence for the repository index. A report records the exact
# source snapshot and separates compilation, kernel replay, and endpoint audits;
# a partial or failed run must never be presented as a verified result.
REPORT_PATH = None
if "--report-json" in sys.argv:
    _i = sys.argv.index("--report-json")
    if len(sys.argv) <= _i + 1 or sys.argv[_i + 1].startswith("-"):
        sys.exit("--report-json requires an output path")
    REPORT_PATH = os.path.abspath(sys.argv[_i + 1])
REPORT = {
    "schema": 1,
    "started_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status": "incomplete",
    "phases": {},
}
def save_report():
    if REPORT_PATH is None: return
    REPORT["updated_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    REPORT["errors"] = list(fail)
    os.makedirs(os.path.dirname(REPORT_PATH), exist_ok=True)
    tmp = REPORT_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(REPORT, f, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, REPORT_PATH)
atexit.register(save_report)

# Registry fragments may be grouped by mathematical subject under registry.d/.
# Each has one explicit project contract; the legacy registry remains readable.
def load_fragments(read_text, names):
    out = {}
    for n in names:
        try:
            stem, entry = parse_fragment(read_text(n), n)
        except Exception as e:
            fail.append(str(e)); continue
        if stem in out:
            fail.append(f"Duplicate registered project: {stem} ({n})"); continue
        out[stem] = entry
    return out
_rd = os.path.join(LEAN, "registry.d")
try:
    _names = fragment_paths(_rd)
except RegistryError as e:
    fail.append(str(e)); _names = []
for _k, _v in load_fragments(lambda n: open(n, encoding="utf-8").read(), _names).items():
    if _k in REG["projects"]:
        fail.append(f"project {_k!r} is in both lean/registry.json and lean/registry.d/")
    REG["projects"][_k] = _v

CHANGED = "--changed" in sys.argv
RULES_ONLY = "--rules-only" in sys.argv
# BATCH_SIZE is the canonical option. Retain CHUNK_SIZE as a compatibility
# alias, but never silently ignore an invalid or conflicting resource limit.
_replay_sizes = {}
for _option in ("KERNEL_REPLAY_BATCH_SIZE", "KERNEL_REPLAY_CHUNK_SIZE"):
    if _option not in os.environ: continue
    try:
        _replay_sizes[_option] = int(os.environ[_option])
        if _replay_sizes[_option] <= 0: raise ValueError()
    except ValueError:
        fail.append(f"{_option} must be a positive integer")
        REPORT["status"] = "failed"
        sys.exit(f"{_option} must be a positive integer")
if len(set(_replay_sizes.values())) > 1:
    fail.append("KERNEL_REPLAY_BATCH_SIZE and KERNEL_REPLAY_CHUNK_SIZE must agree when both are set")
    REPORT["status"] = "failed"
    sys.exit(fail[-1])
batch_size = next(iter(_replay_sizes.values()), 25)
REPORT["kernel_replay_batch_size"] = batch_size
if CHANGED and RULES_ONLY:
    sys.exit("--rules-only cannot be combined with --changed")
BASE = None
if CHANGED:
    i = sys.argv.index("--changed")
    BASE = sys.argv[i + 1] if len(sys.argv) > i + 1 and not sys.argv[i + 1].startswith("-") else "origin/main"
    def git(*a):
        return subprocess.run(["git", "-C", ROOT, *a], capture_output=True, text=True)
    if git("rev-parse", "--verify", "-q", BASE + "^{commit}").returncode != 0:
        sys.exit(f"--changed: unknown base commit {BASE!r} (run git fetch first)")

# 1. repository rules
files = {}
for dp, _, fns in os.walk(os.path.join(LEAN, "P196")):
    for fn in fns:
        if fn.endswith(".lean"):
            p = os.path.join(dp, fn)
            mod = os.path.relpath(p, LEAN)[:-5].replace(os.sep, ".")
            files[mod] = hashlib.sha256(open(p, "rb").read()).hexdigest()
            if len(files) % 1000 == 0:
                print(f"[rules] hashed {len(files)} source files", flush=True)
registered = {m for p in REG["projects"].values() for m in p["modules"]}
for m in sorted(set(files) - registered):
    fail.append(f"unregistered Lean file: {m} (add it to a project in lean/registry.json or remove it)")
for m in sorted(registered - set(files)):
    fail.append(f"registered module has no file: {m}")
seen = {}
for m, h in files.items():
    if h in seen:
        fail.append(f"duplicate content: {m} == {seen[h]}")
    seen[h] = m
sources = {}
for _scan_index, m in enumerate(sorted(files), 1):
    src = strip(open(os.path.join(LEAN, *m.split(".")) + ".lean", encoding="utf-8").read())
    sources[m] = src
    for hit in banned_matches(src):
        line = src.count("\n", 0, hit.start()) + 1
        fail.append(f"{m}:{line}: forbidden '{hit.group(0).strip()}'")
    for hit in meta_matches(src):
        line = src.count("\n", 0, hit.start()) + 1
        fail.append(f"{m}:{line}: forbidden meta-programming '{hit.group(0).strip()}'")
    if _scan_index % 1000 == 0:
        print(f"[rules] scanned {_scan_index}/{len(files)} source files", flush=True)
print(f"[rules] {len(files)} Lean files, {len(REG['projects'])} projects, "
      f"{'OK' if not fail else str(len(fail)) + ' problem(s)'}", flush=True)
REPORT.update({
    "mode": "rules-only" if RULES_ONLY else ("changed" if CHANGED else "full"),
    "base": BASE,
    "toolchain": open(os.path.join(LEAN, "lean-toolchain")).read().strip(),
    "source_modules_sha256": dict(sorted(files.items())),
    "registry_sha256": hashlib.sha256(json.dumps(REG, sort_keys=True).encode()).hexdigest(),
    "registered_projects": len(REG["projects"]),
    "registered_endpoint_entries": sum(len(p["endpoints"]) for p in REG["projects"].values()),
    "allowed_axioms": sorted(ALLOWED),
})
REPORT["source_commit"] = subprocess.run(
    ["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
REPORT["verification_script_sha256"] = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
REPORT["verification_support_sha256"] = {
    name: hashlib.sha256(open(os.path.join(ROOT, "tools", name), "rb").read()).hexdigest()
    for name in ("lean_source.py", "registry_fragments.py")
}
REPORT["source_tree_sha256"] = hashlib.sha256(json.dumps({
    "modules": REPORT["source_modules_sha256"], "registry": REPORT["registry_sha256"],
    "toolchain": REPORT["toolchain"],
}, sort_keys=True).encode()).hexdigest()
REPORT["phases"]["rules"] = {"status": "failed" if fail else "passed", "errors": list(fail)}
save_report()
if fail:
    REPORT["status"] = "failed"
    for phase in ("build", "kernel_replay", "axioms"):
        REPORT["phases"][phase] = {"status": "not-run", "reason": "source-rule failure"}
    print("FAILED:\n  " + "\n  ".join(fail)); sys.exit(1)
if RULES_ONLY:
    REPORT["status"] = "passed"
    for phase in ("build", "kernel_replay", "axioms"):
        REPORT["phases"][phase] = {"status": "not-run", "reason": "rules-only mode"}
    print("SOURCE RULES PASSED (compilation, kernel replay and endpoint audit not run)")
    sys.exit(0)

def audit_batches(project):
    """The exact imports used by each endpoint audit, also needed by the build."""
    batches = collections.defaultdict(list)
    if project.get("endpoint_modules"):
        for endpoint in project["endpoints"]:
            batches[(project["endpoint_modules"][endpoint],)].append(endpoint)
    elif project["endpoints"]:
        batches[tuple(project["roots"])] = project["endpoints"]
    return batches

# which modules and projects to build and audit
targets, audit_projects = None, None
if CHANGED:
    # Keep deletions and both sides of a rename. An unchanged importer can be
    # broken by a removed source even when the removed registry entry is gone.
    delta = git("diff", "--name-only", "--no-renames", "-z", BASE, "--")
    untracked = git("ls-files", "--others", "--exclude-standard", "-z")
    if delta.returncode or untracked.returncode:
        sys.exit("--changed: cannot determine the complete changed file set")
    paths = set(filter(None, (delta.stdout + untracked.stdout).split("\0")))
    full_inputs = {"tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py", "lean/lean-toolchain", "lean/lakefile.toml",
                   "lean/lakefile.lean", "lean/lake-manifest.json"}
    full_reasons = sorted(paths & full_inputs)
    try:
        old_registry = decode_registry(git("show", f"{BASE}:lean/registry.json").stdout, f"{BASE}:lean/registry.json")
        old_reg = old_registry["projects"]
        if {k: v for k, v in old_registry.items() if k != "projects"} != \
           {k: v for k, v in REG.items() if k != "projects"}:
            full_reasons.append("registry policy")
    except Exception:
        old_reg = {}
        full_reasons.append("unreadable baseline registry")
    if not full_reasons:
        # Read historical fragments in one Git process, rather than spawning a
        # separate `git show` for each result on every documentation-only push.
        old_tree = git("ls-tree", "-r", "--name-only", "-z", BASE, "lean/registry.d")
        _old = [x for x in old_tree.stdout.split("\0") if x.endswith(".json")]
        try:
            if old_tree.returncode:
                raise ValueError("cannot list baseline registry fragments")
            contents = {}
            if _old:
                batch = subprocess.run(["git", "-C", ROOT, "cat-file", "--batch"],
                                       input="".join(f"{BASE}:{n}\n" for n in _old).encode(),
                                       capture_output=True, check=True)
                pos = 0
                for n in _old:
                    end = batch.stdout.index(b"\n", pos)
                    header = batch.stdout[pos:end].split()
                    if len(header) != 3 or header[1] != b"blob":
                        raise ValueError(f"missing baseline registry fragment: {n}")
                    size = int(header[2]); pos = end + 1
                    contents[n] = batch.stdout[pos:pos + size].decode("utf-8")
                    pos += size + 1
            _fail_before = len(fail)
            old_reg.update(load_fragments(contents.__getitem__, _old))
            if len(fail) != _fail_before:
                del fail[_fail_before:]
                raise ValueError("invalid baseline registry fragments")
        except Exception:
            full_reasons.append("unreadable baseline registry fragments")
    if full_reasons:
        print(f"[changed] against {BASE}: full verification required by " + ", ".join(full_reasons), flush=True)
        CHANGED = False
        REPORT["full_check_reasons"] = full_reasons
    else:
        changed = {p[len("lean/"):-5].replace("/", ".") for p in paths
                   if p.startswith("lean/P196/") and p.endswith(".lean")}
        importers = collections.defaultdict(set)
        for m, src in sources.items():
            for dep in source_imports(src):
                importers[dep].add(m)
        affected, todo = set(), list(changed)
        while todo:
            m = todo.pop()
            if m in affected: continue
            affected.add(m); todo.extend(importers[m])
        targets = affected & set(files)
        audit_projects = {n for n, p in REG["projects"].items()
                          if set(p["modules"]) & targets or old_reg.get(n) != p}
        # An audited project may have independent roots outside the changed import closure.
        # Build and replay those imports too: a restored cache need not contain them.
        targets.update(m for n in audit_projects for roots in audit_batches(REG["projects"][n]) for m in roots)
        print(f"[changed] against {BASE}: {len(changed & set(files))} new/changed Lean file(s), "
              f"{len(changed - set(files))} removed module(s); building {len(targets)} module(s); "
              f"auditing {len(audit_projects)} project(s)", flush=True)

# A changed-input fallback is a full run in both the console and durable receipt.
REPORT["mode"] = "changed" if CHANGED else "full"
save_report()

MAX_NATIVE_BUILD_STREAM_BYTES = 16 * 1024 * 1024


def capture_native_build(argv, cwd, directory):
    """Keep the complete fixed Lake build stdout/stderr, or fail with explicit prefixes."""
    directory = os.path.abspath(directory)
    if os.path.realpath(directory) != directory:
        raise ValueError("Native stream directory traverses a symlink")
    info = os.stat(directory, follow_symlinks=False)
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid():
        raise ValueError("Native stream directory is not an owned regular directory")
    names = {"stdout": "native-build.stdout", "stderr": "native-build.stderr"}
    chunks = {name: bytearray() for name in names}
    streams, selector, process = {}, selectors.DefaultSelector(), None
    errors, overflow, total, returncode = [], False, 0, None
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    try:
        for name, leaf in names.items():
            fd = os.open(os.path.join(directory, leaf),
                         os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
            streams[name] = os.fdopen(fd, "wb")
        # Keep the existing outer phase's session so its descendant cleanup still applies.
        process = subprocess.Popen(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        for name in names:
            pipe = getattr(process, name)
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, name)
        while selector.get_map():
            for key, _events in selector.select(0.2):
                block = os.read(key.fileobj.fileno(), 65536)
                if not block:
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                remaining = MAX_NATIVE_BUILD_STREAM_BYTES - total
                kept = block[:remaining]
                streams[key.data].write(kept)
                chunks[key.data].extend(kept)
                total += len(kept)
                if len(block) > remaining:
                    overflow = True
                    raise ValueError("Native build stream bound exceeded; retained bytes are prefixes")
        returncode = process.wait(timeout=5)
    except Exception as error:
        errors.append({"type": type(error).__name__, "message": str(error)})
    finally:
        for key in list(selector.get_map().values()):
            selector.unregister(key.fileobj)
            key.fileobj.close()
        selector.close()
        if process is not None:
            try:
                if process.poll() is None:
                    process.kill()
                returncode = process.wait(timeout=5)
            except Exception as error:
                errors.append({"type": type(error).__name__, "message": str(error)})
        for stream in streams.values():
            try:
                stream.flush()
                os.fsync(stream.fileno())
            except Exception as error:
                errors.append({"type": type(error).__name__, "message": str(error)})
            finally:
                stream.close()
    outputs = {}
    for name, body in chunks.items():
        data = bytes(body)
        outputs[name] = {"path": names[name], "bytes": len(data),
                         "sha256": hashlib.sha256(data).hexdigest(),
                         "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
    complete = not errors and not overflow and set(streams) == set(names) and type(returncode) is int
    receipt = {
        "schema": "p196.native-build.complete-streams.v1",
        "status": "COMPLETE_NATIVE_BUILD_STREAMS" if complete else "FAILED_INCOMPLETE_NATIVE_BUILD_STREAMS",
        "argv": list(argv), "argv_exact": True, "cwd": os.path.abspath(cwd),
        "started_at": started, "finished_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "process_started": process is not None, "returncode": returncode,
        "maximum_combined_bytes": MAX_NATIVE_BUILD_STREAM_BYTES, "retained_bytes": total,
        "complete": complete, "overflow": overflow, "errors": errors,
        "streams": outputs, "native_acceptance": False,
        "scope": "Exact Lake build process streams; the unchanged outer phase owns time and descendant cleanup."}
    raw = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode()
    fd = os.open(os.path.join(directory, "native-build-capture.json"),
                 os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return subprocess.CompletedProcess(argv, returncode, bytes(chunks["stdout"]), bytes(chunks["stderr"])), receipt


# 2. build
# Lake runs one lean process per thread of LEAN_NUM_THREADS (default: every core). A single file may
# need several GB, so by default run at most one file per 8 GB of RAM (set LEAN_NUM_THREADS to override).
def ram_gb():
    try:
        if sys.platform == "darwin":
            return int(subprocess.run(["sysctl", "-n", "hw.memsize"], capture_output=True, text=True).stdout) / 2**30
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
    except Exception:
        return 8
os.environ.setdefault("LEAN_NUM_THREADS", str(max(1, min(os.cpu_count() or 1, int(ram_gb() // 8)))))
print(f"[build] up to {os.environ['LEAN_NUM_THREADS']} Lean file(s) at a time", flush=True)
REPORT["requested_build_modules"] = sorted(targets) if targets is not None else sorted(files)
REPORT["requested_audit_projects"] = sorted(audit_projects) if audit_projects is not None else sorted(REG["projects"])
if REPORT_PATH:
    REPORT["compiler_version"] = subprocess.run(
        ["lake", "env", "lean", "--version"], cwd=LEAN, capture_output=True, text=True).stdout.strip()
build_capture = None
if targets is not None and not targets:
    r = subprocess.CompletedProcess([], 0, "", "")
elif REPORT_PATH:
    r, build_capture = capture_native_build(
        ["lake", "build", *sorted(targets or [])], LEAN, os.path.dirname(REPORT_PATH))
    sys.stdout.buffer.write(r.stdout); sys.stdout.buffer.flush()
    sys.stderr.buffer.write(r.stderr); sys.stderr.buffer.flush()
    r.stdout, r.stderr = r.stdout.decode("utf-8"), r.stderr.decode("utf-8")
else:
    r = subprocess.run(["lake", "build", *sorted(targets or [])], cwd=LEAN, capture_output=True, text=True)
    sys.stdout.write(r.stdout); sys.stderr.write(r.stderr)
if build_capture is not None and not build_capture["complete"]:
    fail.append("lake build output capture is incomplete")
if "declaration uses 'sorry'" in r.stdout + r.stderr:
    fail.append("build reports a declaration that uses sorry")
if r.returncode != 0 or (build_capture is not None and not build_capture["complete"]):
    fail.append("lake build failed")
    REPORT["status"] = "failed"
    REPORT["phases"]["build"] = {"status": "failed", "returncode": r.returncode,
                                  "diagnostic_tail": (r.stdout + r.stderr)[-8000:],
                                  "complete_streams": build_capture}
    print("\n".join(fail)); sys.exit(1)
print("[build] OK", flush=True)
REPORT["phases"]["build"] = {"status": "passed", "returncode": r.returncode,
                              "selected_module_count": len(REPORT["requested_build_modules"]),
                              "complete_streams": build_capture}
save_report()

# 2b. kernel replay: lean4checker re-checks every declaration stored in each built module with the
# kernel, so a declaration that was added without kernel checking (a meta-programming trick that
# `#print axioms` does not see) is rejected. Built once from the tag matching lean/lean-toolchain.
def lean4checker():
    """Command prefix that runs lean4checker on module names, or None if it cannot run here.
    Uses the compiled binary; if that cannot start (e.g. new macOS rejects binaries linked by the
    toolchain's linker: 'dyld: __DATA_CONST segment missing SG_READ_ONLY flag'), runs the same
    program in Lean's interpreter (`lean --run`), which needs no linking. LEAN4CHECKER overrides."""
    if os.environ.get("LEAN4CHECKER"): return ["lake", "env", os.environ["LEAN4CHECKER"]], {}
    tag = open(os.path.join(LEAN, "lean-toolchain")).read().strip().split(":")[-1]
    d = os.path.join(LEAN, ".lake", "lean4checker")
    if not os.path.isdir(d):
        subprocess.run(["git", "-c", "advice.detachedHead=false", "clone", "-q", "--depth", "1", "--branch", tag,
                        "https://github.com/leanprover/lean4checker", d], check=True)
    subprocess.run(["lake", "build", "Lean4Checker"], cwd=d, check=True, capture_output=True)
    subprocess.run(["lake", "build", "lean4checker"], cwd=d, capture_output=True)
    exe = os.path.join(d, ".lake", "build", "bin", "lean4checker")
    # smoke test on a small core module (no arguments would mean "check the whole project")
    if os.path.exists(exe) and subprocess.run(["lake", "env", exe, "Init.Prelude"], cwd=LEAN,
                                              capture_output=True).returncode == 0:
        return ["lake", "env", exe], {}
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, LEAN_PATH=lp + os.pathsep + os.path.join(d, ".lake", "build", "lib", "lean"))
    cmd = ["lean", "--run", os.path.join(d, "Main.lean")]
    if subprocess.run(cmd + ["Init.Prelude"], cwd=LEAN, env=env, capture_output=True).returncode == 0:
        print("[kernel replay] compiled lean4checker cannot start here; using the interpreter (lean --run)", flush=True)
        return cmd, env
    return None, None
check_mods = sorted(targets) if targets is not None else sorted(files)
# Replay ledger: a module whose .olean and Lake trace (which covers its source and all its imports)
# are byte-identical to the last time lean4checker accepted it is not replayed again. The ledger lives
# in lean/.lake, which CI caches even after a timeout, so a full replay that does not fit in one run
# continues where the previous run stopped instead of starting over.
LEDGER = os.path.join(LEAN, ".lake", "kernel-replay-ok.json")
TOOLCHAIN = open(os.path.join(LEAN, "lean-toolchain")).read().strip()
def replay_key(m):
    base = os.path.join(LEAN, ".lake", "build", "lib", "lean", *m.split("."))
    try:
        h = hashlib.sha256(TOOLCHAIN.encode())
        with open(base + ".olean", "rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""): h.update(block)
        if os.path.exists(base + ".trace"):
            h.update(open(base + ".trace", "rb").read())
        return h.hexdigest()
    except OSError:
        return None
try:
    ledger = json.load(open(LEDGER))
except Exception:
    ledger = {}
keys = {m: replay_key(m) for m in check_mods}
todo_mods = [m for m in check_mods if keys[m] is None or ledger.get(m) != keys[m]]
_replay_fail_before = len(fail)
replay_incomplete = 0
if check_mods:
    print(f"[kernel replay] {len(check_mods)} module(s); {len(check_mods) - len(todo_mods)} unchanged since "
          f"lean4checker last accepted them; {len(todo_mods)} to re-check", flush=True)
if todo_mods:
    import concurrent.futures, time
    cmd, env = lean4checker()
    if cmd is None:
        fail.append("lean4checker could not be started on this machine (neither compiled nor interpreted); "
                    "kernel replay NOT done")
    else:
        # lean4checker is one single-threaded process per chunk; run several at once (default: one per
        # core, at most one per 4 GB of RAM; KERNEL_REPLAY_JOBS overrides).
        jobs = int(os.environ.get("KERNEL_REPLAY_JOBS") or max(1, min(os.cpu_count() or 1, int(ram_gb() // 4))))
        # KERNEL_REPLAY_BUDGET_MIN: stop starting new chunks after this many minutes, so the run ends
        # (and saves the ledger) before an outer timeout kills it. Unset = no limit.
        budget = float(os.environ.get("KERNEL_REPLAY_BUDGET_MIN") or 0) * 60
        t0 = time.time()
        def save_ledger():
            tmp = LEDGER + ".tmp"
            json.dump(ledger, open(tmp, "w"), sort_keys=True); os.replace(tmp, LEDGER)
        def replay(mods):
            if budget and time.time() - t0 > budget: return mods, None, "skipped: time budget used up"
            out = subprocess.run(cmd + mods, cwd=LEAN, env=env or None, capture_output=True, text=True)
            return mods, out.returncode, (out.stdout + out.stderr).strip()
        # Heavy archive modules can retain large imported environments. A fresh
        # checker process per module releases that memory between certificates.
        chunks = [todo_mods[i:i + batch_size] for i in range(0, len(todo_mods), batch_size)]
        bad_chunks, done, last = [], 0, 0.0
        print(f"[kernel replay] {len(chunks)} chunk(s) of up to {batch_size} modules, {jobs} at a time"
              + (f", budget {budget / 60:g} min" if budget else ""), flush=True)
        with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
            for fut in concurrent.futures.as_completed([ex.submit(replay, c) for c in chunks]):
                mods, rc, text = fut.result()
                if rc is None: replay_incomplete += len(mods); continue
                if rc != 0: bad_chunks.append(mods)
                else:
                    for m in mods:
                        if keys[m]: ledger[m] = keys[m]
                    save_ledger()
                done += len(mods)
                if time.time() - last > 60 or done == len(todo_mods):
                    last = time.time()
                    print(f"[kernel replay] {done}/{len(todo_mods)} re-checked, {(last - t0) / 60:.1f} min", flush=True)
        # a failing chunk stops at its first problem: re-check its modules one by one to list all of them
        with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
            for mods, rc, text in ex.map(lambda m: replay([m]), [m for c in bad_chunks for m in c]):
                if rc is None: replay_incomplete += 1
                elif rc != 0: fail.append(f"lean4checker rejects {mods[0]}: {text[-300:]}")
                elif keys[mods[0]]: ledger[mods[0]] = keys[mods[0]]
        save_ledger()
        if replay_incomplete:
            fail.append(f"kernel replay incomplete: {replay_incomplete} module(s) not re-checked within the "
                        f"{budget / 60:g}-minute budget; progress is saved in lean/.lake and the next run continues")
        print(f"[kernel replay] {len(todo_mods) - replay_incomplete} module(s) re-checked by lean4checker "
              f"in {(time.time() - t0) / 60:.1f} min", flush=True)
REPORT["phases"]["kernel_replay"] = {
    "status": "failed" if len(fail) > _replay_fail_before else "passed",
    "module_count": len(check_mods),
    "batch_size": batch_size,
    "accepted_unchanged_count": len(check_mods) - len(todo_mods),
    "requested_replay_count": len(todo_mods),
    "incomplete_count": replay_incomplete,
    "accepted_module_keys": {m: keys[m] for m in check_mods if keys[m] and ledger.get(m) == keys[m]},
    "errors": fail[_replay_fail_before:],
}
save_report()

# 3. axiom audit
# names may contain ' (e.g. value_lt'), so match up to the last "' depends" / "' does not" on the line
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
total = 0
_axiom_fail_before = len(fail)
REPORT["endpoint_audits"] = {}
with tempfile.TemporaryDirectory() as td:
    for name, p in sorted(REG["projects"].items()):
        if audit_projects is not None and name not in audit_projects: continue
        eps = p["endpoints"]
        if not eps: continue
        # one audit file per root set; drafts audit each module on its own (versions may clash if imported together)
        batches = audit_batches(p)
        got = {}
        for i, (roots, bes) in enumerate(sorted(batches.items())):
            src = "".join(f"import {m}\n" for m in roots) + "".join(f"#print axioms {e}\n" for e in bes)
            f = os.path.join(td, f"Audit{name.replace('.', '_')}_{i}.lean")
            open(f, "w").write(src)
            out = subprocess.run(["lake", "env", "lean", f], cwd=LEAN, capture_output=True, text=True)
            text = (out.stdout + out.stderr).replace("\n ", " ")
            if out.returncode != 0:
                diagnostic = text.strip()[:4000] or "(no Lean diagnostic output)"
                fail.append(f"{name}: axiom audit failed for imports {', '.join(roots)} "
                            f"(exit {out.returncode}):\n{diagnostic}")
            for m in AX.finditer(text):
                got[m.group(1)] = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
        for e in eps:
            if e not in got:
                fail.append(f"{name}: endpoint {e} not found"); continue
            bad = [a for a in got[e] if a not in ALLOWED]
            if bad: fail.append(f"{name}: {e} uses {bad}")
        REPORT["endpoint_audits"][name] = {"requested": eps, "observed_axioms": got}
        total += len(eps)
print(f"[axioms] {total} endpoints checked", flush=True)
REPORT["phases"]["axioms"] = {"status": "failed" if len(fail) > _axiom_fail_before else "passed",
                               "endpoint_entries_checked": total, "errors": fail[_axiom_fail_before:]}

if fail:
    REPORT["status"] = "failed"
    print("FAILED:\n  " + "\n  ".join(fail)); sys.exit(1)
REPORT["status"] = "passed"
print("ALL CHECKS PASSED" + (f" (changed files only, against {BASE})" if CHANGED else ""))
