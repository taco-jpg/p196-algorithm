#!/usr/bin/env python3
"""Account one exact inactive source union without recreating earlier executions.

This external worker writes only the migration map, the two canonical checkpoint
outputs, and the established fourteen catalog outputs in an isolated detached
checkout. Explicit historical-object setup may change only shallow/FETCH_HEAD
metadata; it never updates an index, reference, native receipt or publication state.
"""
from pathlib import Path, PurePosixPath
import argparse, copy, gzip, hashlib, importlib.util, json, os, re, signal
import stat, subprocess, sys, time

BASE = "517b895d18591aaa1fb7730d1e016de89cc23153"
SOURCE_CUT = "0103aef8bfa7f5d153a4650076caad8e4dd0421c"
SOURCE_TREE = "1f39516095db96fee495babb636c531a8635f6f2"
MAP = "docs/history/physical_migration.json"
MAP_PIN = {"bytes": 55123794,
           "sha256": "582515b8654816193598f11d3854243f49d81ce924ae9e4c5f3e4c8c684c9186",
           "git_blob": "4d6ef631240fa14c08d230d0050d172d1078f41c"}
AUTHOR = "/root/prior_migration_review"
FORBIDDEN = ("/workspace/library-files/.p196-review104",
             "/workspace/library-files/.p196-continuation104",
             "/home/agent/p196-migration-runtime234_02")
CONTROL_SHA = {
    "maintenance_preservation_edits": "86c5025f2c5e4fa09a2e8b6a3caa5987f70c7d4a695f55c589bff390001dbb6e",
    "maintenance_preservation_map": "eee502c4cb51ce88b97e87c781d936eab0509e9acd3e02f0a195603589678c09",
    "physical_migration": "a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece",
    "maintenance_history_accounting": "b04c8bd5c5da7b6dcdacc2e5e1e7f46d5f431df0955f97c17706544d410ba5b5",
    "checkpoint_history": "8d72aa59ffc3d48bdd1ecc688fe6de426acb18cfcd510d2e8db48ec04632ba9b",
}
ADAPTER_SHA = "b7e89cb9dd6623d0a58898a4e6f339ad95d4827e9675f5dea9718acb722313f0"
CHECKPOINT_HELPER_SHA = "d6faeadb483e1b8e6f15ffa5acba1805c81a4c10425837a50a5d238c32e78c74"
MAX_INPUT = 32 * 1024 ** 2
MAX_INPUT_TOTAL = 320 * 1024 ** 2
MAX_MAP = 160 * 1024 ** 2
MAX_TRACKED = 65536
MAX_CHANGES = 32768
MAX_COMPONENTS = 64
MAX_SECONDS = 7200
RETAIN_SECONDS = 180
STARTED = time.monotonic()
COMMANDS = []
INPUT_STAMPS = {}
OUT = None
REPO = None
PHASE = "argument-validation"
RETAINING = False
RUNTIME = None
RUNTIME_POLICY = "OBSERVE_AND_RECHECK_IN_THIS_REVIEWED_PROCESS"
STOP_SIGNAL = None
IN_GATE_FINALIZATION = False


def need(ok, message):
    if not ok:
        raise ValueError(message)


def request_stop(signum, frame):
    """Record the first external stop without interrupting child construction."""
    global STOP_SIGNAL
    if STOP_SIGNAL is None:
        STOP_SIGNAL = signum


def clock(reserve=RETAIN_SECONDS):
    if STOP_SIGNAL is not None and not RETAINING and not IN_GATE_FINALIZATION:
        raise ValueError("Actual cancellation signal received: " + str(STOP_SIGNAL))
    if RETAINING:
        reserve = 0
    need(time.monotonic() - STARTED < MAX_SECONDS - reserve,
         "Worker deadline reached; retain all observed outputs")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          ValueError("Nonfinite JSON constant")))


def parse_map_row(raw):
    """Decode one pinned owner object with its optional array-member separator."""
    need(isinstance(raw, bytes), "Raw map owner bytes required")
    framed = raw[:-2] if raw.endswith(b",\n") else raw
    value = parse(framed)
    need(isinstance(value, dict), "One complete map owner object required")
    return value


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2,
                       allow_nan=False) + "\n").encode()


def identity(raw):
    sha = hashlib.sha1()
    sha.update(b"blob " + str(len(raw)).encode() + b"\0")
    sha.update(raw)
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": sha.hexdigest()}


def triple(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def mode_of(value):
    return "100755" if value & stat.S_IXUSR else "100644"


def stamp(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid,
            value.st_gid, value.st_nlink, value.st_size,
            value.st_mtime_ns, value.st_ctime_ns)


def real_path(path, *, directory=False):
    path = Path(path).absolute()
    need(path.resolve() == path, "Redirected path")
    for part in (path, *path.parents):
        need(not part.is_symlink(), "Symbolic path component")
    if directory:
        value = path.lstat()
        need(stat.S_ISDIR(value.st_mode) and value.st_uid == os.getuid(),
             "Directory is not real and owned")
    return path


def relative(name):
    p = PurePosixPath(name)
    need(isinstance(name, str) and name and str(p) == name and not p.is_absolute()
         and ".." not in p.parts and "." not in p.parts and "\0" not in name
         and p.parts[0] != ".git", "Unsafe relative source path")
    return name


def stable_read(path, limit=MAX_INPUT):
    path = real_path(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
         and before.st_size <= limit, "Unowned, nonregular or oversized file")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        opened = os.fstat(fd)
        need(stamp(opened) == stamp(before), "File changed before stable read")
        parts, total = [], 0
        while True:
            clock()
            block = os.read(fd, 1024 * 1024)
            if not block:
                break
            total += len(block)
            need(total <= limit, "File exceeded its read limit")
            parts.append(block)
        need(stamp(os.fstat(fd)) == stamp(before), "File changed during read")
    finally:
        os.close(fd)
    need(stamp(path.lstat()) == stamp(before), "File changed after read")
    return b"".join(parts), before


def bound(path, pin, limit=MAX_INPUT):
    raw, info = stable_read(path, limit)
    need(identity(raw) == triple(pin), "Complete source identity mismatch")
    if "filesystem_mode" in pin:
        need(stat.S_IMODE(info.st_mode) == pin["filesystem_mode"],
             "Bound filesystem mode mismatch")
    INPUT_STAMPS[str(path)] = {"stamp": stamp(info), "identity": identity(raw)}
    return raw


def refresh_inputs():
    for name, expected in INPUT_STAMPS.items():
        raw, info = stable_read(name, max(MAX_INPUT, expected["identity"]["bytes"]))
        need(identity(raw) == expected["identity"] and stamp(info) == expected["stamp"],
             "Previously bound input changed")
    if RUNTIME is not None:
        refresh_runtime(RUNTIME)


def save(name, raw, mode=0o600):
    need(OUT is not None, "No owned output")
    path = OUT / relative(name)
    parent = OUT
    for piece in path.relative_to(OUT).parts[:-1]:
        parent = parent / piece
        if not parent.exists():
            parent.mkdir(mode=0o700)
        real_path(parent, directory=True)
    need(not path.exists() and not path.is_symlink(), "Output already exists")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    except BaseException:
        raise
    observed, info = stable_read(path, max(MAX_MAP, len(raw)))
    need(observed == raw and stat.S_IMODE(info.st_mode) == mode,
         "Output literal readback mismatch")
    return {"file": name, "identity": identity(raw), "filesystem_mode": mode}


def document(name, value):
    return save(name, encoded(value))


def safe_environment():
    keep = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
    result = {key: os.environ[key] for key in keep if key in os.environ}
    result.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1",
                  GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
                  GIT_NO_LAZY_FETCH="1", GIT_CONFIG_NOSYSTEM="1",
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_PROTOCOL_FROM_USER="0")
    return result


def git(*args, limit=128 * 1024 ** 2):
    clock()
    allowed = ("rev-parse", "ls-tree", "ls-files", "cat-file",
               "for-each-ref", "diff-tree")
    need(args and args[0] in allowed, "Git command outside read-only allowlist")
    completed = subprocess.run(["git", *args], cwd=REPO, env=safe_environment(),
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=90, check=False)
    need(completed.returncode == 0, "Read-only Git command failed: " + args[0])
    need(len(completed.stdout) <= limit and len(completed.stderr) <= 1024 ** 2,
         "Read-only Git output bound")
    return completed.stdout


def tree(commit):
    need(re.fullmatch("[0-9a-f]{40}", commit) is not None, "Exact Git commit required")
    result = {}
    for entry in git("ls-tree", "-r", "-z", commit).split(b"\0"):
        if not entry:
            continue
        fields, raw_name = entry.split(b"\t", 1)
        mode, kind, blob = fields.decode("ascii").split()
        name = relative(raw_name.decode("utf-8"))
        need(name not in result and kind == "blob" and mode in ("100644", "100755"),
             "Unsupported or duplicate tracked entry")
        result[name] = {"git_blob": blob, "mode": mode}
    need(len(result) <= MAX_TRACKED, "Tracked file bound")
    return result


def blob(oid):
    need(re.fullmatch("[0-9a-f]{40}", oid) is not None, "Exact blob required")
    raw = git("cat-file", "blob", oid)
    need(identity(raw)["git_blob"] == oid, "Git body identity mismatch")
    return raw


def tuple_matches(actual, expected):
    need(actual["git_blob"] == expected["git_blob"]
         and actual["mode"] == expected["mode"], "Typed payload tuple differs")
    for key in ("bytes", "sha256"):
        if expected.get(key) is not None:
            need(type(actual[key]) is type(expected[key])
                 and actual[key] == expected[key], "Payload full identity differs: " + key)


def current_body(name, expected=None):
    raw, info = stable_read(REPO / relative(name), 128 * 1024 ** 2)
    actual = {**identity(raw), "mode": mode_of(info.st_mode)}
    if expected is not None:
        tuple_matches(actual, expected)
    return raw, actual


def controls():
    gitdir = real_path(git("rev-parse", "--absolute-git-dir").decode().strip(),
                       directory=True)
    result = {"head": git("rev-parse", "HEAD").decode().strip(),
              "tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
              "refs": identity(git("for-each-ref", "--format=%(refname) %(objectname)")),
              "stage_stream": identity(git("ls-files", "--stage", "-z"))}
    for name in ("HEAD", "index", "config", "packed-refs", "shallow"):
        path = gitdir / name
        if path.exists():
            raw, info = stable_read(path, MAX_MAP)
            result[name] = {"identity": identity(raw), "mode": stat.S_IMODE(info.st_mode)}
        else:
            need(not path.is_symlink(), "Redirected absent Git control")
            result[name] = None
    return result


def pointer(value, name):
    need(name == "" or name.startswith("/"), "JSON pointer required")
    for part in name.split("/")[1:]:
        part = part.replace("~1", "/").replace("~0", "~")
        if isinstance(value, list):
            need(re.fullmatch("0|[1-9][0-9]*", part) is not None,
                 "Canonical array pointer required")
            value = value[int(part)]
        else:
            need(isinstance(value, dict) and part in value, "Missing JSON pointer")
            value = value[part]
    return value


class Inputs:
    def __init__(self, root, descriptors):
        self.root = real_path(root, directory=True)
        self.descriptors = descriptors
        self.cache = {}
        need(isinstance(descriptors, dict) and len(descriptors) <= 256,
             "Finite input table required")
        sizes = [entry["identity"]["bytes"] for entry in descriptors.values()]
        need(all(type(size) is int and 0 <= size <= MAX_INPUT for size in sizes)
             and sum(sizes) <= MAX_INPUT_TOTAL,
             "Finite complete and aggregate input byte bounds")

    def packet(self, pin):
        oid = pin["git_blob"]
        need(oid in self.descriptors, "Required complete input is absent: " + oid)
        entry = self.descriptors[oid]
        need(triple(entry["identity"]) == triple(pin), "Input table identity differs")
        if oid not in self.cache:
            path = self.root / relative(entry["file"])
            self.cache[oid] = parse(bound(path, entry["identity"]))
        return self.cache[oid]

    def body(self, entry):
        container = self.packet(entry["carrier"])
        text = pointer(container, entry["selector"])
        need(isinstance(text, str), "Complete UTF-8 body required")
        raw = text.encode()
        need(identity(raw) == triple(entry["identity"]), "Embedded body identity differs")
        return raw


def review(path, pin, purpose, expected):
    value = parse(bound(path, pin))
    need(value.get("status") == "PASS" and value.get("purpose") == purpose,
         "Wrong independent review purpose or outcome")
    need(value.get("reviewer_task") in
         ("/root", "/root/prior_migration_review", "/root/union_lean_inputs")
         and value["reviewer_task"] != AUTHOR, "Independent reviewer required")
    need(value.get("binding") == expected, "Independent review subject differs")
    return value


def module(name, path, digest):
    raw, info = stable_read(path)
    need(identity(raw)["sha256"] == digest and mode_of(info.st_mode) == "100644",
         "Reviewed executable source changed: " + name)
    need(name not in sys.modules, "Module name already occupied: " + name)
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    sys.modules[name] = value
    exec(compile(raw, str(path), "exec"), value.__dict__)
    need(identity(stable_read(path)[0]) == identity(raw), "Imported source changed")
    return value


def reject_cached_tool_bytecode():
    """Require checked Python sources, without a stale repository bytecode path."""
    pending = [real_path(REPO / "tools", directory=True)]
    entries = 0
    while pending:
        clock()
        directory = pending.pop()
        before = directory.lstat()
        with os.scandir(directory) as listing:
            for item in listing:
                clock()
                entries += 1
                need(entries <= 4096, "Tool import namespace exceeds its finite bound")
                path = directory / item.name
                value = path.lstat()
                need(not stat.S_ISLNK(value.st_mode), "Redirected tool import input")
                need(item.name != "__pycache__" and path.suffix not in (".pyc", ".pyo"),
                     "Cached tool bytecode must be absent before checked-source execution")
                if stat.S_ISDIR(value.st_mode):
                    real_path(path, directory=True)
                    pending.append(path)
                else:
                    need(stat.S_ISREG(value.st_mode), "Nonregular tool import input")
        need(stamp(directory.lstat()) == stamp(before),
             "Tool import namespace changed during observation")


def load_controls(source_root):
    modules = {}
    for name, digest in CONTROL_SHA.items():
        modules[name] = module(name, REPO / "tools" / (name + ".py"), digest)
    adapter = module("union_map_append_adapter",
                     source_root / "union_map_append_adapter.py", ADAPTER_SHA)
    return (modules["maintenance_preservation_edits"],
            modules["maintenance_preservation_map"],
            modules["maintenance_history_accounting"],
            modules["physical_migration"],
            modules["checkpoint_history"], adapter)


def stream_identity(path):
    path = real_path(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid(),
         "Nonregular or unowned tracked source")
    sha, blob_hash = hashlib.sha256(), hashlib.sha1()
    blob_hash.update(b"blob " + str(before.st_size).encode() + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        need(stamp(os.fstat(fd)) == stamp(before), "Tracked file changed before read")
        while True:
            clock()
            block = os.read(fd, 1024 * 1024)
            if not block:
                break
            sha.update(block)
            blob_hash.update(block)
            count += len(block)
        need(stamp(os.fstat(fd)) == stamp(before), "Tracked file changed during read")
    finally:
        os.close(fd)
    need(stamp(path.lstat()) == stamp(before) and count == before.st_size,
         "Tracked file changed after read")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": blob_hash.hexdigest(),
            "mode": mode_of(before.st_mode)}


def census(expected, label):
    need(git("ls-files", "--others", "--exclude-standard", "-z") == b"",
         "Untracked nonignored source would enter the catalog")
    result = {}
    for name in sorted(expected):
        clock()
        actual = stream_identity(REPO / name)
        tuple_matches(actual, expected[name])
        result[name] = actual
    document(label, {"schema": "p196.union-accounting.source-census.v1",
                     "files": result, "count": len(result),
                     "native_execution": False})
    return result


def source_parts(plan, inputs):
    need(plan.get("schema") == "p196.complete-union-accounting.input-plan.v1"
         and plan.get("preservation_base") == BASE
         and plan.get("source_cut", {}).get("commit") == SOURCE_CUT
         and plan["source_cut"].get("tree") == SOURCE_TREE
         and plan["source_cut"].get("map") == {"path": MAP, **MAP_PIN},
         "Original source or preservation cut changed")
    components, names, count = [], set(), 0
    for descriptor in plan["parts"]:
        part = inputs.packet(descriptor)
        need(part.get("schema") == "p196.complete-union-accounting.component-data.v1",
             "Wrong finite component data schema")
        for component in part["components"]:
            need(component["name"] not in names, "Duplicate component name")
            names.add(component["name"])
            inputs.packet(component["source"])
            need(isinstance(component["entries"], list), "Component entries required")
            count += len(component["entries"])
            components.append(component)
    need(len(components) <= MAX_COMPONENTS and count <= MAX_CHANGES,
         "Finite source component bound")
    need(count == plan["counts"]["change_records"], "Component count differs")
    return components


def generator_relocation(entry):
    """Admit only the reviewed byte-identical generator basename move."""
    if "rename_from" not in entry:
        return None
    old = "research/prefixes/forward-invariant-census/repro/gen_fwd_agent124.py"
    new = "research/prefixes/forward-invariant-census/repro/generate_forward_invariant_census.py"
    original = "sprint/agent-02/repro/gen_fwd_agent124.py"
    literal = {"git_blob": "e3cf679d64fc07f4f76b47b82c68b307dfd21d1d",
               "bytes": 10011,
               "sha256": "994d48982d468d7666ceb886241419e41543fceee1704407ab3e3de8602e3b0c",
               "mode": "100644"}
    owner = {"git_blob": "2a4b260ab9f2c36f5be2203b8b8164ae5e029b9f",
             "bytes": 712,
             "sha256": "5266efb0d453c4c2e50c9e82ca0061717883349c2d97b32d604b9676d9451045"}
    need(entry.get("rename_from") == old and entry.get("path") == new
         and entry.get("baseline_original_path") == original,
         "Generator rename path or baseline owner differs")
    need(entry.get("before") == literal and entry.get("after") == literal
         and entry.get("rename_owner_preimage") == owner,
         "Generator rename requires exact unchanged source and owner tuples")
    need(entry.get("origin") is None and entry.get("source_to_current") == []
         and entry.get("immutable") is True and entry.get("policy") == "historical",
         "Generator rename must preserve literal baseline provenance")
    return old


def relocate_generator_owner(raw_map, maps, baseline, observed, chains, editor):
    """Replace one exact baseline move row; retain a one-hop original endpoint."""
    selected = [(name, stage) for name, history in chains.items()
                for stage in history if "rename_from" in stage["entry"]]
    if not selected:
        return
    need(len(selected) == 1, "Exactly one generator rename is supported")
    name, stage = selected[0]
    entry = stage["entry"]
    old = generator_relocation(entry)
    original = entry["baseline_original_path"]
    need(name == entry["path"] and baseline.get(original) ==
         {key: entry["before"][key] for key in ("git_blob", "mode")},
         "Generator rename original is not the exact preservation baseline")
    moves, edits, additions, old_to_new = maps[:4]
    need(old_to_new.get(original) == old and old in moves
         and old not in edits and old not in additions
         and name not in moves and name not in edits and name not in additions,
         "Generator rename owner is absent, edited, ambiguous, or colliding")
    need(old not in observed and not (REPO / old).exists()
         and not (REPO / old).is_symlink()
         and observed.get(name) == entry["after"],
         "Generator rename actual retired/current endpoint differs")
    meta = moves[old]
    before = complete_row(raw_map, meta)
    need(identity(encoded(before)) == entry["rename_owner_preimage"]
         and before["old_path"] == original and before["new_path"] == old
         and before["old_blob"] == before["new_blob"] == entry["after"]["git_blob"]
         and before["old_mode"] == before["new_mode"] == entry["after"]["mode"],
         "Generator rename complete original move preimage differs")
    body, actual = current_body(name, observed[name])
    need(identity(body) == {key: entry["after"][key]
                           for key in ("bytes", "sha256", "git_blob")},
         "Generator rename complete payload differs")
    after = copy.deepcopy(before)
    after["new_path"] = name
    append_followup(after, {
        "kind": "reviewed-byte-identical-baseline-rename",
        "original_path": original, "before_current_path": old, "after_current_path": name,
        "identity": actual, "complete_owner_preimage": entry["rename_owner_preimage"],
        "source": change_provenance(name, chains, None),
        "content_bytes_unchanged": True, "one_hop_original_owner": True,
        "native_acceptance_claimed": False})
    editor.put("moves", before, after, meta)
    # This is an internal route for the subsequent unchanged owner algorithms.
    # The editor retains the whole original row and the full-map inverse.
    moves[name] = moves.pop(old)
    old_to_new[original] = name

def archival_relocation(entry):
    """Admit exactly the two byte-identical C45 archival entries."""
    if "archival_rename_from" not in entry:
        return None
    old = entry.get("archival_rename_from")
    need(isinstance(old, str), "Archival rename source must be an exact path")
    specifications = {
        ".github/workflows/audit-repository-organization.yml": (
            "docs/history/infrastructure/workflows/audit-repository-organization.yml",
            {"mode": "100644", "bytes": 7305,
             "sha256": "e50d769341c0f3a8f9c922664258cee3079d7dee1f79eb147983b9f3dc530bdc",
             "git_blob": "e4d5d17df0be0a6e54b98c53c5d3b44882f85c49"},
            "/operations/4", "/operations/3"),
        "tools/maintenance/run_organization_audits.py": (
            "docs/history/infrastructure/organization-audits/run_organization_audits.py",
            {"mode": "100644", "bytes": 4724,
             "sha256": "4c9134b9caa1daddf31aa77152007e122c25645163a4ae96455118fc793574d0",
             "git_blob": "3b186c8191f4132b4ec2e334ebc1edbca73f9175"},
            "/operations/6", "/operations/5"),
    }
    need(old in specifications, "Only the two fixed archival rename sources are supported")
    name, literal, current_selector, retired_selector = specifications[old]
    expected = {"path": name, "archival_rename_from": old,
                "before": literal, "after": literal, "policy": "historical",
                "immutable": True, "origin": None, "source_to_current": [],
                "source_pointer": current_selector,
                "retired_source_pointer": retired_selector}
    need(entry == expected and set(entry) == set(expected)
         and type(entry["before"]["bytes"]) is int
         and type(entry["after"]["bytes"]) is int
         and entry["immutable"] is True,
         "Archival rename requires the complete exact C45 entry")
    return old


def relocate_archival_owners(raw_map, maps, baseline, observed, initial,
                            chains, held, editor, L, migration):
    """Retarget the two observed baseline owners with their full inverse intact."""
    selected = [(name, stage) for name, history in chains.items()
                for stage in history if "archival_rename_from" in stage["entry"]]
    if not selected:
        return set()
    names = {
        "docs/history/infrastructure/workflows/audit-repository-organization.yml",
        "docs/history/infrastructure/organization-audits/run_organization_audits.py",
    }
    need(len(selected) == 2 and {name for name, _ in selected} == names,
         "Both exact archival moves must be selected once")
    source_pin = {"bytes": 320536,
                  "sha256": "add817c1c67e22610f5e44b67d781cd1437ea029e6a4760762be9ce6474498e1",
                  "git_blob": "ffb5638a6e16cede67b92ccbc2c2416815837f27"}
    moves, edits, additions, old_to_new = maps[:4]
    pending, routes = [], []
    for name, stage in selected:
        entry = stage["entry"]
        old = archival_relocation(entry)
        need(name == entry["path"] and stage is chains[name][-1]
             and stage["component"] ==
                 "C45-research-navigation-and-historical-verification-infrastructure"
             and stage["source"] == source_pin
             and type(stage["source"]["bytes"]) is int,
             "Archival move final stage or complete source binding differs")
        literal = entry["after"]
        need(initial.get(old) == {key: literal[key] for key in ("git_blob", "mode")}
             and name not in initial and name not in baseline,
             "Archival source-cut preimage or destination differs")
        need(old not in held and name not in held
             and name not in moves and name not in edits and name not in additions
             and name not in old_to_new and old not in additions,
             "Archival owner conflicts with an existing or already selected owner")
        need(old not in observed and not (REPO / old).exists()
             and not (REPO / old).is_symlink()
             and observed.get(name) == literal,
             "Archival retired/current endpoint differs")
        body, actual = current_body(name, observed[name])
        need(identity(body) == triple(literal),
             "Archival complete current payload differs")
        workflow = old == ".github/workflows/audit-repository-organization.yml"
        original = ".github/workflows/organization-final-audit.yml" if workflow else old
        original_pin = ({"bytes": 7300,
                         "sha256": "7aec3b7c1582d921829da866608640e39c6a0bf3542d68134df896fa010ddcf3",
                         "git_blob": "ff4f762b1081b6e90e2f996cebf00cef0927c478"}
                        if workflow else triple(literal))
        need(baseline.get(original) ==
             {"git_blob": original_pin["git_blob"], "mode": literal["mode"]},
             "Archival original is not the exact preservation baseline")
        followup = {
            "kind": "reviewed-byte-identical-archival-baseline-relocation",
            "original_path": original, "before_current_path": old,
            "after_current_path": name, "identity": actual,
            "original_identity": original_pin,
            "source": change_provenance(name, chains, None),
            "content_bytes_unchanged": True, "one_hop_original_owner": True,
            "current_archival_payload_policy": "historical",
            "current_archival_payload_immutable": True,
            "prior_baseline_content_inverse_preserved": True,
            "original_execution_status": "UNKNOWN",
            "native_acceptance_claimed": False,
        }
        if workflow:
            need(old not in baseline and old_to_new.get(original) == old
                 and old in moves and old in edits,
                 "Workflow must retain its exact original move and edit owners")
            original_body = blob(original_pin["git_blob"])
            need(identity(original_body) == original_pin,
                 "Complete original workflow body differs")
            owner_pins = {
                "moves": (
                    13,
                    {"bytes": 1190,
                     "sha256": "74360be0a21fc948322a929c3dee511663959b38d164db60226cbae0f6c9d3bc",
                     "git_blob": "3a3a67799515adce5c96ce48ede6ab6afccd4f3f"},
                    {"bytes": 1063,
                     "sha256": "16e1bee04df9fb79f69f90c4956e36e559c23e7696812b59b5b61b0542f24a05",
                     "git_blob": "6dc836db3c8a976e342c24c3de8668f4d775fa00"}),
                "edits": (
                    0,
                    {"bytes": 1425,
                     "sha256": "ccb3706c846b947666d59bc59b7a4b9cfa3596eff2a0fa1d70160c830033db4e",
                     "git_blob": "62796994c0a5afca74ec6652453ee545d9768a26"},
                    {"bytes": 1278,
                     "sha256": "e367a854498d8941bfbb940a172c818ee6edeeec29ff47c2def2edbb4b73050e",
                     "git_blob": "dcf4700cd6818fd12b809bb26304e9886fa10db2"}),
            }
            for collection, table in (("moves", moves), ("edits", edits)):
                meta = table[old]
                index, raw_pin, encoded_pin = owner_pins[collection]
                before = complete_row(raw_map, meta)
                need(meta["collection"] == collection and type(meta["index"]) is int
                     and meta["index"] == index
                     and identity(raw_map[meta["start"]:meta["end"]]) == raw_pin
                     and identity(encoded(before)) == encoded_pin,
                     "Complete observed archival owner preimage differs")
                need((before.get("old_path") == original and before.get("new_path") == old)
                     if collection == "moves" else before.get("path") == old,
                     "Workflow archival owner selector differs")
                validate_present_fields(before, original_body, body, literal["mode"], L)
                need(L.forward(original_body, before["content_edits"]) == body
                     and migration.restore_edits(body, before["content_edits"]) == original_body,
                     "Workflow archival owner must preserve its full original inverse")
                after = copy.deepcopy(before)
                after["new_path" if collection == "moves" else "path"] = name
                record = copy.deepcopy(followup)
                record["complete_owner_preimage"] = {
                    "collection": collection, "index": index,
                    "raw": raw_pin, "encoded": encoded_pin}
                record["original_reference_policy_retained"] = before["reference_policy"]
                # The baseline inverse includes an earlier live self-path edit.
                # Marking that old edit immutable would contradict the unchanged
                # canonical reader; archival disposition belongs to this followup.
                append_followup(after, record)
                pending.append((collection, before, after, meta))
        else:
            need(old not in moves and old not in edits and old not in old_to_new,
                 "Helper must remain the observed unchanged implicit baseline owner")
            need(identity(body) == original_pin,
                 "Helper archival body is not its unchanged original")
            after = {
                "old_path": original, "new_path": name,
                "old_blob": original_pin["git_blob"], "new_blob": actual["git_blob"],
                "old_mode": literal["mode"], "new_mode": literal["mode"],
                "old_bytes": original_pin["bytes"], "new_bytes": actual["bytes"],
                "old_sha256": original_pin["sha256"], "new_sha256": actual["sha256"],
                "reason": "Preserve the exact original517 helper at its reviewed inactive archive path without inferring original execution.",
                "reference_policy": "historical", "immutable": True,
                "immutable_evidence": True, "content_status": "byte-identical-reviewed-archive",
                "source_preservation_followups": [followup],
            }
            pending.append(("moves", None, after, None))
        routes.append((original, old, name, workflow))
    need(len(pending) == 3, "The two archival moves require exactly three owner operations")
    for collection, before, after, meta in pending:
        editor.put(collection, before, after, meta)
    for original, old, name, workflow in routes:
        if workflow:
            moves[name] = moves.pop(old)
            edits[name] = edits.pop(old)
        old_to_new[original] = name
    return names


def compose_inventory(initial, components):
    expected = dict(initial)
    chains = {}
    for component in components:
        seen = set()
        for entry in component["entries"]:
            name = relative(entry["path"])
            need(name not in seen and name != MAP, "Duplicate or self-map payload")
            seen.add(name)
            archived_from = archival_relocation(entry)
            if archived_from is not None:
                need(archived_from not in seen and name not in expected
                     and name not in chains, "Archival rename destination collision")
                seen.add(archived_from)
                need(expected.get(archived_from) ==
                     {key: entry["before"][key] for key in ("git_blob", "mode")},
                     "Archival rename source preimage differs")
                expected[name] = expected.pop(archived_from)
                chains[name] = chains.pop(archived_from, [])
            renamed_from = generator_relocation(entry)
            if renamed_from is not None:
                need(renamed_from not in seen and name not in expected
                     and name not in chains, "Generator rename destination collision")
                seen.add(renamed_from)
                need(expected.get(renamed_from) ==
                     {key: entry["before"][key] for key in ("git_blob", "mode")},
                     "Generator rename source preimage differs")
                expected[name] = expected.pop(renamed_from)
                chains[name] = chains.pop(renamed_from, [])
            before, after = entry["before"], entry["after"]
            if before is None:
                need(name not in expected, "Added path already exists: " + name)
            else:
                need(expected.get(name) == {key: before[key] for key in ("git_blob", "mode")},
                     "Sequential source preimage differs: " + name)
            need(after["mode"] in ("100644", "100755")
                 and re.fullmatch("[0-9a-f]{40}", after["git_blob"]) is not None,
                 "Invalid source payload identity")
            expected[name] = {key: after[key] for key in ("git_blob", "mode")}
            chains.setdefault(name, []).append(
                {"component": component["name"], "source": component["source"],
                 "entry": entry})
    folded = {}
    for name in expected:
        need(name.casefold() not in folded or folded[name.casefold()] == name,
             "Case-colliding canonical path")
        folded[name.casefold()] = name
        parts = PurePosixPath(name).parts
        need(not any("/".join(parts[:i]) in expected for i in range(1, len(parts))),
             "File/directory prefix collision")
    return expected, chains


def row_metadata(collection, index, row, start, end):
    result = {"collection": collection, "index": index, "start": start, "end": end}
    keys = ("old_path", "new_path", "path", "old_blob", "new_blob", "blob",
            "old_mode", "new_mode", "mode", "reference_policy", "immutable",
            "immutable_evidence", "post_baseline_origin")
    result.update({key: row[key] for key in keys if key in row})
    return result


def scan_map(raw, B):
    moves, edit_rows, additions, arrays, top = {}, [], {}, {}, {}
    for event in B.events(raw):
        clock()
        if event[0] == "value":
            top[event[1]] = event[2]
        elif event[0] == "end":
            arrays[event[1]] = event[2]
        elif event[0] == "row":
            _, collection, index, row, start, end = event
            meta = row_metadata(collection, index, row, start, end)
            if collection == "moves":
                name = relative(row["new_path"])
                need(name not in moves, "Nonunique move destination")
                moves[name] = meta
            elif collection == "edits":
                edit_rows.append(meta)
            else:
                name = relative(row["path"])
                need(name not in additions, "Nonunique new-file owner")
                additions[name] = meta
    need(top.get("schema_version") == 1 and top.get("base_commit") == BASE,
         "Physical map schema or baseline changed")
    old_to_new = {}
    for name, row in moves.items():
        old = relative(row["old_path"])
        need(old not in old_to_new, "Nonunique original move owner")
        old_to_new[old] = name
    edits = {}
    for row in edit_rows:
        name = old_to_new.get(row["path"], row["path"])
        need(name not in edits, "Nonunique edit owner")
        edits[name] = row
    need(set(arrays) == {"moves", "edits", "new_files"}, "Map record arrays differ")
    return moves, edits, additions, old_to_new, arrays, top


def complete_row(raw, meta):
    return parse(raw[meta["start"]:meta["end"]])


def validate_present_fields(row, old_raw, new_raw, mode, L):
    need(row.get("old_blob") == L.ident(old_raw)["git_blob"]
         and row.get("new_blob") == L.ident(new_raw)["git_blob"]
         and isinstance(row.get("reason"), str) and row["reason"].strip(),
         "Baseline owner identity or reason differs")
    for prefix, body in (("old", old_raw), ("new", new_raw)):
        actual = L.ident(body)
        for suffix, value in (("bytes", len(body)), ("sha256", actual["sha256"]),
                              ("mode", mode)):
            key = prefix + "_" + suffix
            if key in row:
                need(type(row[key]) is type(value) and row[key] == value,
                     "Existing owner identity field differs: " + key)


def change_provenance(name, chains, cut_entry):
    if name in chains:
        return {"kind": "reviewed-current-component-correspondence",
                "components": [{"name": x["component"], "source": x["source"],
                                "selector": x["entry"]["source_pointer"]}
                               for x in chains[name]],
                "old_runtime_execution_recreated": False}
    need(cut_entry is not None, "Unexplained source has no original source-cut tuple")
    return {"kind": "exact-observed-source-cut",
            "commit": SOURCE_CUT, "tree": SOURCE_TREE, "path": name,
            "tuple": cut_entry,
            "qualification": "Observed immutable source tuple only; earlier creation history is not inferred.",
            "old_runtime_execution_recreated": False}


def append_followup(row, followup):
    existing = row.setdefault("source_preservation_followups", [])
    need(isinstance(existing, list), "Malformed existing source followups")
    existing.append(followup)


class Rows:
    def __init__(self, old_map, L):
        self.old_map = old_map
        self.L = L
        self.operations = []
        self.selected = set()

    def put(self, collection, before, after, meta=None):
        selected_row = before if before is not None else after
        selector = ({"old_path": selected_row["old_path"], "new_path": selected_row["new_path"]}
                    if collection == "moves" else {"path": selected_row["path"]})
        key = (collection, tuple(sorted(selector.items())))
        need(key not in self.selected, "Two changes select one owner row")
        self.selected.add(key)
        number = len(self.operations)
        after_entry = save("rows/" + str(number).zfill(5) + ".after.json", encoded(after))
        operation = {"operation": "replace" if before is not None else "append",
                     "collection": collection, "selector": selector,
                     "after": {"file": after_entry["file"],
                               "identity": after_entry["identity"], "mode": "100644"}}
        # L.bind interprets filesystem executability, so retained0600 rows remain100644.
        if before is not None:
            need(meta is not None and complete_row(self.old_map, meta) == before,
                 "Selected original owner differs")
            need(self.old_map[meta["start"]:meta["end"]] == self.L.render_row(before),
                 "Selected original owner formatting differs")
            before_entry = save("rows/" + str(number).zfill(5) + ".before.json",
                                encoded(before))
            operation["before"] = {"file": before_entry["file"],
                                   "identity": before_entry["identity"], "mode": "100644"}
        self.operations.append(operation)


def fixed_rows(plan, inputs, raw_map, maps, editor, observed):
    moves, edits, additions = maps[:3]
    held = set()
    tooling = inputs.packet(plan["tooling"])
    accounting_review = inputs.packet(plan["accounting_review"])
    need(accounting_review.get("schema") == "p196.source-only-bridge.actual-independent-review.v1"
         and accounting_review.get("status") == "PASS"
         and accounting_review.get("purpose") == "ACCOUNTING_RENDERER_INPUT"
         and accounting_review.get("reviewer_task") == "/root/union_lean_inputs"
         and accounting_review.get("binding") ==
             tooling["accounting_followup"]["review_complete"]["binding"]
         and accounting_review["binding"]["after"]["sha256"] ==
             CONTROL_SHA["maintenance_history_accounting"],
         "Genuine four-subject accounting DATA review differs")
    need(len(tooling["preservation"]["replacements"]) == 12
         and len(tooling["preservation"]["appends"]) == 14,
         "Exact tooling operation universe differs")
    for operation in tooling["preservation"]["replacements"]:
        collection = operation["collection"]
        name = operation["path"]
        table = {"moves": moves, "edits": edits, "new_files": additions}[collection]
        meta = table.get(name)
        need(meta is not None, "Tooling original owner is absent")
        before_raw = inputs.body(operation["current_before_body"])
        offset = operation["raw_byte_offset"]
        need(raw_map[offset:offset + len(before_raw)] == before_raw
             and identity(before_raw) == triple(operation["current_before"]),
             "Tooling raw original map preimage differs")
        before = parse(before_raw.rstrip(b"\n").rstrip(b","))
        after = parse_map_row(inputs.body(operation["proposed_after_body"]))
        need(before == complete_row(raw_map, meta)
             and operation["json_pointer"] ==
             "/" + collection + "/" + str(meta["index"]),
             "Tooling selected row identity differs")
        target = observed[name]
        field = "blob" if collection == "new_files" else "new_blob"
        need(after[field] == target["git_blob"], "Tooling owner does not bind payload")
        editor.put(collection, before, after, meta)
        held.add(name)
    for operation in tooling["preservation"]["appends"]:
        name = operation["path"]
        need(name not in moves and name not in edits and name not in additions,
             "Tooling added owner already exists")
        after = parse_map_row(inputs.body(operation["proposed_after_body"]))
        need(after["blob"] == observed[name]["git_blob"]
             and after["mode"] == observed[name]["mode"],
             "Tooling appended owner payload differs")
        editor.put("new_files", None, after)
        held.add(name)
    normalization = inputs.packet(plan["normalization"])
    need(len(normalization["records"]) == 10, "Exact legacy normalization count differs")
    for item in normalization["records"]:
        name = item["path"]
        meta = additions.get(name)
        need(name not in held and meta is not None, "Normalized owner conflict")
        old = item["current_raw_utf8"].encode()
        span = item["current_map_raw_span"]
        need(raw_map[span["byte_offset"]:span["byte_offset"] + span["bytes"]] == old
             and identity(old) == triple(item["current_raw_identity"]),
             "Legacy normalized raw preimage differs")
        before = item["current_row"]
        after = parse(item["proposed_after_utf8"])
        need(before == complete_row(raw_map, meta)
             and before.get("source_context") == after.get("source_context")
             and "post_baseline_origin" not in before,
             "Original legacy source context changed")
        need({k: v for k, v in after.items() if k != "post_baseline_origin"} == before,
             "Normalization changed an unrelated original field")
        need(after["blob"] == observed[name]["git_blob"]
             and after["mode"] == observed[name]["mode"],
             "Normalized current payload differs")
        editor.put("new_files", before, after, meta)
        held.add(name)
    return held


def frozen(row):
    return (row.get("immutable") is True or row.get("immutable_evidence") is True
            or row.get("reference_policy") == "historical")


def update_baseline(raw_map, maps, baseline, observed, initial, chains,
                    held, editor, L, A, migration):
    moves, edits, additions, old_to_new = maps[:4]
    for old, original_tuple in baseline.items():
        clock()
        name = old_to_new.get(old, old)
        need(name in observed and name not in additions, "Baseline owner missing or colliding")
        need(observed[name]["mode"] == original_tuple["mode"], "Baseline mode changed")
        move_meta, edit_meta = moves.get(name), edits.get(name)
        move = complete_row(raw_map, move_meta) if move_meta else None
        edit = complete_row(raw_map, edit_meta) if edit_meta else None
        for row in (move, edit):
            if row is not None:
                need(row["old_blob"] == original_tuple["git_blob"],
                     "Map original is not the actual517 baseline tuple")
        if move and edit:
            need(move["new_blob"] == edit["new_blob"], "Original move/edit disagreement")
        prior_blob = (edit or move or {"new_blob": original_tuple["git_blob"]})["new_blob"]
        if name in held or observed[name]["git_blob"] == prior_blob:
            continue
        need(not any(frozen(row) for row in (move, edit) if row),
             "Historical or immutable baseline body would change: " + name)
        original = blob(original_tuple["git_blob"])
        old_hunks = edit.get("content_edits", []) if edit else []
        if edit and "content_edits" not in edit:
            need(name in A.OUTPUTS, "Unexplained original edit lacks reversible spans")
            prior = blob(prior_blob)
            old_hunks = A.exact_text_hunks(original, prior)
        else:
            prior = L.forward(original, old_hunks)
        need(identity(prior)["git_blob"] == prior_blob,
             "Original owner spans do not reconstruct its bound preimage")
        for row in (move, edit):
            if row is not None:
                validate_present_fields(row, original, prior, original_tuple["mode"], L)
        after, current = current_body(name, observed[name])
        need(after != original, "A baseline reversion needs an explicit row-removal proposal")
        changes = A.exact_text_hunks(prior, after)
        hunks, composition = L.compose(original, old_hunks, prior, changes, after)
        need(migration.restore_edits(after, hunks) == original,
             "Composed baseline inverse differs")
        followup = {"kind": "actual-inactive-union-source-correspondence",
                    "before": identity(prior), "after": identity(after),
                    "forward": changes,
                    "source": change_provenance(name, chains, initial.get(name)),
                    "composition": composition,
                    "native_acceptance_claimed": False}
        if move:
            successor = copy.deepcopy(move)
            successor.update(new_blob=current["git_blob"], new_sha256=current["sha256"],
                             new_bytes=current["bytes"], new_mode=current["mode"])
            append_followup(successor, followup)
            editor.put("moves", move, successor, move_meta)
        if edit:
            successor = copy.deepcopy(edit)
            successor.update(new_blob=current["git_blob"], new_sha256=current["sha256"],
                             new_bytes=current["bytes"], new_mode=current["mode"],
                             content_edits=hunks)
            append_followup(successor, followup)
            editor.put("edits", edit, successor, edit_meta)
        else:
            successor = {
                "path": name, "old_blob": original_tuple["git_blob"],
                "new_blob": current["git_blob"], "old_mode": original_tuple["mode"],
                "new_mode": current["mode"], "old_bytes": len(original),
                "new_bytes": current["bytes"], "old_sha256": identity(original)["sha256"],
                "new_sha256": current["sha256"], "content_edits": hunks,
                "reference_policy": "live",
                "reason": "Account the exact reviewed current source against the original517 baseline; preserve its complete inverse.",
                "source_preservation_followups": [followup]}
            editor.put("edits", None, successor)


def source_origin(entry, body, L, A, migration):
    origin = entry.get("origin")
    if origin is None:
        return None, None
    pin = origin["identity"]
    if pin["git_blob"] == identity(body)["git_blob"]:
        original = body
        hunks = []
    elif entry.get("source_to_current") is not None:
        hunks = entry["source_to_current"]
        original = migration.restore_edits(body, hunks)
        need(L.forward(original, hunks) == body, "Source/current forward differs")
    else:
        original = blob(pin["git_blob"])
        hunks = A.exact_text_hunks(original, body)
    tuple_matches({**identity(original), "mode": pin["mode"]}, pin)
    restored = migration.restore_edits(body, hunks) if hunks else body
    need(L.forward(original, hunks) == body and restored == original,
         "Exact component original/current inverse differs")
    value = {"source_commit": origin["commit"], "source_path": relative(origin["path"]),
             "source_blob": pin["git_blob"], "source_mode": pin["mode"],
             "source_bytes": len(original), "source_sha256": identity(original)["sha256"],
             "reference_policy": entry["policy"]}
    if origin.get("tree") is not None:
        value["source_tree"] = origin["tree"]
    return value, {"original": identity(original), "current": identity(body),
                   "content_edits": hunks, "full_inverse_exact": True}


def retained_origin_owners(maps, observed, chains, baseline_destinations, held):
    """Index only exact, immutable originals; never choose between two originals."""
    owners = {}

    def add(name, origin):
        required = ("source_commit", "source_path", "source_blob", "source_mode",
                    "source_bytes", "source_sha256")
        if not isinstance(origin, dict) or not all(key in origin for key in required):
            return
        if origin.get("reference_policy") != "historical":
            return
        if (type(origin["source_bytes"]) is not int or origin["source_bytes"] < 0
                or not isinstance(origin["source_sha256"], str)
                or re.fullmatch("[0-9a-f]{64}", origin["source_sha256"]) is None):
            return  # An unbound legacy role cannot own a derived-copy proof.
        pin = {"git_blob": origin["source_blob"], "mode": origin["source_mode"],
               "bytes": origin["source_bytes"], "sha256": origin["source_sha256"]}
        tuple_matches(observed[name], pin)
        key = (origin["source_commit"], relative(origin["source_path"]))
        owners.setdefault(key, []).append(
            {"path": name, "identity": dict(observed[name]),
             "post_baseline_origin": copy.deepcopy(origin)})

    for name, meta in maps[2].items():
        clock()
        if (name in observed and name not in held
                and meta.get("reference_policy") == "historical"
                and meta.get("immutable_evidence") is True
                and meta.get("blob") == observed[name]["git_blob"]
                and meta.get("mode") == observed[name]["mode"]):
            add(name, meta.get("post_baseline_origin"))
    for name, chain in chains.items():
        clock()
        if name in maps[2] or name in baseline_destinations or name in held:
            continue
        entry = chain[-1]["entry"]
        origin = entry.get("origin")
        if (entry.get("policy") != "historical" or entry.get("immutable") is not True
                or origin is None):
            continue
        need(name in observed, "Retained original is absent from the actual census")
        tuple_matches(observed[name], entry["after"])
        tuple_matches(observed[name], origin["identity"])
        pin = origin["identity"]
        record = {"source_commit": origin["commit"], "source_path": relative(origin["path"]),
                  "source_blob": pin["git_blob"], "source_mode": pin["mode"],
                  "source_bytes": pin["bytes"], "source_sha256": pin["sha256"],
                  "reference_policy": "historical"}
        if origin.get("tree") is not None:
            record["source_tree"] = origin["tree"]
        add(name, record)
    return owners


def verify_retained_derivation(name, origin, owner, proof, observed, L, migration):
    """Prove a one-hop derivative against its independently retained original."""
    target = relative(owner["path"])
    need(target != name and target in observed,
         "Derived copy needs a distinct actual retained original")
    need({key: value for key, value in origin.items() if key != "reference_policy"}
         == {key: value for key, value in owner["post_baseline_origin"].items()
             if key != "reference_policy"}, "Derived and retained original tuples differ")
    need(type(origin.get("source_bytes")) is int and origin["source_bytes"] >= 0
         and isinstance(origin.get("source_sha256"), str)
         and re.fullmatch("[0-9a-f]{64}", origin["source_sha256"]) is not None,
         "Derived original requires a complete byte count and SHA256")
    need(isinstance(owner.get("identity"), dict)
         and type(owner["identity"].get("bytes")) is int
         and all(owner["identity"].get(key) == observed[target][key]
                 for key in ("git_blob", "mode", "bytes", "sha256")),
         "Retained original requires a complete actual identity")
    tuple_matches(observed[target], owner["identity"])
    original, _ = current_body(target, observed[target])
    current, _ = current_body(name, observed[name])
    pin = {"git_blob": origin["source_blob"], "mode": origin["source_mode"],
           "bytes": origin["source_bytes"], "sha256": origin["source_sha256"]}
    tuple_matches({**identity(original), "mode": observed[target]["mode"]}, pin)
    need(isinstance(proof, dict) and proof.get("original") == identity(original)
         and proof.get("current") == identity(current)
         and proof.get("full_inverse_exact") is True
         and isinstance(proof.get("content_edits"), list),
         "Derived copy lacks a complete current inverse")
    hunks = proof["content_edits"]
    restored = migration.restore_edits(current, hunks) if hunks else current
    need(restored == original and L.forward(original, hunks) == current,
         "Derived copy complete forward or inverse differs")


def bind_retained_derivation(row, owners, observed, L, A, migration):
    """Keep the original role unique and retain the complete derivative proof."""
    origin = row.get("post_baseline_origin")
    if not isinstance(origin, dict):
        return row
    key = (origin.get("source_commit"), origin.get("source_path"))
    matches = owners.get(key, [])
    if not matches or any(owner["path"] == row["path"] for owner in matches):
        return row
    need(len(matches) == 1, "Ambiguous retained original ownership")
    need(row.get("immutable_evidence") is False and row.get("immutable") is not True,
         "An immutable original cannot become a derived copy")
    need("retained_original_derivation" not in row,
         "An original role already has derived-copy metadata")
    need(origin.get("reference_policy") == row.get("reference_policy"),
         "Derived copy origin policy differs")
    owner = matches[0]
    original, _ = current_body(owner["path"], observed[owner["path"]])
    current, _ = current_body(row["path"], observed[row["path"]])
    proof = row.get("source_to_current")
    if not (isinstance(proof, dict) and proof.get("original") == identity(original)
            and proof.get("current") == identity(current)):
        hunks = [] if original == current else A.exact_text_hunks(original, current)
        proof = {"original": identity(original), "current": identity(current),
                 "content_edits": hunks, "full_inverse_exact": True}
    verify_retained_derivation(row["path"], origin, owner, proof, observed, L, migration)
    successor = copy.deepcopy(row)
    del successor["post_baseline_origin"]
    successor["retained_original_derivation"] = {
        "schema": "p196.complete-union-accounting.retained-original-derivation.v1",
        "retained_path": owner["path"], "retained_identity": owner["identity"],
        "original": copy.deepcopy(origin), "source_to_current": copy.deepcopy(proof),
        "qualification": "One exact original role remains on the immutable retained payload; this distinct copy retains its complete source tuple and inverse without acquiring a second original role or historical execution credit."}
    return successor


def update_additions(raw_map, maps, baseline, observed, initial, chains,
                     held, editor, L, A, migration):
    moves, edits, additions, old_to_new = maps[:4]
    baseline_destinations = {old_to_new.get(name, name) for name in baseline}
    source_cut_gaps = []
    retained = retained_origin_owners(maps, observed, chains, baseline_destinations, held)
    for name, actual in observed.items():
        clock()
        if name == MAP or name in baseline_destinations or name in held:
            continue
        need(name not in moves and name not in edits, "Addition collides with baseline owner")
        meta = additions.get(name)
        if meta:
            before = complete_row(raw_map, meta)
            if before["blob"] == actual["git_blob"]:
                need(before["mode"] == actual["mode"], "Existing addition mode differs")
                for field in ("bytes", "sha256"):
                    if field in before:
                        need(type(before[field]) is type(actual[field])
                             and before[field] == actual[field],
                             "Existing addition identity field differs")
                successor = bind_retained_derivation(before, retained, observed, L, A, migration)
                if successor != before:
                    editor.put("new_files", before, successor, meta)
                continue
            need(not frozen(before) and (name in chains or name in initial),
                 "Changed historical or unexplained addition")
            prior = blob(before["blob"])
            need(before["mode"] == actual["mode"], "Addition mode changed")
            for field in ("bytes", "sha256"):
                if field in before:
                    need(type(before[field]) is type(identity(prior)[field])
                         and before[field] == identity(prior)[field],
                         "Changed addition preimage metadata differs")
            after, _ = current_body(name, actual)
            changes = A.exact_text_hunks(prior, after)
            need(migration.restore_edits(after, changes) == prior,
                 "Addition predecessor inverse differs")
            successor = copy.deepcopy(before)
            successor.update(blob=actual["git_blob"], mode=actual["mode"],
                             bytes=actual["bytes"], sha256=actual["sha256"])
            append_followup(successor, {
                "kind": "actual-inactive-union-source-correspondence",
                "before": identity(prior), "after": identity(after),
                "content_edits": changes, "full_inverse_exact": True,
                "source": change_provenance(name, chains, initial.get(name)),
                "native_acceptance_claimed": False})
            successor = bind_retained_derivation(successor, retained, observed, L, A, migration)
            editor.put("new_files", before, successor, meta)
            continue
        need(name not in baseline, "New owner collides with original baseline")
        body, _ = current_body(name, actual)
        if name in chains:
            source = chains[name][-1]
            entry = source["entry"]
            origin, correspondence = source_origin(entry, body, L, A, migration)
            policy, immutable = entry["policy"], entry["immutable"]
            if immutable:
                need(origin is None or origin["source_blob"] == actual["git_blob"],
                     "An immutable historical addition is not byte-exact")
            row = {"path": name, "blob": actual["git_blob"], "mode": actual["mode"],
                   "bytes": actual["bytes"], "sha256": actual["sha256"],
                   "reference_policy": policy, "immutable_evidence": immutable,
                   "reason": "Preserve the complete reviewed component payload at its mathematical-subject path; no earlier stage execution or native acceptance is recreated.",
                   "source_correspondence": change_provenance(name, chains, None)}
            if immutable:
                row["immutable"] = True
            if origin is not None:
                row["post_baseline_origin"] = origin
                row["source_to_current"] = correspondence
            else:
                row["authored_payload_provenance"] = {
                    "packet": source["source"], "selector": entry["source_pointer"],
                    "qualification": "Exact authored or retained custody payload; no unproved original Git creation commit is assigned."}
            if entry.get("preserved_original_path"):
                preserved = entry["preserved_original_path"]
                need(preserved in observed and preserved != name,
                     "Reading copy has no distinct actual preserved original")
                declared = entry["retained_original"]
                tuple_matches(observed[preserved], declared["identity"])
                row["preserved_original"] = {
                    "path": preserved, "identity": observed[preserved],
                    "recorded_source": declared}
        else:
            need(initial.get(name) == {key: actual[key] for key in ("git_blob", "mode")},
                 "Unaccounted current addition is not the exact0103 source")
            row = {"path": name, "blob": actual["git_blob"], "mode": actual["mode"],
                   "bytes": actual["bytes"], "sha256": actual["sha256"],
                   "reference_policy": "recorded-source",
                   "reason": "Close the observed0103 source-cut ownership gap without inferring an earlier creation identity or old execution result.",
                   "post_baseline_origin": {
                       "source_commit": SOURCE_CUT, "source_tree": SOURCE_TREE,
                       "source_path": name, "source_blob": actual["git_blob"],
                       "source_mode": actual["mode"], "source_bytes": actual["bytes"],
                       "source_sha256": actual["sha256"],
                       "reference_policy": "recorded-source"},
                   "source_correspondence": change_provenance(name, chains, initial[name])}
            source_cut_gaps.append({"path": name, "identity": actual})
        row = bind_retained_derivation(row, retained, observed, L, A, migration)
        editor.put("new_files", None, row)
    document("observed-source-cut-owner-gaps.json", {
        "schema": "p196.union-accounting.observed-source-cut-gaps.v1",
        "source_cut": SOURCE_CUT, "rows": source_cut_gaps,
        "qualification": "Exact observed-source ownership only; no earlier creation attribution.",
        "count": len(source_cut_gaps)})


def validate_map(raw, observed, baseline, L, B, migration, C, outputs):
    maps = scan_map(raw, B)
    moves, edits, additions, old_to_new = maps[:4]
    destinations = set(moves)
    owners = {}
    checked_inverse = 0
    for old, base_entry in baseline.items():
        clock()
        name = old_to_new.get(old, old)
        need(name not in owners, "Two baseline originals share a current destination")
        owners[name] = old
        need(name in observed and name not in additions,
             "Baseline current body is missing or also declared new")
        need(observed[name]["mode"] == base_entry["mode"], "Baseline file mode changed")
        if name != old and old not in destinations:
            need(old not in observed and not (REPO / old).exists(),
                 "An original retired path has reappeared")
        move = complete_row(raw, moves[name]) if name in moves else None
        edit = complete_row(raw, edits[name]) if name in edits else None
        if edit:
            body, _ = current_body(name, observed[name])
            if "content_edits" in edit:
                original = migration.restore_edits(body, edit["content_edits"])
                need(L.forward(original, edit["content_edits"]) == body,
                     "Final baseline forward differs")
            else:
                need(name in outputs, "Final noncatalog edit lacks exact inverse")
                original = blob(base_entry["git_blob"])
            need(identity(original)["git_blob"] == base_entry["git_blob"],
                 "Final inverse does not recover the actual517 original")
            checked_inverse += 1
            for row in (move, edit):
                if row is not None:
                    validate_present_fields(row, original, body, base_entry["mode"], L)
        else:
            need(observed[name]["git_blob"] == base_entry["git_blob"],
                 "Changed baseline body has no edit record")
            if move:
                need(move["old_blob"] == move["new_blob"] == base_entry["git_blob"]
                     and move["old_mode"] == move["new_mode"] == base_entry["mode"],
                     "Unedited move tuple differs")
                for prefix in ("old", "new"):
                    for suffix in ("bytes", "sha256"):
                        key = prefix + "_" + suffix
                        if key in move:
                            need(move[key] == observed[name][suffix],
                                 "Unedited move identity metadata differs")
    for name, row in moves.items():
        need(row["old_path"] in baseline, "Move original is not in517")
    for name in edits:
        need(name in owners, "Edit has no original517 owner")
    compact_origins = []
    derived_rows = []
    for name, meta in additions.items():
        clock()
        need(name not in baseline and name not in owners and name not in edits
             and name in observed, "New-file owner collision or absent payload")
        row = complete_row(raw, meta)
        need(row["blob"] == observed[name]["git_blob"]
             and row["mode"] == observed[name]["mode"]
             and isinstance(row.get("reason"), str) and row["reason"].strip(),
             "New-file identity or reason differs")
        for key in ("bytes", "sha256"):
            if key in row:
                need(type(row[key]) is type(observed[name][key])
                     and row[key] == observed[name][key],
                     "New-file full identity metadata differs")
        if "retained_original_derivation" in row:
            derived_rows.append(row)
        compact_origins.append({key: row[key] for key in
            ("path", "blob", "mode", "bytes", "sha256", "reference_policy",
             "immutable_evidence", "post_baseline_origin") if key in row})
    need(set(observed) - {MAP} == set(owners) | set(additions),
         "A tracked source lacks exactly one complete preservation owner")
    origins = C.post_baseline_origins({"new_files": compact_origins})
    for row in derived_rows:
        record = row["retained_original_derivation"]
        need("post_baseline_origin" not in row and isinstance(record, dict)
             and record.get("schema") ==
                 "p196.complete-union-accounting.retained-original-derivation.v1"
             and row.get("immutable_evidence") is False and row.get("immutable") is not True,
             "Malformed or immutable retained-original derivative")
        need(isinstance(record.get("original"), dict)
             and record["original"].get("reference_policy") == row.get("reference_policy"),
             "Derived copy origin policy differs")
        target = relative(record["retained_path"])
        need(target in origins and target in additions,
             "Derived copy has no unique registered original owner")
        primary = complete_row(raw, additions[target])
        need(primary.get("reference_policy") == "historical"
             and primary.get("immutable_evidence") is True
             and "retained_original_derivation" not in primary,
             "Derived copy original owner is not an immutable one-hop original")
        owner = {"path": target, "identity": record["retained_identity"],
                 "post_baseline_origin": origins[target]}
        verify_retained_derivation(row["path"], record["original"], owner,
                                   record["source_to_current"], observed, L, migration)
    return {"baseline_files": len(baseline), "moves": len(moves),
            "edits": len(edits), "new_files": len(additions),
            "baseline_inverse_checks": checked_inverse,
            "explicit_post_baseline_origins": len(origins),
            "verified_retained_original_derivations": len(derived_rows),
            "all_current_tracked_files_owned_except_self_map": True}


def replace_map(expected_raw, successor):
    path = real_path(REPO / MAP)
    actual, info = stable_read(path, MAX_MAP)
    need(actual == expected_raw and mode_of(info.st_mode) == "100644",
         "Map changed before isolated replacement")
    temporary = path.with_name(path.name + ".union-accounting.pending")
    need(not temporary.exists() and not temporary.is_symlink(), "Map temporary exists")
    fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    with os.fdopen(fd, "wb") as stream:
        stream.write(successor)
        stream.flush()
        os.fsync(stream.fileno())
    need(stable_read(temporary, MAX_MAP)[0] == successor
         and stable_read(path, MAX_MAP)[0] == expected_raw,
         "Isolated map replacement preimage/readback differs")
    os.replace(temporary, path)
    directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)
    need(stable_read(path, MAX_MAP)[0] == successor, "Isolated map readback differs")


def run_gate(name, argv, timeout):
    global IN_GATE_FINALIZATION
    clock(timeout + RETAIN_SECONDS + 75)
    stdout = OUT / ("commands/" + name + ".stdout")
    stderr = OUT / ("commands/" + name + ".stderr")
    stdout.parent.mkdir(mode=0o700, exist_ok=True)
    real_path(stdout.parent, directory=True)
    record = {"name": name, "argv": argv, "cwd": str(REPO),
              "timeout_seconds": timeout, "returncode": None,
              "timed_out": False, "native_execution": False,
              "termination_reason": None, "term_sent": False,
              "kill_sent": False, "kill_reap_attempted": False}
    process = None
    started = time.monotonic()
    termination_started = None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            process = subprocess.Popen(argv, cwd=REPO, env=safe_environment(),
                                       stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                       start_new_session=True, shell=False)
            record["pid"] = process.pid
            record["owned_process_group"] = process.pid
            while process.poll() is None:
                now = time.monotonic()
                if termination_started is None and (
                        STOP_SIGNAL is not None or now - started >= timeout):
                    record["termination_reason"] = (
                        "REQUESTED_SIGNAL" if STOP_SIGNAL is not None else "DEADLINE")
                    record["timed_out"] = STOP_SIGNAL is None
                    record["stop_signal"] = STOP_SIGNAL
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                        record["term_sent"] = True
                    except ProcessLookupError:
                        pass
                    termination_started = now
                if termination_started is not None and now - termination_started >= 60:
                    record["kill_reap_attempted"] = True
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                        record["kill_sent"] = True
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=10)
                    break
                try:
                    process.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
            record["returncode"] = process.returncode
            out.flush()
            err.flush()
            os.fsync(out.fileno())
            os.fsync(err.fileno())
    finally:
        IN_GATE_FINALIZATION = True
        try:
            if process is not None and process.poll() is None:
                if not record["kill_reap_attempted"]:
                    record["kill_reap_attempted"] = True
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                        record["kill_sent"] = True
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=10)
                    except BaseException as cleanup_error:
                        record["cleanup_error"] = {
                            "type": type(cleanup_error).__name__,
                            "message": str(cleanup_error)}
            if process is not None:
                record["returncode"] = process.returncode
            record["elapsed_seconds"] = time.monotonic() - started
            record["process_started"] = process is not None
            record["direct_child_reaped"] = process is not None and process.poll() is not None
            record["stop_signal_observed"] = STOP_SIGNAL
            record["owned_gate_cleanup_complete"] = record["direct_child_reaped"]
            for key, path in (("stdout", stdout), ("stderr", stderr)):
                if path.exists():
                    record[key] = {"path": str(path), "identity": stream_identity(path)}
            COMMANDS.append(record)
            document("commands/" + name + ".json", record)
        finally:
            IN_GATE_FINALIZATION = False
    need(record["returncode"] == 0 and not record["timed_out"]
         and STOP_SIGNAL is None and record["owned_gate_cleanup_complete"],
         "Existing nonnative gate failed or stopped: " + name)
    return record


def export_owners(selection, raw_map, observed, baseline, B, label):
    maps = scan_map(raw_map, B)
    moves, edits, additions, old_to_new = maps[:4]
    inverse = {old_to_new.get(name, name): name for name in baseline}
    names = selection["selected_paths"]
    need(len(names) == selection["counts"]["unique_consumer_owner_paths"]
         and len(names) <= 512, "Finite documentation owner selection differs")
    entries = []
    missing = []
    for selected in names:
        name = relative(selected["path"])
        if name not in observed:
            missing.append(name)
            continue
        rows = []
        for collection, table in (("moves", moves), ("edits", edits), ("new_files", additions)):
            if name not in table:
                continue
            meta = table[name]
            body = raw_map[meta["start"]:meta["end"]]
            row = parse(body)
            saved = save("owner-selection-" + label + "/rows/" + str(len(entries)).zfill(4)
                         + "-" + collection + ".json", encoded(row))
            rows.append({"collection": collection, "index": meta["index"],
                         "json_pointer": "/" + collection + "/" + str(meta["index"]),
                         "raw_row_identity": identity(body), "complete_row": saved})
        addition = complete_row(raw_map, additions[name]) if name in additions else None
        entries.append({"path": name, "roles": selected["roles"],
                        "current_identity": observed[name],
                        "baseline_original_path": inverse.get(name),
                        "owners": rows,
                        "post_baseline_origin": addition.get("post_baseline_origin")
                            if addition else None})
    return document("owner-selection-" + label + "/manifest.json", {
        "schema": "p196.union-accounting.actual-owner-selection.v1",
        "map": {"path": MAP, **identity(raw_map)}, "preservation_base": BASE,
        "map_state": "PROPOSED_UNAPPLIED" if label == "proposed" else "ACTUAL_ISOLATED_CHECKOUT",
        "selected_count": len(names), "resolved_count": len(entries),
        "missing": missing, "entries": entries,
        "status": "COMPLETE" if not missing else "INCOMPLETE_MISSING_EXACT_PATHS",
        "documentation_sidecar_acceptance": False})


def retain_failure(error, stage, candidate, before_controls, allowed):
    result = {"schema": "p196.complete-union-accounting.failure.v1",
              "status": "FAILED_RETAIN_ISOLATED_CHECKOUT_AND_ALL_OUTPUTS",
              "phase": stage, "error_type": type(error).__name__, "error": str(error),
              "actual_stop_signal": STOP_SIGNAL,
              "candidate": candidate, "commands": COMMANDS,
              "rollback_performed": False, "native_runs": 0,
              "publication_performed": False, "old_R_state": "UNKNOWN"}
    observations = []
    for name in allowed:
        path = REPO / name
        try:
            if not path.exists():
                observations.append({"path": name, "status": "ABSENT"})
                continue
            raw, info = stable_read(path, MAX_MAP)
            saved = save("failure-observed/" + name + ".gz",
                         gzip.compress(raw, mtime=0))
            observations.append({"path": name, "status": "CAPTURED",
                                 "raw_identity": identity(raw),
                                 "mode": mode_of(info.st_mode), "image": saved})
        except BaseException as capture_error:
            observations.append({"path": name, "status": "CAPTURE_FAILED",
                                 "error_type": type(capture_error).__name__,
                                 "error": str(capture_error)})
    result["observed_outputs"] = observations
    try:
        result["git_controls_after"] = controls()
        result["git_controls_unchanged"] = result["git_controls_after"] == before_controls
    except BaseException as guard_error:
        result["git_control_observation_error"] = str(guard_error)
    document("failure-receipt.json", result)


def parse_index(expected):
    observed = {}
    for raw in git("ls-files", "--stage", "-z").split(b"\0"):
        if not raw:
            continue
        fields, name = raw.split(b"\t", 1)
        mode, oid, stage = fields.decode("ascii").split()
        path = relative(name.decode("utf-8"))
        need(stage == "0" and path not in observed, "Index conflict or duplicate stage")
        observed[path] = {"mode": mode, "git_blob": oid}
    need(observed == expected, "Index differs from the exact detached candidate")


def source_manifest(request, source_root):
    descriptor = request["source_manifest"]
    path = real_path(descriptor["path"])
    manifest = parse(bound(path, descriptor))
    need(manifest.get("schema") == "p196.complete-union-accounting.source-manifest.v1",
         "Wrong source-control manifest")
    files = manifest["files"]
    need("account_union.py" in files and "union_map_append_adapter.py" in files,
         "Required executable source is absent from manifest")
    need(len(files) <= 16, "Source-control file bound")
    for name, pin in files.items():
        raw = bound(source_root / relative(name), pin)
        need(identity(raw) == triple(pin), "Manifest member differs")
    need(real_path(__file__) == source_root / "account_union.py",
         "Invocation uses a different worker source")
    review(request["source_review"]["path"], request["source_review"],
           "UNION_ACCOUNTING_SOURCE", {"source_manifest": triple(descriptor)})
    return manifest


def interpreter(request):
    path = Path(sys.executable).resolve()
    need(request.get("runtime_binding_mode") == RUNTIME_POLICY
         and request.get("interpreter") is None and sys.dont_write_bytecode,
         "Reviewed same-process interpreter observation and -B are required")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid in (0, os.getuid())
         and not before.st_mode & 0o022, "Unsafe interpreter file")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        with os.fdopen(fd, "rb") as stream:
            raw = stream.read(64 * 1024 ** 2 + 1)
            need(stamp(os.fstat(stream.fileno())) == stamp(before), "Interpreter changed")
    finally:
        pass
    need(len(raw) <= 64 * 1024 ** 2
         and stamp(path.lstat()) == stamp(before), "Interpreter changed during observation")
    return {"path": str(path), **identity(raw)}


def runtime_directory(path):
    path = real_path(path, directory=True)
    value = path.lstat()
    return {"path": str(path), "device": value.st_dev, "inode": value.st_ino,
            "uid": value.st_uid, "filesystem_mode": stat.S_IMODE(value.st_mode)}


def refresh_runtime(observed):
    for key in ("repository", "output_parent", "output"):
        need(runtime_directory(observed[key]["path"]) == observed[key],
             "Actual runtime directory identity changed: " + key)
    now = interpreter({"runtime_binding_mode": RUNTIME_POLICY, "interpreter": None})
    need(now == observed["interpreter"], "Actual invoking interpreter changed")


def input_review_binding(request):
    return {
        "source_manifest": triple(request["source_manifest"]),
        "plan": triple(request["plan"]), "candidate": request["candidate"],
        "action": request["action"], "owner": request["owner"],
        "execution_authority": triple(request["execution_authority"]),
        "repository": str(Path(request["repository"]).absolute()),
        "output": str(Path(request["output"]).absolute()),
        "input_root": str(Path(request["input_root"]).absolute()),
        "runtime_binding_mode": RUNTIME_POLICY,
        "required_free_bytes": request["required_free_bytes"],
        "output_transport": request["output_transport"],
    }


def main():
    global OUT, REPO, PHASE, RETAINING, RUNTIME
    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    request_path = real_path(args.request)
    request_raw, info = stable_read(request_path)
    need(hashlib.sha256(request_raw).hexdigest() == args.request_sha256,
         "Actual request SHA256 differs")
    request = parse(request_raw)
    need(request.get("schema") == "p196.complete-union-accounting.request.v1"
         and request.get("action") in ("prepare-unapplied-map", "account-and-render"),
         "Explicit reviewed action required")
    source_root = real_path(Path(__file__).absolute().parent, directory=True)
    source_manifest(request, source_root)
    actual_python = interpreter(request)
    REPO = real_path(request["repository"], directory=True)
    need(all(REPO != Path(p) and not REPO.is_relative_to(p) for p in FORBIDDEN),
         "Canonical or historical runtime roots are forbidden")
    need(not source_root.is_relative_to(REPO), "External worker source required")
    need(request.get("runtime_binding_mode") == RUNTIME_POLICY
         and request.get("repository_identity") is None,
         "Repository runtime identity must be freshly observed, not supplied")
    observed_repo = runtime_directory(REPO)
    gitdir = real_path(REPO / ".git", directory=True)
    need(real_path(git("rev-parse", "--absolute-git-dir").decode().strip()) == gitdir,
         "Standalone isolated checkout required")
    need(not (gitdir / "objects/info/alternates").exists(),
         "Shared alternate object stores are outside this isolated worker")
    need(git("rev-parse", "--abbrev-ref", "HEAD").strip() == b"HEAD",
         "Worker requires detached HEAD")
    candidate = request["candidate"]
    need(set(candidate) == {"commit", "tree"}
         and git("rev-parse", "HEAD").decode().strip() == candidate["commit"]
         and git("rev-parse", "HEAD^{tree}").decode().strip() == candidate["tree"],
         "Actual candidate commit/tree differs")
    need(git("rev-parse", SOURCE_CUT + "^{tree}").decode().strip() == SOURCE_TREE,
         "Original0103 source tree unavailable or changed")
    output = Path(request["output"]).absolute()
    parent = real_path(output.parent, directory=True)
    need(not output.exists() and not output.is_symlink()
         and not output.is_relative_to(REPO) and not REPO.is_relative_to(output),
         "Fresh external output required")
    need(request.get("output_parent_identity") is None,
         "Output-parent runtime identity must be freshly observed, not supplied")
    observed_parent = runtime_directory(parent)
    authority = request["execution_authority"]
    bound(authority["path"], authority)
    need(isinstance(request["owner"], dict)
         and all(isinstance(request["owner"].get(key), str) and request["owner"][key]
                 for key in ("executor", "publication_owner"))
         and type(request["owner"].get("fence")) is int and request["owner"]["fence"] > 0,
         "Actual owner and positive fence metadata are unbound")
    inputs = Inputs(request["input_root"], request["inputs"])
    plan = inputs.packet(request["plan"])
    need(plan["candidate"] == candidate, "Input plan is for a different candidate")
    expected_binding = input_review_binding(request)
    review(request["input_review"]["path"], request["input_review"],
           "UNION_ACCOUNTING_INPUTS", expected_binding)
    available = os.statvfs(parent)
    need(available.f_bavail * available.f_frsize >= request["required_free_bytes"]
         and request["required_free_bytes"] >= 1024 ** 3,
         "Insufficient actual evidence/output capacity")
    output.mkdir(mode=0o700)
    OUT = real_path(output, directory=True)
    RUNTIME = {"schema": "p196.complete-union-accounting.runtime-observation.v1",
               "status": "ACTUAL_SAME_PROCESS_OBSERVATION_NOT_INDEPENDENT_REVIEW",
               "runtime_binding_mode": RUNTIME_POLICY,
               "original_request": identity(request_raw),
               "repository": observed_repo, "output_parent": observed_parent,
               "output": runtime_directory(OUT), "interpreter": actual_python,
               "owner": request["owner"], "execution_authority": triple(authority)}
    refresh_runtime(RUNTIME)
    document("runtime-observation.json", RUNTIME)
    document("request.original.json", request)
    save("request.original-bytes.json", request_raw)
    allowed = [MAP]
    before_controls = None
    try:
        PHASE = "complete-input-and-source-preflight"
        # No credentials or process environment values are copied into custody.
        sanitized = safe_environment()
        os.environ.clear()
        os.environ.update(sanitized)
        sys.dont_write_bytecode = True
        components = source_parts(plan, inputs)
        initial = tree(SOURCE_CUT)
        expected, chains = compose_inventory(initial, components)
        need(len(expected) == plan["counts"]["candidate_files"]
             and tree(candidate["commit"]) == expected,
             "Actual candidate has unexplained or missing component leaves")
        parse_index(expected)
        before_controls = controls()
        original_index, _ = stable_read(gitdir / "index", MAX_MAP)
        save("git/index.before", original_index)
        document("git/controls.before.json", before_controls)
        before = census(expected, "source-census.before.json")
        for chain in chains.values():
            tuple_matches(before[chain[-1]["entry"]["path"]], chain[-1]["entry"]["after"])
        original_map, _ = stable_read(REPO / MAP, MAX_MAP)
        need(identity(original_map) == MAP_PIN, "Original complete4d6 map differs")
        save("map/original.json.gz", gzip.compress(original_map, mtime=0))
        reject_cached_tool_bytecode()
        L, B, A, migration, C, adapter = load_controls(source_root)
        checkpoint = module("checkpoint_output_accounting",
                            source_root / "checkpoint_output_accounting.py", CHECKPOINT_HELPER_SHA)
        allowed = [MAP, *checkpoint.OUTPUTS, *A.OUTPUTS]
        need(len(allowed) == len(set(allowed)) == 17,
             "Exact map, checkpoint2 and catalog14 output scope required")
        need(not (REPO / "docs/catalog/archives.csv").exists()
             and not (REPO / "docs/catalog/archives.csv").is_symlink(),
             "Obsolete uncompressed catalog requires a separately accounted deletion")
        A.dependencies(REPO)
        baseline = tree(BASE)
        maps = scan_map(original_map, B)
        editor = Rows(original_map, L)
        held = fixed_rows(plan, inputs, original_map, maps, editor, before)
        relocate_generator_owner(original_map, maps, baseline, before, chains, editor)
        held.update(relocate_archival_owners(
            original_map, maps, baseline, before, initial, chains, held, editor, L, migration))
        update_baseline(original_map, maps, baseline, before, initial, chains,
                        held, editor, L, A, migration)
        update_additions(original_map, maps, baseline, before, initial, chains,
                         held, editor, L, A, migration)
        overlay = {"schema": "p196.union-accounting.exact-owner-operations.v1",
                   "base_commit": BASE, "operations": editor.operations}
        document("map/operations.json", overlay)
        refresh_inputs()
        need(controls() == before_controls, "Git controls changed before map composition")
        PHASE = "complete-map-compose-and-inverse"
        new_map, evidence = adapter.update(original_map, overlay, OUT, L)
        need(len(new_map) <= MAX_MAP and evidence["already_identical_operations"] == 0
             and evidence["applied_operations"] == len(editor.operations),
             "Map composition scope or freshness differs")
        document("map/full-forward-and-inverse.json", evidence)
        proposed_image = save("map/proposed.json.gz", gzip.compress(new_map, mtime=0))
        map_validation = validate_map(new_map, before, baseline, L, B, migration, C, A.OUTPUTS)
        document("map/proposed-validation.json", map_validation)
        owner_selection = inputs.packet(plan["owner_selection"])
        owner_export = export_owners(owner_selection, new_map, before, baseline, B, "proposed")
        refresh_inputs()
        need(controls() == before_controls, "Git controls changed during preparation")
        source_recheck = census(expected, "source-census.prepared.json")
        need(source_recheck == before, "Current source changed during map preparation")
        document("map/preparation-receipt.json", {
            "schema": "p196.complete-union-accounting.prepared-map.v1",
            "status": "PREPARED_UNAPPLIED_EXACT_MAP",
            "executed": True, "action": request["action"], "candidate": candidate,
            "map_before": MAP_PIN, "map_after": identity(new_map),
            "map_image": proposed_image, "operations": len(editor.operations),
            "preservation": map_validation, "owner_export": owner_export,
            "owner_export_map_state": "PROPOSED_UNAPPLIED",
            "current_source_bytes_actually_checked": True,
            "interpreter": actual_python, "native_runs": 0,
            "old_R_or_stage_execution_recreated": False})
        if request["action"] == "prepare-unapplied-map":
            document("terminal-receipt.json", {
                "schema": "p196.complete-union-accounting.terminal.v1",
                "status": "PASSED_PREPARATION_ONLY_CHECKOUT_UNCHANGED",
                "executed": True, "candidate": candidate, "map_after": identity(new_map),
                "checkout_writes": 0, "catalog_write_invocations": 0,
                "native_runs": 0, "publication_performed": False,
                "owner_export": owner_export, "owner_export_map_state": "PROPOSED_UNAPPLIED",
                "git_controls_unchanged": True, "source_recheck_complete": True})
            return 0
        PHASE = "isolated-map-accounting"
        clock(6300 + RETAIN_SECONDS)
        refresh_inputs()
        replace_map(original_map, new_map)
        controls_before_history_setup = before_controls
        PHASE = "canonical-checkpoint-history-setup"
        before_controls, history_setup = checkpoint.history_setup(
            sys.modules[__name__], before, new_map, candidate)
        document("git/controls.after-history-setup.json", before_controls)
        clock(6300 + RETAIN_SECONDS)
        PHASE = "checkpoint-output-preimage-capture"
        checkpoint_capture = checkpoint.capture(
            sys.modules[__name__], new_map, baseline, B, L, migration)
        PHASE = "canonical-checkpoint-write"
        checkpoint_gate = run_gate("checkpoint-generated-write",
            [sys.executable, "-B", "tools/audit_checkpoints.py",
             "--write", "--check", "--verify-generated"], checkpoint.CHECKPOINT_SECONDS)
        checkpoint_execution = checkpoint.generated_receipt(sys.modules[__name__], checkpoint_gate)
        PHASE = "checkpoint-output-preservation-accounting"
        checkpoint_map, checkpoint_source, checkpoint_receipt = checkpoint.account(
            sys.modules[__name__], checkpoint_capture, baseline, before, B, L, A,
            migration, C, adapter, checkpoint_execution)
        refresh_inputs()
        need(controls() == before_controls, "Git controls changed during checkpoint generation/accounting")
        custody_root = OUT / "catalog-custody"
        custody_root.mkdir(mode=0o700)
        custody = A.Custody(REPO, custody_root, candidate["commit"])
        capture = A.capture_catalog(REPO, custody_root / "capture",
                                    candidate["commit"], custody=custody)
        PHASE = "existing-catalog-write"
        completed = A.run_catalog(capture,
            [sys.executable, "-B", "tools/research_catalog.py", "--write"],
            custody_root / "catalog-write.log", timeout=1500)
        need(completed.returncode == 0, "Existing single catalog write failed")
        PHASE = "existing-catalog-preservation-accounting"
        A.account_catalog(capture)
        final_map, _ = stable_read(REPO / MAP, MAX_MAP)
        final_expected = dict(expected)
        for name in allowed:
            final_expected[name] = stream_identity(REPO / name)
        final_source = census(final_expected, "source-census.after.json")
        need(all(final_source[name] == before[name] for name in before if name not in allowed),
             "A source outside the exact map/checkpoint2/catalog14 scope changed")
        final_validation = validate_map(final_map, final_source, baseline, L, B,
                                        migration, C, A.OUTPUTS)
        document("map/final-validation.json", final_validation)
        PHASE = "unchanged-preservation-and-catalog-gates"
        run_gate("physical-preservation",
                 [sys.executable, "-B", "tools/physical_migration.py", "--check"], 900)
        run_gate("catalog-read-only-check",
                 [sys.executable, "-B", "tools/research_catalog.py", "--check"], 1500)
        run_gate("independent-catalog-payload-audit",
                 [sys.executable, "-B", "tools/audit_catalog_payloads.py",
                  "--root", str(REPO), "--output", str(OUT / "catalog-payload-audit.json")], 1500)
        final_recheck = census(final_expected, "source-census.final.json")
        need(final_recheck == final_source, "A read-only final gate changed source")
        refresh_inputs()
        need(controls() == before_controls, "Git index, refs, HEAD or configuration changed")
        final_export = export_owners(owner_selection, final_map, final_source,
                                    baseline, B, "final")
        save("map/final.json.gz", gzip.compress(final_map, mtime=0))
        catalog_custody = A.cleanup_decision(custody)
        need(catalog_custody["complete"], "Existing catalog custody is incomplete")
        document("terminal-receipt.json", {
            "schema": "p196.complete-union-accounting.terminal.v1",
            "status": "PASSED_ISOLATED_MAP_AND_CATALOG_ACCOUNTING_NOT_PUBLISHED",
            "executed": True, "candidate": candidate, "map_before": MAP_PIN,
            "map_after": identity(final_map), "changed_paths": allowed,
            "git_controls_unchanged": before_controls == controls_before_history_setup,
            "git_controls_unchanged_after_explicit_history_setup": True,
            "protected_HEAD_index_refs_config_unchanged": all(
                before_controls[key] == old for key, old in controls_before_history_setup.items()
                if key != "shallow"),
            "explicit_checkpoint_history_setup": history_setup,
            "all_other_source_bytes_and_modes_unchanged": True,
            "checkpoint_write_invocations": 1, "checkpoint_output_count": 2,
            "checkpoint_accounting_receipt": checkpoint_receipt,
            "checkpoint_generated_inputs": checkpoint_execution,
            "catalog_write_invocations": 1, "catalog_read_only_check_invocations": 1,
            "existing_nonnative_gate_results": COMMANDS,
            "catalog_custody": catalog_custody, "preservation": final_validation,
            "owner_export": final_export, "owner_export_map_state": "ACTUAL_ISOLATED_CHECKOUT",
            "native_runs": 0, "publication_performed": False,
            "old_R_or_stage_execution_recreated": False})
        return 0
    except BaseException as error:
        RETAINING = True
        try:
            retain_failure(error, PHASE, candidate, before_controls, allowed)
        except BaseException as custody_error:
            print("Failure custody incomplete: " + repr(custody_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    raise SystemExit(main())
