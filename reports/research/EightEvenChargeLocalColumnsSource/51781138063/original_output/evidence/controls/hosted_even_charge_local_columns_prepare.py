#!/usr/bin/env python3
"""Freeze the reviewed EvenCharge and LocalColumns sources from exact native11 source custody.
Metadata only: no Lean, checker, intake, source generator, graph, or predicate.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, hashlib, json, os, re, resource, shutil, signal, stat
import subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-even-charge-local-columns-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-even-charge-local-columns-source-prepare01.yml"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "741334e977cc7304bdbd665e2e018a301e0b8d82"
SOURCE_TREE = "067636fc96b6ea46caa943d57412eb6baf66d801"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/native11_source_pins.json"
SOURCE_PLAN_SHA = "9d16ab3a08ec9b2d248d70389a6ac60a5b834402a0a0ab36db40574dde3a3520"
SOURCE_PLAN_BYTES = 337323
SOURCE_BUNDLE = {
    "path":"reports/research/EightPrefixFoundation/51727449142/original_output/freeze/native11_source.bundle",
    "sha256":"55ac9300d6f4fc78246c776333c01c3e9ee1edc42ef2bb2b314da4e9b78a070d","bytes":4820343}
ACCEPTED = {
    "pairs":615,
    "source_plan_sha256":"becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70",
    "intake_receipt_sha256":"a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e",
    "modules_sha256":"5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae"}
MAP_BINDING = {"path":"reports/research/EightPrefixCertificateNative/e8-native-0010-51700350288/accepted615/modules.json",
    "sha256":ACCEPTED["modules_sha256"],"bytes":1788830}
GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
DED = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
SOURCE_AGENTS = {"path":"AGENTS.md","sha256":"7f51b34b7a31386131bbada4eb306b94879bd59814b3bc9a0af38432e606d60e","bytes":3169}
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
MIB = 1048576
LIMITS = {"cpu_affinity_count":1,"address_space_bytes":8*1024**3,
          "cpu_seconds":1200,"wall_seconds":1260}
TARGET_MODULES = [
    "P196.NeutralNineCap.EightBulkEvenCharge",
    "P196.NeutralNineCap.EightBulkLocalColumns"]
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources/"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/even_charge_local_columns01_source_pins.json"
LOCAL_BRANCH = "e8-native-source/e8-even-charge-local-columns01"
DEADLINE = None

def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(MIB), b""):
            h.update(block)
    return h.hexdigest()


def unique(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "Duplicate JSON key")
        value[key] = item
    return value


def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique, parse_constant=reject_constant)


def write_json(path, value, replace=False):
    path = Path(path)
    target = path.with_name(path.name + ".tmp") if replace else path
    with target.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write("\n"); stream.flush(); os.fsync(stream.fileno())
    if replace:
        os.replace(target, path)


def relative(value):
    need(isinstance(value, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", value), "Unsafe relative path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and all(x not in ("", ".", "..") for x in value.split("/")),
         "Noncanonical relative path")
    need(p.as_posix() == value, "Noncanonical spelling")
    return p


def digest(value, size=64):
    need(isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(size) + "}", value), "Invalid digest")
    return value


def regular(root, name):
    p = Path(root).joinpath(*relative(name).parts)
    need(p == p.resolve() and p.resolve().is_relative_to(root), "Aliased file")
    need(stat.S_ISREG(p.lstat().st_mode), "Expected regular file")
    return p


def pinned(root, binding):
    need(isinstance(binding, dict) and set(binding) == {"path", "sha256", "bytes"}, "Invalid descriptor")
    digest(binding["sha256"])
    need(type(binding["bytes"]) is int and binding["bytes"] >= 0, "Invalid byte count")
    p = regular(root, binding["path"])
    need(p.stat().st_size == binding["bytes"] and sha(p) == binding["sha256"], "Pinned file mismatch")
    return p


def clean_env():
    env = dict(os.environ)
    for key in list(env):
        upper = key.upper()
        if upper.startswith(("GITHUB_", "ACTIONS_", "GIT_")) or any(
                word in upper for word in ("TOKEN", "PASSWORD", "SECRET", "CREDENTIAL", "AUTHORIZATION")):
            env.pop(key, None)
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", LANG="C", LC_ALL="C",
        GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_SYSTEM=os.devnull, GIT_CONFIG_GLOBAL=os.devnull,
        GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")
    return env


def remaining():
    need(DEADLINE is not None, "Phase deadline absent")
    value = DEADLINE - time.monotonic()
    need(value > 0, "Phase wall deadline exhausted")
    return value


def resource_limits():
    global DEADLINE
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
    DEADLINE = time.monotonic() + LIMITS["wall_seconds"]
    def timeout(signum, frame):
        signal.setitimer(signal.ITIMER_REAL, 0)
        raise TimeoutError("Metadata phase wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.signal(signal.SIGTERM, timeout)
    signal.signal(signal.SIGINT, timeout)
    signal.setitimer(signal.ITIMER_REAL, LIMITS["wall_seconds"])


def command(c, label, argv, cwd, timeout=180):
    need(re.fullmatch(r"[a-z][a-z0-9_-]{0,79}", label), "Invalid command label")
    prefix = c["evidence"] / (c["phase"] + "-" + label)
    started = time.monotonic()
    record = {"argv": [str(x) for x in argv], "cwd": str(cwd), "status": "STARTED"}
    write_json(prefix.with_suffix(".started.json"), record)
    child = None
    try:
        with prefix.with_suffix(".stdout.log").open("xb") as out, prefix.with_suffix(".stderr.log").open("xb") as err:
            child = subprocess.Popen(record["argv"], cwd=cwd, env=clean_env(),
                stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True)
            child.wait(timeout=min(timeout, remaining()))
        record.update(exit_code=child.returncode, status="PASS" if child.returncode == 0 else "FAILED")
        need(child.returncode == 0, "Metadata command failed: " + label)
    except BaseException as error:
        record.update(status="FAILED", error_type=type(error).__name__)
        raise
    finally:
        if child is not None and child.poll() is None:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait(timeout=5)
        record["seconds"] = time.monotonic() - started
        if child is not None:
            record["exit_code"] = child.returncode
        for suffix in ("stdout.log", "stderr.log"):
            path = prefix.with_suffix("." + suffix)
            if path.exists():
                record[suffix] = {"bytes": path.stat().st_size, "sha256": sha(path)}
        write_json(prefix.with_suffix(".json"), record)
    raw = prefix.with_suffix(".stdout.log")
    need(raw.stat().st_size <= 2 * MIB, "Metadata command stdout bound")
    return raw.read_text(encoding="utf-8")


def git(c, label, argv):
    executable = shutil.which("git")
    need(executable is not None, "Git unavailable")
    return command(c, label, [executable, "-c", "core.hooksPath=" + os.devnull,
        "-c", "core.fsmonitor=false", *argv], c["source_repo"])


def check_source(c, label, commit=SOURCE, tree=SOURCE_TREE):
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == commit, "Source HEAD mismatch")
    need(git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == tree, "Source tree mismatch")
    need(git(c, label + "-clean", ["status", "--porcelain=v1", "--untracked-files=all"]) == "",
         "Source checkout is not clean")


def first_attempt(c):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, request, fp, code, message, headers, newurl):
            return None
    token = os.environ.pop("GH_TOKEN", None)
    need(isinstance(token, str) and token, "Restore requires authorized read-only API token")
    opener = urllib.request.build_opener(NoRedirect())
    def api(suffix):
        request = urllib.request.Request("https://api.github.com/repos/" + REPO + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "User-Agent": "e8-native11-foundation-prepare", "X-GitHub-Api-Version": "2022-11-28"})
        with opener.open(request, timeout=min(30, remaining())) as response:
            need(response.status == 200, "GitHub metadata response failed")
            raw = response.read(2 * MIB + 1)
        need(len(raw) <= 2 * MIB, "GitHub metadata size bound")
        return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)
    ctx = c["context"]["context"]
    current = api("/actions/runs/" + ctx["run_id"])
    need(str(current["id"]) == ctx["run_id"] and current["head_sha"] == ctx["workflow_source_commit"],
         "Actual run identity differs")
    need(current["head_branch"] == BRANCH and current["run_attempt"] == 1 and current["path"] == WORKFLOW,
         "Actual workflow identity differs")
    runs = api("/actions/workflows/" + str(current["workflow_id"]) +
               "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
    need(runs["total_count"] == len(runs["workflow_runs"]) == 1, "Prior branch run exists")
    need(str(runs["workflow_runs"][0]["id"]) == ctx["run_id"], "Different branch run")
    del token
    write_json(c["evidence"] / "FIRST_ATTEMPT_GUARD.json",
        {"status": "PASS", "context": c["context"], "actual_run": current, "actual_branch_runs": runs})


def copy_file(source, destination):
    source, destination = Path(source), Path(destination)
    need(source == source.resolve() and stat.S_ISREG(source.lstat().st_mode), "Copy source must be regular")
    need(not os.path.lexists(destination) and destination == destination.resolve(), "Copy destination not fresh")
    before = {"sha256": sha(source), "bytes": source.stat().st_size}
    destination.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, destination.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing, MIB)
        outgoing.flush(); os.fsync(outgoing.fileno())
    need(source.stat().st_size == destination.stat().st_size == before["bytes"] and
         sha(source) == sha(destination) == before["sha256"], "Copy byte readback failed")
    return before


def inventory(root, max_files=4096, max_bytes=256 * MIB):
    need(root.is_dir() and root == root.resolve(), "Canonical inventory root required")
    rows, total = [], 0
    for path in sorted(root.rglob("*")):
        need(path == path.resolve() and not path.is_symlink(), "Inventory path alias")
        if path.is_dir():
            continue
        need(stat.S_ISREG(path.lstat().st_mode), "Unsupported inventory path type")
        name = relative(path.relative_to(root).as_posix()).as_posix()
        total += path.stat().st_size
        need(len(rows) < max_files and total <= max_bytes, "Owned source inventory bound exceeded")
        rows.append({"path": name, "sha256": sha(path), "bytes": path.stat().st_size})
    return rows


def git_status(c, label):
    raw = git(c, label, ["status", "--porcelain=v1", "-z", "--untracked-files=all"])
    items = {}
    for text in raw.split("\0"):
        if not text:
            continue
        need(len(text) >= 4 and text[2] == " ", "Unsupported Git status record")
        code, name = text[:2], relative(text[3:]).as_posix()
        need(code in ("??", " M", "A ", "M ") and name not in items, "Unexpected Git change type")
        items[name] = code
    return items


def catalog_outputs(c):
    source = regular(c["source_repo"], "tools/research_catalog.py")
    need(sha(source) == CATALOG_SHA and sha(regular(c["source_repo"], "tools/verify.py")) == VERIFY_SHA,
         "Original source-validation tools changed")
    tree = ast.parse(source.read_text(encoding="utf-8"))
    nodes = [node.value for node in tree.body if isinstance(node, ast.Assign) and
             any(isinstance(target, ast.Name) and target.id == "OUTPUTS" for target in node.targets)]
    need(len(nodes) == 1, "Original research_catalog.OUTPUTS is not unique")
    outputs = ast.literal_eval(nodes[0])
    need(isinstance(outputs, tuple) and len(outputs) == len(set(outputs)) == 12 and
         all(isinstance(name, str) and name.startswith("docs/") for name in outputs),
         "Unexpected original catalog output interface")
    for name in outputs:
        relative(name)
    return outputs


def limited_source_command(c, label, arguments, memory_bytes):
    need(memory_bytes in (512 * MIB, 2 * 1024**3), "Unexpected source-maintenance memory bound")
    # This fixed launcher changes only the child address-space limit. The driver
    # and original metadata tools retain their original 8 GiB hard limit.
    code = ("import os,resource,sys; "
            "resource.setrlimit(resource.RLIMIT_AS,(int(sys.argv[1]),)*2); "
            "os.environ['MALLOC_ARENA_MAX']='1'; "
            "os.execv(sys.executable,[sys.executable]+sys.argv[2:])")
    return command(c, label, [sys.executable, "-c", code, str(memory_bytes), *arguments],
                   c["source_repo"], LIMITS["wall_seconds"])



def bundle_header(path, expected_commit, expected_ref):
    with path.open("rb") as stream:
        need(stream.readline(128) == b"# v2 git bundle\n", "Expected Git v2 bundle")
        lines = []
        for _ in range(128):
            line = stream.readline(65537)
            need(line and len(line)<=65536 and line.endswith(b"\n"), "Bounded bundle header")
            if line == b"\n":
                break
            lines.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded bundle header")
    need([x[1:].split(" ",1)[0] for x in lines if x.startswith("-")] == [BASE], "Wrong prerequisite")
    need([x for x in lines if not x.startswith("-")] == [expected_commit+" "+expected_ref], "Wrong bundle head")


def prepare_source(c):
    first_attempt(c)
    check_source(c,"original-base",BASE,BASE_TREE)
    need(git(c,"nonshallow",["rev-parse","--is-shallow-repository"]).strip()=="false","Nonshallow source required")
    bundle = pinned(c["controls"],SOURCE_BUNDLE)
    ref = "refs/heads/e8-native-source/e8-native-0011"
    bundle_header(bundle,SOURCE,ref)
    git(c,"bundle-verify",["bundle","verify",str(bundle)])
    need(git(c,"bundle-heads",["bundle","list-heads",str(bundle)]).strip()==SOURCE+" "+ref,"Bundle heads differ")
    git(c,"bundle-fetch",["-c","transfer.fsckObjects=true","-c","fetch.fsckObjects=true",
        "-c","protocol.file.allow=always","fetch","--no-tags","--no-recurse-submodules",
        "--no-write-fetch-head",str(bundle),ref])
    git(c,"source-checkout",["checkout","--detach",SOURCE])
    check_source(c,"original-source")
    old_path = pinned(c["source_repo"],{"path":SOURCE_PLAN_PATH,"sha256":SOURCE_PLAN_SHA,"bytes":SOURCE_PLAN_BYTES})
    old = read_json(old_path)
    p = c["plan"]
    new_path = pinned(c["controls"],p["proof_plan"])
    new = read_json(new_path)
    source_paths = {n:pinned(c["controls"],b) for n,b in p["sources"].items()}
    review_paths = {n:pinned(c["controls"],b) for n,b in p["source_reviews"].items()}
    accepted = read_json(pinned(c["controls"],MAP_BINDING))
    need(len(accepted)==615 and all(name not in accepted for name in TARGET_MODULES),"Actual615 membership differs")
    need(old["native_input"]==new["native_input"]==ACCEPTED,"Original615 tuple differs")
    need(old["runner_sha256"]==new["runner_sha256"]==GATE and
         old["intake_sha256"]==new["intake_sha256"]==B00 and
         old["utility_sha256"]==new["utility_sha256"]==UTILITY,"Proof controls differ")
    need(new["required_result_intake"]==old["required_result_intake"] and
         new["required_result_intake"]["sha256"]==DED,"Result intake differs")
    allowed = {"branch","proposal_parent_commit","target_order","modules","target_counts",
               "scope","even_charge_local_columns_staging"}
    need(all(old.get(k)==new.get(k) for k in set(old)|set(new) if k not in allowed),"Unsupported proof-plan change")
    need(new["branch"]==LOCAL_BRANCH and new["proposal_parent_commit"]==SOURCE,"New source branch or parent differs")
    order = new["target_order"]
    need(len(order)==2 and order==TARGET_MODULES,"Only the fixed EvenCharge and LocalColumns targets are allowed")
    need(set(new["modules"])==set(source_paths)==set(review_paths)==set(order),"Source/review target set differs")
    need(not set(order).intersection(accepted),"Accepted source repetition is forbidden")
    need(new["even_charge_local_columns_staging"]["mathematical_source_reviews"]==p["source_reviews"],
         "Actual independent source reviews are not bound")
    ready,seen = set(accepted),set()
    endpoint_count = 0
    def visit(name):
        if name in seen:
            return
        need(name in accepted,"Dependency missing from actual615")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    def scoped_endpoints(text, expected, literal=False):
        ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        assert len(ns) == 1 and ends == ns
        active, resolved = None, []
        for line in text.splitlines():
            begin = re.fullmatch(r"\s*namespace\s+([A-Za-z0-9_.]+)\s*", line)
            end = re.fullmatch(r"\s*end\s+([A-Za-z0-9_.]+)\s*", line)
            printed = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*", line)
            if begin:
                assert active is None
                active = begin[1]
            elif end:
                assert active == end[1]
                active = None
            elif printed:
                assert active == ns[0]
                name = printed[1] if "." in printed[1] else active+"."+printed[1]
                assert name.startswith(active+".")
                assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",name[len(active)+1:])
                resolved.append(name)
            elif re.match(r"^\s*#print\b",line):
                raise ValueError("Unsupported endpoint print")
        assert active is None and resolved == expected
        assert len(set(resolved)) == len(resolved)
        assert (len(resolved) == 0) is literal
    for name in order:
        src,item = source_paths[name],new["modules"][name]
        expected_path = SOURCE_PREFIX+name.replace(".","/")+".lean"
        need(item["module"]==name and item["path"]==expected_path and
             item["sha256"]==sha(src) and item["bytes"]==src.stat().st_size,"New source binding differs")
        need(item["definition_only"] is False and len(item["endpoints"])>0 and
             item["classification"]=="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE" and
             item["new_mathematical_credit"] is True,"New endpoint/classification scope differs")
        text = src.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$",text,re.M)==item["imports"],"Source imports differ")
        need(re.findall(r"^set_option .+$",text,re.M)==item["options"],"Source options differ")
        ns = name.removeprefix("P196.")
        need(re.findall(r"^namespace (\S+)$",text,re.M)==[ns],"Expected one module namespace")
        scoped_endpoints(text,item["endpoints"],False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b",text),"Unacceptable source token")
        for child in item["imports"]:
            need(child.startswith("P196.") and child in ready,"Import must be accepted or an earlier exact target")
            if child in accepted:
                visit(child)
        ready.add(name)
        endpoint_count += len(item["endpoints"])
    need(new["target_counts"]=={"modules":len(order),"restoration_modules":0,"new_proof_modules":len(order),
         "literal_data_modules":0,"printed_endpoints":endpoint_count,"restored_endpoints":0,
         "new_endpoints":endpoint_count},"Target counts differ")
    need(len(seen)==new["even_charge_local_columns_staging"]["accepted_dependency_count"],"Dependency count differs")
    for b in old["evidence"]+old["support_files"]:
        pinned(c["source_repo"],{k:b[k] for k in ("path","sha256","bytes")})
    for path,key in ((new["runner_path"],"runner_sha256"),(new["intake_path"],"intake_sha256"),
                     (new["utility_path"],"utility_sha256")):
        need(sha(regular(c["source_repo"],path))==new[key],"Original control bytes changed")
    pinned(c["source_repo"],new["required_result_intake"])
    need(git(c,"tools-tree",["rev-parse",SOURCE+":tools"]).strip()==TOOLS_TREE,"Source tools tree changed")
    writes = []
    prepared = [(new["modules"][n]["path"],source_paths[n]) for n in order]+[(NEW_PLAN,new_path)]
    for path,source in prepared:
        b = copy_file(source,c["source_repo"]/relative(path))
        writes.append({"path":path,**b})
    need(git_status(c,"exact-staged-inputs")=={x["path"]:"??" for x in writes},"Unexpected source changes")
    write_json(c["evidence"]/"SOURCE_INPUTS.json",{"status":"SYMBOLIC_SOURCES_STAGED_NOT_COMPILED",
        "files":writes,"source_reviews":p["source_reviews"],"accepted_input":ACCEPTED,
        "accepted_dependency_count":len(seen),"accepted_dependency_bindings":{n:accepted[n] for n in sorted(seen)},
        "original_foundation_run_untouched":51731625925,"new_acceptance":False})
    for index,name in enumerate(order):
        copy_file(review_paths[name],c["evidence"]/("MATHEMATICAL_SOURCE_REVIEW_"+str(index)+".json"))
    return new,writes


def maintain(c,writes):
    outputs = catalog_outputs(c)
    need(not set(outputs).intersection(x["path"] for x in writes),"Sources overlap generated catalog")
    limited_source_command(c,"catalog-write",["tools/research_catalog.py","--write"],512*MIB)
    limited_source_command(c,"catalog-check",["tools/research_catalog.py","--check"],512*MIB)
    stdout = limited_source_command(c,"changed-source-check",
        ["tools/verify.py","--changed",SOURCE],2*1024**3)
    need("0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in stdout and
         "[axioms] 0 endpoints checked" in stdout and "ALL CHECKS PASSED (changed files only" in stdout,
         "Changed-only metadata scope differs; no mathematical acceptance")
    agents = pinned(c["source_repo"],SOURCE_AGENTS)
    later_audits = ("audit_checkpoints","audit_preservation")
    need(all("tools/"+name+".py" not in agents.read_text(encoding="utf-8") and
        not (c["source_repo"]/"tools"/(name+".py")).exists() for name in later_audits),
        "Frozen source instructions/tools differ; review their required audits")
    limited_source_command(c,"check-references",["tools/check_references.py","--check"],512*MIB)
    need(git(c,"unchanged-tools",["diff","--name-only",SOURCE,"--","tools"])=="","Original tools changed")
    changed = git_status(c,"maintained-changes")
    need(set(changed)<=set(outputs)|{x["path"] for x in writes},"Unexpected maintenance output")
    need({x["path"] for x in writes}<=set(changed),"A staged input disappeared")
    for b in writes:
        pinned(c["source_repo"],b)
    result = {"status":"SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE","source_base":SOURCE,
        "catalog_outputs":list(outputs),"catalog_sha256":CATALOG_SHA,"verify_sha256":VERIFY_SHA,
        "original_tools_tree":TOOLS_TREE,"tool_changes":0,"new_tool_tests_required":False,
        "selected_proof_modules":0,"printed_endpoints":0,"new_mathematical_acceptance":False,
        "source_snapshot_instructions":SOURCE_AGENTS,"unavailable_later_snapshot_tools":list(later_audits),
        "current_main_publication_audits":"NOT_RUN_REQUIRED_SEPARATELY_BEFORE_MAIN_INTEGRATION"}
    write_json(c["evidence"]/"SOURCE_VALIDATION.json",result)
    return changed,result


def freeze_source(c,plan,changed,validation):
    out = c["root"]/"freeze"
    need(not os.path.lexists(out),"Preserve previous freeze")
    out.mkdir()
    rows = []
    for name in sorted(changed):
        b = copy_file(regular(c["source_repo"],name),out/"changed_files"/relative(name))
        rows.append({"path":name,**b,"status_before_stage":changed[name]})
    write_json(out/"CHANGED_FILES.json",{"status":"EXACT_SOURCE_DELTA_SAVED_BEFORE_GIT_MUTATION",
        "parent":SOURCE,"files":rows,"all_original_sources_preserved":True})
    copy_file(regular(c["source_repo"],NEW_PLAN),out/"even_charge_local_columns_source_pins.json")
    need(git(c,"branch-absent",["for-each-ref","--format=%(refname)","refs/heads/"+LOCAL_BRANCH])=="",
         "Preserve previous local branch")
    git(c,"branch-create",["checkout","-b",LOCAL_BRANCH])
    names = sorted(changed)
    for i in range(0,len(names),64):
        git(c,"stage-"+str(i//64),["add","--",*names[i:i+64]])
    staged = git(c,"staged-names",["diff","--cached","--name-only","-z",SOURCE]).split("\0")
    need({x for x in staged if x}==set(names),"Git staged source differs")
    need(git(c,"unstaged",["diff","--name-only","-z"])=="","Source changed after staging")
    for b in rows:
        pinned(c["source_repo"],{k:b[k] for k in ("path","sha256","bytes")})
    git(c,"staged-diff",["diff","--cached","--binary","--no-ext-diff","--no-textconv",
        "--output="+str(out/"SOURCE_DELTA.patch"),SOURCE,"--"])
    tree = digest(git(c,"candidate-tree",["write-tree"]).strip(),40)
    write_json(out/"COMMIT_INTENT.json",{"status":"VALIDATED_SOURCE_COMMIT_INTENT",
        "parent":SOURCE,"tree":tree,"local_branch":LOCAL_BRANCH,"validation":validation,
        "proof_plan_sha256":sha(out/"even_charge_local_columns_source_pins.json"),"new_acceptance":False})
    git(c,"commit",["-c","user.name=E8 source preparation","-c","user.email=e8-source@invalid.example",
        "-c","commit.gpgsign=false","commit","--no-gpg-sign","-m",
        "Preserve pending EvenCharge and LocalColumns sources"])
    commit = digest(git(c,"actual-commit",["rev-parse","HEAD"]).strip(),40)
    need(git(c,"actual-parent",["rev-parse","HEAD^"]).strip()==SOURCE,"Unexpected source parent")
    check_source(c,"frozen-source",commit,tree)
    write_json(out/"ACTUAL_SOURCE_COMMIT.json",{"status":"LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit":commit,"source_tree":tree,"parent_commit":SOURCE,"local_branch":LOCAL_BRANCH,
        "remote_ref_mutations":0,"new_acceptance":False})
    bundle = out/"even_charge_local_columns_source.bundle"
    git(c,"new-bundle",["bundle","create",str(bundle),"refs/heads/"+LOCAL_BRANCH,"^"+BASE])
    bundle_header(bundle,commit,"refs/heads/"+LOCAL_BRANCH)
    git(c,"new-bundle-verify",["bundle","verify",str(bundle)])
    need(git(c,"new-bundle-heads",["bundle","list-heads",str(bundle)]).strip()==
         commit+" refs/heads/"+LOCAL_BRANCH,"Frozen bundle heads differ")
    check_source(c,"final-source",commit,tree)
    for b in rows:
        pinned(c["source_repo"],{k:b[k] for k in ("path","sha256","bytes")})
    result = {"schema":"e8-even-charge-local-columns-source-freeze-receipt-v1","status":"SYMBOLIC_SOURCES_FROZEN_NOT_COMPILED",
        "source_commit":commit,"source_tree":tree,"parent_commit":SOURCE,"bundle_base":BASE,
        "branch":LOCAL_BRANCH,"bundle":{"path":bundle.name,"sha256":sha(bundle),"bytes":bundle.stat().st_size},
        "source_plan":{"path":NEW_PLAN,"sha256":sha(out/"even_charge_local_columns_source_pins.json"),
            "bytes":(out/"even_charge_local_columns_source_pins.json").stat().st_size},
        "accepted_input":ACCEPTED,"source_reviews":c["plan"]["source_reviews"],
        "changed_files_sha256":sha(out/"CHANGED_FILES.json"),"source_delta_sha256":sha(out/"SOURCE_DELTA.patch"),
        "source_validation_sha256":sha(c["evidence"]/"SOURCE_VALIDATION.json"),
        "target_count":len(plan["target_order"]),
        "printed_endpoints":sum(len(x["endpoints"]) for x in plan["modules"].values()),
        "literal_modules":0,"proof_modules":len(plan["target_order"]),
        "new_lean_or_checker_calls":0,"intake_calls":0,"predicate_or_graph_queries":0,
        "remote_ref_mutations":0,"all_new_targets_uncompiled":True,"new_acceptance":False}
    write_json(out/"FREEZE_RECEIPT.json",result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("controls","source-repo","root","plan","plan-sha256"):
        parser.add_argument("--"+name,required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted")
    resource_limits()
    controls,repo,root = (Path(x).absolute() for x in (args.controls,args.source_repo,args.root))
    need(controls==controls.resolve() and repo==repo.resolve() and root==root.resolve(),"Aliased root")
    need(controls.is_dir() and repo.is_dir() and root.is_dir(),"Missing workflow root")
    need(repo==controls/"e8-even-charge-local-columns-source","Unexpected isolated source checkout")
    need(not root.is_relative_to(controls) and not controls.is_relative_to(root),"Overlapping work roots")
    pp = Path(args.plan).absolute()
    need(pp.is_relative_to(controls) and sha(regular(controls,pp.relative_to(controls).as_posix()))==
         digest(args.plan_sha256),"Control plan mismatch")
    plan = read_json(pp)
    need(set(plan)=={"schema","binding_status","repository","branch","workflow_path","runner",
        "sources","proof_plan","source_reviews","source_bundle","accepted_map","limits"},"Unexpected control fields")
    need(plan["schema"]=="e8-even-charge-local-columns-source-prepare-v1" and plan["binding_status"]=="FROZEN_READY","Unbound controls")
    need(plan["repository"]==REPO and plan["branch"]==BRANCH and plan["workflow_path"]==WORKFLOW,"Control lane mismatch")
    need(plan["source_bundle"]==SOURCE_BUNDLE and plan["accepted_map"]==MAP_BINDING and plan["limits"]==LIMITS,
         "Fixed source or metadata limits differ")
    need(pinned(controls,plan["runner"])==Path(__file__).resolve(),"Runner identity differs")
    for key in ("proof_plan","source_bundle","accepted_map"):
        pinned(controls,plan[key])
    for key in ("sources","source_reviews"):
        need(isinstance(plan[key],dict) and len(plan[key])==2,"Exactly two source/review bindings required")
        for binding in plan[key].values():
            pinned(controls,binding)
    need(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF_NAME")==BRANCH and
         os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_EVENT_NAME")=="push" and
         os.environ.get("GITHUB_JOB")=="source-prepare","Wrong original workflow context")
    run = os.environ.get("GITHUB_RUN_ID","")
    need(re.fullmatch(r"[1-9][0-9]{0,19}",run),"Bad actual run ID")
    context = {"repository":REPO,"branch":BRANCH,"workflow_path":WORKFLOW,
        "workflow_source_commit":digest(os.environ.get("GITHUB_SHA",""),40),"run_id":run,"run_attempt":"1"}
    evidence = root/"evidence"
    need(evidence.is_dir() and evidence==evidence.resolve(),"Evidence root missing")
    preflight = read_json(regular(root,"evidence/JOB_STARTED.json"))
    need(preflight["wrapper_plan_sha256"]==args.plan_sha256 and preflight["context"]==context,"Preflight differs")
    c = {"controls":controls,"source_repo":repo,"root":root,"evidence":evidence,
         "context":{"context":context},"plan":plan,"phase":"freeze"}
    record = {"status":"STARTED_SOURCE_ONLY","context":context,"proof_calls":0,"intake_calls":0,
              "predicate_queries":0,"remote_ref_mutations":0}
    write_json(evidence/"EXECUTION.json",record)
    try:
        new,writes = prepare_source(c)
        changed,validation = maintain(c,writes)
        result = freeze_source(c,new,changed,validation)
        record.update(status="SOURCE_FREEZE_PASS_NOT_COMPILED",result=result)
    except BaseException as error:
        record.update(status="SOURCE_FREEZE_FAILED_PRESERVED",error_type=type(error).__name__,
                      error=str(error)[:1500])
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        write_json(evidence/"EXECUTION.json",record,replace=True)
        rows = inventory(evidence)
        write_json(root/"EVIDENCE_INVENTORY.json",{"files":rows,"source_only":True})
    print(json.dumps(result,sort_keys=True))


if __name__=="__main__":
    main()
