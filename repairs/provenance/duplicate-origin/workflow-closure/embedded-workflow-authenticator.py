import ast, hashlib, json, os, re, stat
from pathlib import Path

def need(ok, message):
    if not ok:
        raise ValueError(message)

def stamp(s):
    return (s.st_dev,s.st_ino,s.st_mode,s.st_uid,s.st_gid,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)


def regular(path, limit):
    path = Path(path).absolute()
    for parent in (path, *path.parents):
        need(not stat.S_ISLNK(parent.lstat().st_mode), "Redirected control ancestry")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
         and before.st_size <= limit and not (before.st_mode & 0o111),
         "Bounded non-executable owned regular control required")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        raw = stream.read(limit + 1)
        need(len(raw) <= limit and stamp(os.fstat(stream.fileno())) == stamp(before),
             "Control changed during read")
    need(stamp(path.lstat()) == stamp(before), "Control changed after read")
    return raw

def unique(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "Duplicate JSON key")
        value[key] = item
    return value

def parse(raw):
    def nonfinite(value):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw, object_pairs_hook=unique, parse_constant=nonfinite)

def descriptor(value):
    return (isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 16 * 1024**2
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None
            and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None)

need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
     and os.environ.get("GITHUB_EVENT_NAME") == "push"
     and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Wrong repository or event")
branch = os.environ["P196_CONTROL_BRANCH"]
need(re.fullmatch(r"maintenance/subject-migration-union-accounting-[0-9a-f]{32}", branch),
     "Exact Root-selected branch remains unbound")
need(os.environ.get("GITHUB_REF") == "refs/heads/" + branch, "Control branch differs")
event_path = Path(os.environ["GITHUB_EVENT_PATH"])
need(event_path.stat().st_size <= 8 * 1024**2, "Event metadata size bound")
event = parse(event_path.read_bytes())
need(event.get("created") is True and event.get("deleted") is False
     and event.get("forced") is False and event.get("before") == "0" * 40
     and event.get("after") == os.environ.get("GITHUB_SHA")
     and event.get("ref") == "refs/heads/" + branch, "Only the original new-branch push is admitted")
need(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")), "Control commit missing")
control = Path(os.environ["GITHUB_WORKSPACE"]) / "control"
expected = {".github/workflows/union-accounting.yml",
            "controls/account-and-render.bootstrap.py", "controls/activation.json"}
observed = set()
count = 0
pending = [control]
need(control.is_dir() and not control.is_symlink(), "Real control root required")
while pending:
    directory = pending.pop()
    with os.scandir(directory) as entries:
        for entry in entries:
            path = directory / entry.name
            mode = entry.stat(follow_symlinks=False).st_mode
            if directory == control and entry.name == ".git":
                need(stat.S_ISDIR(mode) and not entry.is_symlink(), "Real checkout Git directory required")
                continue
            count += 1
            need(count <= 16 and not entry.is_symlink(), "Unexpected or redirected control tree")
            need(stat.S_ISDIR(mode) or stat.S_ISREG(mode), "Unexpected control file type")
            if stat.S_ISDIR(mode):
                pending.append(path)
            else:
                observed.add(path.relative_to(control).as_posix())
need(observed == expected, "Isolated control tree contains unexpected files")
bootstrap = regular(control / "controls/account-and-render.bootstrap.py", 128 * 1024)
activation_raw = regular(control / "controls/activation.json", 64 * 1024)
hashes = {"bootstrap": hashlib.sha256(bootstrap).hexdigest(),
          "activation": hashlib.sha256(activation_raw).hexdigest()}
need(re.fullmatch(r"[0-9a-f]{64}", os.environ["P196_BOOTSTRAP_SHA256"])
     and hashes["bootstrap"] == os.environ["P196_BOOTSTRAP_SHA256"],
     "Actual bootstrap identity remains unbound or differs")
need(re.fullmatch(r"[0-9a-f]{64}", os.environ["P196_ACTIVATION_SHA256"])
     and hashes["activation"] == os.environ["P196_ACTIVATION_SHA256"],
     "Actual activation identity remains unbound or differs")
names = {"CANDIDATE", "DATA_PIN", "WORKER_REVIEW", "WORKER_MANIFEST",
         "ASSEMBLY_FENCE", "TRANSPORT_FENCE"}
literals = {}
for node in ast.parse(bootstrap, filename="account-and-render.bootstrap.py").body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        name = node.targets[0].id
        if name in names:
            need(name not in literals, "Duplicate reviewed binding literal")
            literals[name] = ast.literal_eval(node.value)
need(set(literals) == names, "Reviewed bootstrap literals missing")
activation = parse(activation_raw)
need(activation.get("schema") == "p196.union-accounting.hosted-activation.v1"
     and activation.get("enabled") is True and activation.get("control_branch") == branch,
     "Explicit Root activation remains disabled")
candidate = activation.get("candidate")
need(isinstance(candidate, dict) and set(candidate) == {"commit", "tree"}
     and all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value)
             for value in candidate.values())
     and literals["CANDIDATE"] == candidate, "Candidate remains unbound")
need(descriptor(activation.get("data_manifest"))
     and activation["data_manifest"] == literals["DATA_PIN"], "Final DATA remains unbound")
need(descriptor(literals["WORKER_REVIEW"])
     and re.fullmatch(r"[0-9a-f]{40}", os.environ.get("P196_WORKER_REVIEW_GIT_BLOB", ""))
     and literals["WORKER_REVIEW"]["git_blob"] == os.environ["P196_WORKER_REVIEW_GIT_BLOB"]
     and descriptor(literals["WORKER_MANIFEST"])
     and literals["WORKER_MANIFEST"]["git_blob"] == "4e203ba9c199a9556e58b555a7932ab155cfc985",
     "Exact current worker source review or manifest differs")
slot = activation.get("slot", "")
need(isinstance(slot, str) and re.fullmatch(r"[0-9a-f]{32}", slot)
     and branch.endswith(slot)
     and activation.get("custody_ref") == "refs/heads/p196-custody/union-accounting-" + slot
     and activation.get("action") == "prepare-unapplied-map", "Runtime and custody routes differ")
owner = activation.get("owner")
need(isinstance(owner, dict) and owner.get("executor") == "301"
     and type(owner.get("fence")) is int and owner["fence"] > 0
     and type(owner.get("transport_fence")) is int and owner["transport_fence"] > 0
     and owner["fence"] == literals["ASSEMBLY_FENCE"]
     and owner["transport_fence"] == literals["TRANSPORT_FENCE"]
     and isinstance(owner.get("publication_owner"), str) and owner["publication_owner"],
     "Genuine Root authority literals remain unbound")
for name in ("execution_authority", "input_review", "bootstrap_source_review"):
    need(descriptor(activation.get(name)), "Genuine independent approval or authority is unbound")
forbidden = {"session", "session_token", "access_token", "refresh_token", "authorization",
             "password", "private_key", "credentials", "signed_url"}
def public(value):
    if isinstance(value, dict):
        need(not any(str(key).lower() in forbidden for key in value), "Private field in public activation")
        for item in value.values():
            public(item)
    elif isinstance(value, list):
        for item in value:
            public(item)
public(activation)
output = Path(os.environ["P196_PHASE_STREAMS"])
record = {"schema": "p196.union-accounting.hosted-control-observation.v1",
          "status": "CONTROL_BYTES_AUTHENTICATED_NOT_APPROVAL_OR_WORKER_RESULT",
          "control_commit": os.environ["GITHUB_SHA"], "control_branch": branch,
          "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": 1,
          "candidate": candidate, "data_manifest": activation["data_manifest"],
          "sha256": hashes, "observed_control_files": sorted(expected),
          "worker_invoked": False, "native_invoked": False,
          "future_phase_results": None}
(output / "control-observation.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
(output / "activation.original.json").write_bytes(activation_raw)
(output / "bootstrap.original.py").write_bytes(bootstrap)
print("Exact control bytes authenticated; genuine reviews are checked by the unchanged bootstrap.")
