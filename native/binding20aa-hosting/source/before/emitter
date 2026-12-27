import base64, hashlib, json, os, stat, sys
from pathlib import Path

LIMIT = 262144
PREFIX = "P196_CACHE_CENSUS_TAIL_V1 "
NAMES = ("publication.json", "cache-publication-phase.json", "cache-publication-phase.log")
token = os.environ.get("GITHUB_TOKEN", "")
secret = token.encode("utf-8")
root = Path(os.environ["P196_EVIDENCE"])
provider = {name: os.environ.get(name) for name in
            ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
source_manifest = json.loads(os.environ["P196_SOURCE_MANIFEST"])
binding = json.loads(os.environ["P196_BINDING"])
failed = False

def stamp(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_size, value.st_mtime_ns, value.st_ctime_ns)

def rejected(code):
    raise ValueError(code)

for name in NAMES:
    frame = {"schema": "p196.full520628.cache-census.terminal-log-frame.v1",
             "name": name, "status": "REJECTED", "identity": None,
             "encoding": "base64", "complete_body": None, "reason": None,
             "provider": provider, "source_manifest": source_manifest, "binding": binding,
             "native_acceptance": False}
    try:
        if not token or len(token) < 16 or len(token) > 16384 or any(c in token for c in "\r\n\0"):
            rejected("ACTUAL_TOKEN_REQUIRED_FOR_PRIVACY_CHECK")
        if provider["GITHUB_REPOSITORY"] != "taco-jpg/p196-algorithm" or provider["GITHUB_RUN_ATTEMPT"] != "1":
            rejected("ACTUAL_PROVIDER_CONTEXT_REQUIRED")
        if root != Path(os.environ["RUNNER_TEMP"]) / "p196-full520628-cache-census" or not root.is_absolute():
            rejected("FIXED_EXTERNAL_EVIDENCE_ROOT_REQUIRED")
        if any(parent.is_symlink() or not parent.is_dir() for parent in (root, *root.parents)):
            rejected("NONREGULAR_OR_SYMLINK_PARENT")
        path = root / name
        try:
            before = path.lstat()
        except FileNotFoundError:
            frame["status"] = "ABSENT"
            rejected("FILE_ABSENT")
        if not stat.S_ISREG(before.st_mode) or path.is_symlink():
            rejected("NONREGULAR_OR_SYMLINK_FILE")
        if not 0 <= before.st_size <= LIMIT:
            rejected("FILE_EXCEEDS_262144_BYTES")
        descriptor = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
        try:
            if stamp(os.fstat(descriptor)) != stamp(before):
                rejected("FILE_CHANGED_ON_OPEN")
            with os.fdopen(descriptor, "rb", closefd=False) as handle:
                raw = handle.read(LIMIT + 1)
            if len(raw) != before.st_size or len(raw) > LIMIT:
                rejected("INCOMPLETE_OR_OVERSIZE_READ")
            if stamp(os.fstat(descriptor)) != stamp(before) or stamp(path.lstat()) != stamp(before):
                rejected("FILE_CHANGED_DURING_READ")
        finally:
            os.close(descriptor)
        if secret in raw:
            rejected("ACTUAL_TOKEN_IN_BODY_WITHHELD")
        identity = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                    "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}
        encoded = base64.b64encode(raw).decode("ascii")
        frame.update(status="COMPLETE", identity=identity, complete_body=encoded)
    except ValueError as error:
        failed = True
        frame["reason"] = str(error)
    except BaseException as error:
        failed = True
        frame["reason"] = "READ_FAILED_" + type(error).__name__
    output = json.dumps(frame, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    if secret and secret in output.encode("ascii"):
        failed = True
        output = json.dumps({"schema": frame["schema"], "name": name, "status": "REJECTED",
                             "identity": None, "encoding": "base64", "complete_body": None,
                             "reason": "ACTUAL_TOKEN_IN_FRAME_WITHHELD", "native_acceptance": False},
                            sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    sys.stdout.write(PREFIX + output + "\n")
    sys.stdout.flush()
raise SystemExit(1 if failed else 0)
