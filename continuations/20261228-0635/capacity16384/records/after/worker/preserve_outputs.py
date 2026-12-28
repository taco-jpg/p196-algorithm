#!/usr/bin/env python3
"""Preserve isolated accounting outputs in a new DATA-only Git reference.

This companion leaves the candidate checkout unchanged. Its original route
retains local originals in a verified, chunked ZIP. A separate success-only route
reads exactly the map, checkpoint2 and catalog14 files and verifies their complete
server Git blobs. Both routes use one absent custody reference; native success
and publication acceptance are never inferred.
"""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, json, os, re, stat, sys, time, types
import urllib.error, urllib.request, zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
AUTHOR = "/root/prior_migration_review"
MAX_FILES = 32768
MAX_EXPANDED = 1024 ** 3
MAX_ARCHIVE = 256 * 1024 ** 2
CHUNK = 4 * 1024 ** 2
SUCCESS_EXPORT_SHA256 = "a2bf95508acbd83ea535a9365d0811d0384c872414a5922fb46184727950289f"
START = time.monotonic()
RECORDS = []
DESTINATION = None


def need(value, message):
    if not value:
        raise ValueError(message)


def deadline():
    need(time.monotonic() - START < 1200, "Output transport deadline reached")


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def pin(raw):
    h = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0")
    h.update(raw)
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": h.hexdigest()}


def triple(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def real(path, directory=False):
    path = Path(path).absolute()
    need(path.resolve() == path, "Redirected path")
    for part in (path, *path.parents):
        need(not part.is_symlink(), "Symbolic path component")
    if directory:
        value = path.lstat()
        need(stat.S_ISDIR(value.st_mode) and value.st_uid == os.getuid(),
             "Directory is not real and owned")
    return path


def stamp(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_nlink, value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def read(path, limit=32 * 1024 ** 2):
    path = real(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
         and before.st_size <= limit, "Unowned or oversized regular input")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        need(stamp(os.fstat(stream.fileno())) == stamp(before), "Input opened changed")
        raw = stream.read(limit + 1)
        need(len(raw) <= limit and stamp(os.fstat(stream.fileno())) == stamp(before),
             "Input changed during read")
    need(stamp(path.lstat()) == stamp(before), "Input changed after read")
    return raw


def bound(descriptor):
    raw = read(descriptor["path"])
    need(pin(raw) == triple(descriptor), "Bound input identity differs")
    return raw


def write(name, value):
    path = DESTINATION / name
    raw = encoded(value)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    need(read(path) == raw, "Transport receipt readback differs")
    return {"path": str(path), **pin(raw)}


def review(descriptor, purpose, binding):
    value = parse(bound(descriptor))
    need(value.get("status") == "PASS" and value.get("purpose") == purpose,
         "Wrong genuine independent review")
    need(value.get("reviewer_task") in
         ("/root", "/root/prior_migration_review", "/root/union_lean_inputs")
         and value["reviewer_task"] != AUTHOR, "Independent reviewer required")
    need(value.get("binding") == binding, "Review subject differs")


def relative(name):
    path = PurePosixPath(name)
    need(name and str(path) == name and not path.is_absolute()
         and ".." not in path.parts and "." not in path.parts and "\0" not in name,
         "Unsafe archive member")
    return name


def inventory(root, prefix):
    root = real(root, directory=True)
    queue, result, count, total = [root], [], 0, 0
    while queue:
        deadline()
        directory = queue.pop()
        before = directory.lstat()
        with os.scandir(directory) as entries:
            for item in entries:
                deadline()
                count += 1
                need(count <= MAX_FILES, "Finite filesystem entry bound")
                path = directory / item.name
                value = path.lstat()
                need(value.st_uid == os.getuid() and not stat.S_ISLNK(value.st_mode),
                     "Unowned or redirected output")
                if stat.S_ISDIR(value.st_mode):
                    queue.append(path)
                else:
                    need(stat.S_ISREG(value.st_mode) and value.st_nlink == 1,
                         "Output is not an independent regular file")
                    total += value.st_size
                    need(total <= MAX_EXPANDED, "Expanded output bound")
                    result.append((prefix + "/" + relative(path.relative_to(root).as_posix()),
                                   path, stamp(value)))
        need(stamp(directory.lstat()) == stamp(before), "Output directory changed")
    return sorted(result), count, total


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        raise RuntimeError("Provider redirects are outside the fixed transport host")


def api(method, suffix, token, payload=None, absent=False):
    deadline()
    body = None if payload is None else encoded(payload)
    request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + suffix,
        data=body, method=method,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            raw = response.read(8 * 1024 ** 2 + 1)
            need(len(raw) <= 8 * 1024 ** 2, "Provider response bound")
            return parse(raw)
    except urllib.error.HTTPError as error:
        if absent and error.code == 404:
            return None
        raise RuntimeError("Git DATA transport HTTP status " + str(error.code)) from None


def upload_blob(raw, token, label):
    expected = pin(raw)
    created = api("POST", "/git/blobs", token,
                  {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")})
    need(created.get("sha") == expected["git_blob"], "Created immutable blob differs")
    actual = api("GET", "/git/blobs/" + expected["git_blob"], token)
    need(actual.get("encoding") == "base64", "Full blob response is not base64")
    decoded = base64.b64decode(actual["content"].replace("\n", ""), validate=True)
    need(decoded == raw and pin(decoded) == expected, "Full remote blob readback differs")
    result = {"label": label, **expected, "full_remote_byte_readback": True}
    RECORDS.append(result)
    write("upload-" + str(len(RECORDS)).zfill(3) + ".json", result)
    return expected


def validate_sources(request, source_root, runtime_name):
    manifest = parse(bound(request["source_manifest"]))
    need(manifest.get("schema") == "p196.complete-union-accounting.source-manifest.v1",
         "Wrong source manifest")
    for name, expected in manifest["files"].items():
        body = read(source_root / relative(name))
        need(pin(body) == triple(expected)
             and stat.S_IMODE((source_root / name).lstat().st_mode) == expected["filesystem_mode"],
             "Transport source member differs")
    need(runtime_name in manifest["files"], "Runtime source is unbound")
    review(request["source_review"], "UNION_ACCOUNTING_SOURCE",
           {"source_manifest": triple(request["source_manifest"])})
    binding = {
        "source_manifest": triple(request["source_manifest"]),
        "plan": triple(request["plan"]), "candidate": request["candidate"],
        "action": request["action"], "owner": request["owner"],
        "execution_authority": triple(request["execution_authority"]),
        "repository": str(Path(request["repository"]).absolute()),
        "output": str(Path(request["output"]).absolute()),
        "input_root": str(Path(request["input_root"]).absolute()),
        "runtime_binding_mode": "OBSERVE_AND_RECHECK_IN_THIS_REVIEWED_PROCESS",
        "required_free_bytes": request["required_free_bytes"],
        "output_transport": request["output_transport"],
    }
    review(request["input_review"], "UNION_ACCOUNTING_INPUTS", binding)
    bound(request["execution_authority"])
    return manifest


def export_successful_outputs(request, request_raw, outcome, source_root, token):
    """Attempt exact reusable server objects after the ordinary capsule is durable."""
    result = {"schema": "p196.union-accounting.successful-output-export.v1",
              "status": "FAILED_BEFORE_OPTIONAL_EXPORT", "files": [], "attempts": [],
              "candidate_adoption_allowed": False, "failure": None}
    try:
        helper_path = source_root / "export_successful_outputs.py"
        raw = read(helper_path, 1024 * 1024)
        need(hashlib.sha256(raw).hexdigest() == SUCCESS_EXPORT_SHA256,
             "Exact successful-output helper differs")
        module = types.ModuleType("p196_exact_successful_output_export")
        module.__file__ = str(helper_path)
        exec(compile(raw, str(helper_path), "exec"), module.__dict__)
        result = module.run(sys.modules[__name__], request, request_raw, outcome, token)
        need(read(helper_path, 1024 * 1024) == raw, "Successful-output helper changed")
    except BaseException as error:
        result["status"] = "FAILED_OPTIONAL_EXPORT_EXISTING_CUSTODY_RETAINED"
        result["candidate_adoption_allowed"] = False
        result["failure"] = {"type": type(error).__name__, "message": str(error)}
    saved = write("successful-output-export.json", result)
    return result, saved


def main():
    global DESTINATION
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    raw = read(args.request)
    need(hashlib.sha256(raw).hexdigest() == args.request_sha256, "Actual request differs")
    request = parse(raw)
    source_root = real(Path(__file__).absolute().parent, directory=True)
    need(real(__file__) == source_root / "preserve_outputs.py", "Unexpected transport path")
    validate_sources(request, source_root, "preserve_outputs.py")
    transport = request["output_transport"]
    need(transport["repository_full_name"] == REPOSITORY
         and re.fullmatch(r"refs/heads/p196-custody/union-accounting-[0-9a-f]{32}",
                          transport["new_ref"]), "Only a new bounded DATA custody ref is allowed")
    output = Path(request["output"]).absolute()
    real(output.parent, directory=True)
    output_present = output.exists()
    need(not output.is_symlink(), "Redirected output root")
    if output_present:
        output = real(output, directory=True)
    outer = real(transport["outer_observation_directory"], directory=True)
    destination = Path(transport["transport_output"]).absolute()
    real(destination.parent, directory=True)
    need(not destination.exists() and not destination.is_symlink()
         and not destination.is_relative_to(output) and not output.is_relative_to(destination)
         and not destination.is_relative_to(outer) and not outer.is_relative_to(destination),
         "Fresh disjoint transport output required")
    candidate = real(request["repository"], directory=True)
    need(all(not path.is_relative_to(candidate) and not candidate.is_relative_to(path)
             for path in (output, outer, destination)), "Transport scope overlaps checkout")
    token = os.environ.get("GH_TOKEN")
    need(isinstance(token, str) and token and "\n" not in token and "\r" not in token,
         "Explicit runtime transport credential is unavailable")
    destination.mkdir(mode=0o700)
    DESTINATION = real(destination, directory=True)
    try:
        outcome_raw = read(outer / "outcome.json")
        outcome = parse(outcome_raw)
        need(outcome.get("schema") == "p196.union-accounting.actual-outer-outcome.v1"
             and type(outcome.get("returncode")) is int
             and (outcome.get("actual_child_returncode") is None
                  or type(outcome["actual_child_returncode"]) is int)
             and outcome.get("request_sha256") == args.request_sha256,
             "Genuine outer outcome must bind actual request and child status")
        rows1, count1, total1 = inventory(output, "worker") if output_present else ([], 0, 0)
        rows2, count2, total2 = inventory(outer, "outer")
        need(count1 + count2 <= MAX_FILES and total1 + total2 <= MAX_EXPANDED,
             "Combined output inventory bound")
        rows = sorted(rows1 + rows2)
        need(len({r[0] for r in rows}) == len(rows), "Archive member collision")
        entries = []
        archive = DESTINATION / "P196_Union_Accounting_Original_Outputs.zip"
        with zipfile.ZipFile(archive, "x", compression=zipfile.ZIP_DEFLATED,
                             compresslevel=6, allowZip64=True) as z:
            for name, path, original_stamp in rows:
                deadline()
                before = path.lstat()
                need(stamp(before) == original_stamp, "Output changed before ZIP")
                sha, gh, size = hashlib.sha256(), hashlib.sha1(), 0
                gh.update(b"blob " + str(before.st_size).encode() + b"\0")
                info = zipfile.ZipInfo(name, time.gmtime(before.st_mtime)[:6])
                info.create_system = 3
                info.external_attr = (before.st_mode & 0xffff) << 16
                info.compress_type = zipfile.ZIP_DEFLATED
                with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as source:
                    need(stamp(os.fstat(source.fileno())) == original_stamp, "ZIP opened changed")
                    with z.open(info, "w", force_zip64=True) as target:
                        while True:
                            deadline()
                            block = source.read(1024 * 1024)
                            if not block:
                                break
                            sha.update(block); gh.update(block); size += len(block); target.write(block)
                    need(stamp(os.fstat(source.fileno())) == original_stamp, "ZIP source changed")
                need(stamp(path.lstat()) == original_stamp and size == before.st_size,
                     "ZIP source changed after read")
                entries.append({"member": name, "source_path": str(path), "bytes": size,
                    "sha256": sha.hexdigest(), "git_blob": gh.hexdigest(),
                    "mode": stat.S_IMODE(before.st_mode), "uid": before.st_uid, "gid": before.st_gid,
                    "mtime_ns": before.st_mtime_ns, "atime_ns": before.st_atime_ns,
                    "source_device": before.st_dev, "source_inode": before.st_ino})
            z.writestr("RESTORE_MANIFEST.json", encoded({
                "schema": "p196.union-accounting.output-restore-manifest.v1",
                "original_request": pin(raw), "candidate": request["candidate"],
                "outer_returncode": outcome["returncode"],
                   "actual_child_returncode": outcome.get("actual_child_returncode"), "entries": entries,
                "missing_output_roots": [] if output_present else ["worker"],
                "old_R_or_native_acceptance_inferred": False}))
        need(archive.stat().st_size <= MAX_ARCHIVE, "ZIP exceeds immutable transport bound")
        with zipfile.ZipFile(archive) as z:
            need(len(z.infolist()) == len(entries) + 1, "ZIP member count differs")
            for entry in entries:
                sha, size = hashlib.sha256(), 0
                with z.open(entry["member"]) as stream:
                    while True:
                        deadline()
                        block = stream.read(1024 * 1024)
                        if not block:
                            break
                        sha.update(block); size += len(block)
                need(size == entry["bytes"] and sha.hexdigest() == entry["sha256"],
                     "ZIP expanded readback or CRC differs")
            parse(z.read("RESTORE_MANIFEST.json"))
        need((inventory(output, "worker")[0] if output_present else []) == rows1
             and output.exists() == output_present
             and inventory(outer, "outer")[0] == rows2, "Output inventory changed after ZIP")
        branch = transport["new_ref"][5:]
        need(api("GET", "/git/ref/" + branch, token, absent=True) is None,
             "Custody reference already exists; never overwrite")
        chunks, sha, total = [], hashlib.sha256(), 0
        with archive.open("rb") as stream:
            while True:
                deadline()
                data = stream.read(CHUNK)
                if not data:
                    break
                sha.update(data); total += len(data)
                chunks.append(upload_blob(data, token, "capsule/part-" +
                                          str(len(chunks)).zfill(3) + ".bin"))
        capsule = {"schema": "p196.union-accounting.chunked-output.v1",
                   "zip_bytes": total, "zip_sha256": sha.hexdigest(),
                   "parts": chunks, "outer_returncode": outcome["returncode"],
                   "actual_child_returncode": outcome.get("actual_child_returncode"),
                   "candidate": request["candidate"], "original_request": pin(raw),
                   "full_expanded_crc_readback": True,
                   "full_remote_chunk_readback": True,
                   "source_or_native_acceptance_inferred": False}
        capsule_pin = upload_blob(encoded(capsule), token, "CAPSULE.json")
        success_export, success_export_local = export_successful_outputs(
            request, raw, outcome, source_root, token)
        success_export_pin = upload_blob(encoded(success_export), token, "SUCCESS_EXPORT.json")
        tree_rows = [{"path": "capsule/part-" + str(i).zfill(3) + ".bin",
                      "mode": "100644", "type": "blob", "sha": item["git_blob"]}
                     for i, item in enumerate(chunks)]
        tree_rows.append({"path": "CAPSULE.json", "mode": "100644", "type": "blob",
                          "sha": capsule_pin["git_blob"]})
        tree_rows.append({"path": "SUCCESS_EXPORT.json", "mode": "100644", "type": "blob",
                          "sha": success_export_pin["git_blob"]})
        if success_export.get("candidate_adoption_allowed") is True:
            need(success_export["status"] == "COMPLETE_SEVENTEEN_SERVER_OBJECTS_NOT_ADOPTED"
                 and len(success_export["files"]) == 17,
                 "Complete successful-output export is required for reusable tree tuples")
            tree_rows.extend({"path": "candidate-outputs/" + relative(item["path"]),
                              "mode": item["mode"], "type": "blob", "sha": item["sha"]}
                             for item in success_export["files"])
        tree = api("POST", "/git/trees", token, {"tree": tree_rows})
        need(re.fullmatch("[0-9a-f]{40}", tree.get("sha", "")), "Missing DATA tree identity")
        observed = api("GET", "/git/trees/" + tree["sha"] + "?recursive=1", token)
        observed_rows = [{key: row[key] for key in ("path", "mode", "type", "sha")}
                         for row in observed["tree"] if row["type"] == "blob"]
        need(not observed.get("truncated") and sorted(observed_rows, key=lambda x:x["path"])
             == sorted(tree_rows, key=lambda x:x["path"]), "Remote DATA tree differs")
        commit = api("POST", "/git/commits", token, {
            "message": "Preserve exact isolated accounting outputs; no migration acceptance implied",
            "tree": tree["sha"], "parents": []})
        need(re.fullmatch("[0-9a-f]{40}", commit.get("sha", "")), "Missing DATA commit identity")
        checked = api("GET", "/git/commits/" + commit["sha"], token)
        need(checked["tree"]["sha"] == tree["sha"] and checked["parents"] == [],
             "DATA commit structure differs")
        api("POST", "/git/refs", token, {"ref": transport["new_ref"], "sha": commit["sha"]})
        ref = api("GET", "/git/ref/" + branch, token)
        need(ref["ref"] == transport["new_ref"] and ref["object"]["sha"] == commit["sha"],
             "New DATA custody reference readback differs")
        write("terminal-receipt.json", {"status": "EXACT_OUTPUT_CUSTODY_PRESERVED",
            "archive": str(archive), "capsule": capsule, "tree": tree["sha"],
            "data_commit": commit["sha"], "reference": ref["ref"],
            "original_files_deleted": 0, "candidate_mutations": 0,
            "successful_output_export": success_export_pin,
            "successful_output_export_status": success_export["status"],
            "successful_output_server_objects_complete": success_export.get("candidate_adoption_allowed") is True,
            "independent_root_candidate_adoption_still_required": True,
            "mathematical_or_native_acceptance_inferred": False})
        return 1 if success_export["status"].startswith("FAILED") else 0
    except BaseException as error:
        write("failure-receipt.json", {"status": "OUTPUT_TRANSPORT_FAILED_RETAIN_ALL_ORIGINALS",
            "error_type": type(error).__name__, "error": str(error),
            "completed_immutable_uploads": RECORDS, "no_automatic_cleanup": True,
            "mathematical_or_native_acceptance_inferred": False})
        raise


if __name__ == "__main__":
    raise SystemExit(main())
