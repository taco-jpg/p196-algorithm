#!/usr/bin/env python3
"""One explicitly selected carrier acquisition after the retained connector failure.

The original four archives are never requested here. Closed common04/common05
products are decoded from their exact immutable carriers by a separate reader.
"""
from pathlib import Path
import copy
import hashlib
import importlib.util
import mmap
import os
import zipfile

PACKAGE = Path(__file__).resolve().parent
BOOTSTRAP_PIN = {"bytes": 2337, "git_blob": "5118665314bed07464103e1103c5a34a0ea2d4ac", "sha256": "86bb5a0e8e5cb112e68ffcbff6711975b444097e411b449a19ba893becff9e91"}


def bootstrap():
    path = PACKAGE / "resume06_bootstrap.py"
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
    if path.is_symlink() or actual != BOOTSTRAP_PIN:
        raise ValueError("Exact complete continuation bootstrap")
    spec = importlib.util.spec_from_file_location("resume06_transport_bootstrap", path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


B = bootstrap()
C, R, K = B.C, B.R, B.K
T, D = R.T, R.T.D
same = R.same


def profile(selection):
    C.need(selection["original"]["artifact"]["id"] == 18471248930,
           "Only the fixed retained carrier, never the original four or failed partial")
    return {"repository": selection["repository"], "original": copy.deepcopy(selection["original"]),
            "role": "retained-after-connector-failure", "bounds": {
                "metadata_bytes": selection["bounds"]["metadata_bytes"],
                "socket_seconds": selection["bounds"]["socket_seconds"]}}


def failure_record(path, selection):
    C.match(path, selection["previous_connector_failure"], 1048576)
    # This prior Root receipt is an externally pinned whole JSON body. Preserve
    # its original key order and bytes; it is not a new canonical runtime row.
    value = C.strict(Path(path).read_bytes())
    C.need(value["schema"] == "p196.original-artifact-transport-failure.v1"
           and type(value["original_requests"]) is int and value["original_requests"] == 1
           and type(value["original_archive_bytes_received"]) is int and value["original_archive_bytes_received"] == 0
           and value["backing_file"] is None and value["accepted"] is False and value["retry_performed"] is False,
           "Preserve the actual failed connector attempt with no received bytes")
    for key, wanted in (("artifact_id", 18471248930), ("selected_bytes", 1481338167),
                        ("selected_sha256", selection["original"]["artifact"]["sha256"])):
        same(value[key], wanted, "Exact disclosed connector failure " + key)
    return value


def archive_grant(root, selection):
    wanted = {"artifact_id": selection["original"]["artifact"]["id"],
              "bytes": selection["original"]["artifact"]["bytes"],
              "sha256": selection["original"]["artifact"]["sha256"],
              "previous_connector_failure": selection["previous_connector_failure"],
              "prior_connector_requests": 1, "prior_connector_bytes": 0,
              "max_new_Actions_archive_requests": 1, "max_new_signed_requests": 1,
              "max_new_original_four_requests": 0, "max_new_common04_common05_requests": 0,
              "max_original_LOG_requests": 0, "automatic_retries": 0}
    same(root["retained_carrier_grant"], wanted, "Explicit separately selected transport attempt after the failed connector")
    return wanted


def selected_rows(manifest, manifest_pin, kind, bounds):
    C.need(kind in ("bridge", "product"), "Exact selected archive kind")
    rows = {"manifest.json": manifest_pin}
    if kind == "bridge":
        C.need(manifest.get("schema") == "p196.resume7768.same-run-retained-bridge.v1"
               and type(manifest.get("files")) is dict, "Complete original retained bridge manifest")
        additions = manifest["files"]
    else:
        C.need(manifest.get("schema") == "p196.public-full.same-run-shared-products.v1"
               and type(manifest.get("files")) is dict
               and type(manifest.get("resume_proof", {}).get("evidence")) is dict,
               "Complete original current-product manifest")
        additions = {"payload/" + name: row["identity"] for name, row in manifest["files"].items()}
        additions.update({"evidence/" + name: identity for name, identity in manifest["resume_proof"]["evidence"].items()})
    C.need("manifest.json" not in additions, "Unique whole selected manifest")
    for name, identity in additions.items():
        K.safe_relative(name)
        K.pin_shape(identity)
        C.need(type(identity) is dict and set(identity) == {"bytes", "sha256", "git_blob"}
               and type(identity["bytes"]) is int and 0 <= identity["bytes"] <= bounds["max_file_bytes"],
               "Complete bounded selected member identity")
        rows[name] = identity
    C.need(len(rows) <= bounds["max_members"]
           and sum(row["bytes"] for row in rows.values()) <= bounds["max_total_bytes"],
           "Complete selected archive byte and member envelope")
    if kind == "product":
        evidence = [row for name, row in rows.items() if name.startswith("evidence/")]
        C.need(all(row["bytes"] <= bounds["evidence_member_bytes"] for row in evidence)
               and sum(row["bytes"] for row in evidence) <= bounds["evidence_total_bytes"],
               "Separate complete producer evidence envelope")
    for name in rows:
        C.need(not any(parent.as_posix() in rows for parent in Path(name).parents if parent.as_posix() != "."),
               "No selected file is also a parent directory")
    return rows


def preflight(infos, expected, bounds):
    C.need(type(infos) is list and 0 < len(infos) <= bounds["max_members"], "Finite complete original central directory")
    seen, regular = set(), set()
    total = 0
    for info in infos:
        name = D.safe_member(info, bounds["max_file_bytes"])
        logical = name.rstrip("/")
        C.need(logical not in seen, "No duplicate or file/directory collision")
        seen.add(logical)
        if info.is_dir():
            C.need(logical not in expected, "Directory cannot replace a selected file")
            continue
        C.need(name in expected and info.file_size == expected[name]["bytes"], "Every central file has its exact selected size")
        regular.add(name)
        total += info.file_size
        C.need(total <= bounds["max_total_bytes"], "Running complete archive expansion bound")
    same(sorted(regular), sorted(expected), "Every selected archive member and no extra file")
    for name in seen:
        C.need(not any(parent.as_posix() in regular for parent in Path(name).parents if parent.as_posix() != "."),
               "No central file is a directory ancestor")
    return {"members": len(infos), "regular_files": len(regular), "expanded_bytes": total}


def extract_selected(archive_path, destination, archive_identity, manifest_pin, kind, bounds):
    archive_path, destination = Path(archive_path), Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(), "Absent quarantine destination")
    observed_archive = C.file_pin(archive_path, archive_identity["bytes"])
    C.need(observed_archive["bytes"] == archive_identity["bytes"]
           and observed_archive["sha256"] == archive_identity["sha256"], "Whole selected ZIP before opening")
    if "git_blob" in archive_identity:
        same(observed_archive, archive_identity, "Exact already-closed raw ZIP identity")
    files, details = {}, []
    with zipfile.ZipFile(archive_path) as archive, archive_path.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as raw:
        infos = archive.infolist()
        C.need(0 < len(infos) <= bounds["max_members"], "Finite complete central census before member access")
        _, manifest = T.read_manifest(archive, infos, manifest_pin)
        expected = selected_rows(manifest, manifest_pin, kind, bounds)
        totals = preflight(infos, expected, bounds)
        layout = T.zip_layout(raw, archive, infos)
        # No destination exists until the complete central domain and physical ZIP
        # records have passed the unchanged single-archive validator.
        destination.mkdir(mode=0o700, parents=False)
        for info in infos:
            name = info.filename.rstrip("/")
            target = destination / name
            if info.is_dir():
                target.mkdir(mode=0o700, parents=True, exist_ok=True)
                continue
            target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            count = 0
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            with archive.open(info) as source, target.open("xb") as output:
                while True:
                    block = source.read(1048576)
                    if not block:
                        break
                    count += len(block)
                    C.need(count <= info.file_size, "Running exact member bound before writing")
                    output.write(block)
                    sha.update(block)
                    git.update(block)
                output.flush()
                os.fsync(output.fileno())
            C.need(count == info.file_size, "Every member reaches complete CRC-checked EOF")
            identity = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
            same(identity, expected[name], "Whole original member bytes")
            os.chmod(target, 0o644)
            C.match(target, identity, bounds["max_file_bytes"])
            files[name] = identity
            details.append({"path": name, "identity": identity, "crc32": info.CRC,
                "compression_method": info.compress_type, "compressed_bytes": info.compress_size,
                "flags": info.flag_bits, "local_header_offset": info.header_offset})
    same(files, expected, "Complete extracted original member domain")
    same(C.file_pin(archive_path, archive_identity["bytes"]), observed_archive, "Whole original ZIP remains unchanged")
    return {"schema": "p196.resume06.complete-selected-archive.v1", "archive": observed_archive,
        "manifest": manifest_pin, "kind": kind, "files": files, "members": details,
        "totals": totals, "layout": layout, "all_member_CRCs_read": True, "all_members_read_to_EOF": True}


def validate_census(archive_path, destination, census_path, archive_identity, manifest_pin, kind, bounds):
    _, members = K.bounded_json(census_path, 16777216)
    C.need(members["schema"] == "p196.resume06.complete-selected-archive.v1"
           and members["all_member_CRCs_read"] is True and members["all_members_read_to_EOF"] is True,
           "Complete selected extraction witness")
    actual = C.file_pin(archive_path, archive_identity["bytes"])
    C.need(actual["bytes"] == archive_identity["bytes"] and actual["sha256"] == archive_identity["sha256"],
           "Exact complete retained raw carrier bytes")
    if "git_blob" in archive_identity:
        same(actual, archive_identity, "Whole closed ZIP tuple")
    same(members["archive"], actual, "Extraction and raw carrier identity")
    same(members["manifest"], manifest_pin, "Exact original manifest selector")
    C.need(members["kind"] == kind, "No archive-kind substitution")
    C.match(Path(destination) / "manifest.json", manifest_pin, 16777216)
    _, manifest = K.bounded_json(Path(destination) / "manifest.json", 16777216)
    expected = selected_rows(manifest, manifest_pin, kind, bounds)
    same(members["files"], expected, "Original manifest and extracted-member domain")
    C.need(type(members["members"]) is list
           and len({r["path"] for r in members["members"]}) == len(members["members"]), "Unique complete member witness")
    same({r["path"]: r["identity"] for r in members["members"]}, expected, "Complete member/census equality")
    with zipfile.ZipFile(archive_path) as archive, Path(archive_path).open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as raw:
        infos = archive.infolist()
        totals = preflight(infos, expected, bounds)
        same(T.zip_layout(raw, archive, infos), members["layout"], "Complete physical ZIP structure remains exact")
        same(totals, members["totals"], "Complete original ZIP envelope remains exact")
        detail = [{"path": i.filename, "identity": expected[i.filename], "crc32": i.CRC,
                   "compression_method": i.compress_type, "compressed_bytes": i.compress_size,
                   "flags": i.flag_bits, "local_header_offset": i.header_offset} for i in infos if not i.is_dir()]
        same(detail, members["members"], "Every physical central record matches its extraction witness")
    # Every extracted member is independently hashed again. The outer archive is
    # also whole-hashed; no unverified extraction result can replace raw custody.
    observed = R.bridge_census(destination)
    observed["manifest.json"] = C.file_pin(Path(destination) / "manifest.json", 16777216)
    same(observed, expected, "All extracted original bytes and no extra file")
    return C.file_pin(census_path, 16777216)


def validate_closed(directory, products, selection, root):
    directory, products = Path(directory), Path(products)
    archive_grant(root, selection)
    C.need(directory.is_dir() and not directory.is_symlink()
           and {p.name for p in directory.iterdir()} == {"acquisition.json", "artifact.zip", "run-metadata.json",
               "job-metadata.json", "artifact-metadata.json", "MEMBERS.json", "previous-connector-failure.json"},
           "Complete separate carrier acquisition and prior failure records")
    failure_record(directory / "previous-connector-failure.json", selection)
    _, state = K.bounded_json(directory / "acquisition.json", 1048576)
    selected = profile(selection)
    original = selected["original"]
    for key, wanted in (("schema", "p196.common04.acquisition.v1"), ("status", "ORIGINAL_ARCHIVE_CLOSED"),
                        ("original_run", original["run"]), ("original_job", original["job"]),
                        ("artifact", original["artifact"]["id"]), ("original_archive_requests", 1),
                        ("original_log_requests", 0), ("retries", 0)):
        same(state.get(key), wanted, "Closed separate carrier attempt " + key)
    C.need(type(state["signed_requests"]) is int and state["signed_requests"] in (0, 1), "One bounded signed transfer")
    same(sorted(state["metadata"]), ["artifact", "job", "run"], "Exactly three complete prior metadata requests")
    events = []
    routes = {"run": "/repos/" + selection["repository"] + "/actions/runs/" + str(original["run"]),
              "job": "/repos/" + selection["repository"] + "/actions/jobs/" + str(original["job"]),
              "artifact": "/repos/" + selection["repository"] + "/actions/artifacts/" + str(original["artifact"]["id"])}
    for role in ("run", "job", "artifact"):
        entry = state["metadata"][role]
        C.need(entry["status"] == "COMPLETE_VALIDATED", "No unresolved metadata acquisition")
        same(entry["route"], routes[role], "Only the selected prior metadata route")
        C.match(directory / (role + "-metadata.json"), entry["identity"], selection["bounds"]["metadata_bytes"])
        value = C.strict((directory / (role + "-metadata.json")).read_bytes())
        {"run": T.validate_run, "job": T.validate_job, "artifact": D.validate_artifact}[role](value, selected)
        events += [("METADATA_INTENT", {"role": role, "route": routes[role]}),
                   ("METADATA_COMPLETE", {"role": role, "identity": entry["identity"]})]
    artifact = original["artifact"]
    route = "/repos/" + selection["repository"] + "/actions/artifacts/" + str(artifact["id"]) + "/zip"
    events.append(("ORIGINAL_ARCHIVE_INTENT", {"artifact": artifact["id"], "route": route}))
    if state["signed_requests"]:
        C.need(len(state["events"]) > 7, "Complete signed request witness")
        detail = state["events"][7]["detail"]
        C.need(set(detail) == {"artifact", "host"} and detail["artifact"] == artifact["id"]
               and isinstance(detail["host"], str), "No credential or signed URL retained")
        D.signed_destination("https://" + detail["host"] + "/selected")
        events.append(("SIGNED_DOWNLOAD_INTENT", detail))
    identity = C.file_pin(directory / "artifact.zip", artifact["bytes"])
    C.need(identity["bytes"] == artifact["bytes"] and identity["sha256"] == artifact["sha256"], "Whole retained carrier custody")
    same(state["archive"], identity, "Closed current journal binds the exact raw carrier")
    events.append(("ORIGINAL_ARCHIVE_COMPLETE", {"artifact": artifact["id"], "identity": identity}))
    C.need(len(state["events"]) == len(events), "No omitted or repeated carrier event")
    for index, (event, detail) in enumerate(events):
        row = state["events"][index]
        C.need(set(row) == {"index", "event", "detail", "time"} and type(row["index"]) is int
               and row["index"] == index and isinstance(row["time"], str) and row["time"], "Complete ordered current acquisition event")
        same(row["event"], event, "Exact event order")
        same(row["detail"], detail, "Exact event detail")
    census_pin = validate_census(directory / "artifact.zip", products / artifact["name"], directory / "MEMBERS.json",
        artifact, selection["old_retained_manifest"], "bridge", selection["bounds"])
    return {"schema": "p196.resume06.separate-carrier-custody.v1", "status": "COMPLETE_CARRIER_AFTER_DISCLOSED_CONNECTOR_FAILURE",
        "prior_failure": selection["previous_connector_failure"], "prior_connector_requests": 1, "prior_connector_bytes": 0,
        "new_Actions_archive_requests": 1, "new_signed_requests": state["signed_requests"], "metadata_requests": 3,
        "known_carrier_request_attempts": 2, "automatic_retries": 0, "new_original_four_requests": 0,
        "new_common04_common05_requests": 0, "original_LOG_requests": 0,
        "journal": C.file_pin(directory / "acquisition.json", 1048576), "archive": identity, "members": census_pin}


def acquire_one(directory, products, selection, root, token):
    directory, products = Path(directory), Path(products)
    archive_grant(root, selection)
    failure_record(PACKAGE / "previous-connector-failure.json", selection)
    C.need(not directory.exists() and not directory.is_symlink(), "Absent current acquisition directory")
    C.need(products.is_dir() and not products.is_symlink(), "Owned existing quarantine product root")
    C.need(isinstance(token, str) and token, "Explicit selected read token")
    directory.mkdir(mode=0o700)
    with (directory / "previous-connector-failure.json").open("xb") as stream:
        stream.write((PACKAGE / "previous-connector-failure.json").read_bytes())
    acquisition = T.Acquisition(directory, profile(selection), token)
    token = ""
    for role in ("run", "job", "artifact"):
        acquisition.metadata(role)
    archive = acquisition.archive()
    census = extract_selected(archive, products / selection["original"]["artifact"]["name"], selection["original"]["artifact"],
                              selection["old_retained_manifest"], "bridge", selection["bounds"])
    C.atomic(directory / "MEMBERS.json", census, initial=True)
    return validate_closed(directory, products, selection, root)
