#!/usr/bin/env python3
"""Preserve one fixed actual622 PhaseEleven/Carry/Sixth Native01 original failed native-result artifact pair as immutable Git objects only."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-phase-eleven-carry-sixth01-first-result-collector"
WORKFLOW = ".github/workflows/research-e8-phase-eleven-carry-sixth01-first-result-collector.yml"
# Actual terminal observations are required before deployment. None is intentional.
ORIGINAL_RUN = 51960023635
ORIGINAL_JOB = 160650937527
ORIGINAL_HEAD = "72ba4f5d3cf53ce206da831010dced530a63239a"
ORIGINAL_CONCLUSION = "failure"
ORIGINAL_BRANCH = "research/e8-hosted-phase-eleven-carry-sixth01"
ORIGINAL_WORKFLOW = ".github/workflows/research-e8-hosted-phase-eleven-carry-sixth01.yml"
EXPECTED = {
    17918246216: (108366651, "03c576f28e53899d351086f9e16cad57ddd33c2f37a2e8158bbcba2fda1157b5", "original_output"),
    17917793728: (379, "2e8a599c6aa434b435e368ada78a1c7ab67e2d3388b279f9fdcad61de6506062", "original_upload_receipt"),
}
EXPECTED_NAMES = {
    17918246216: "e8-hosted-phase-eleven-carry-sixth01-51960023635-1",
    17917793728: "e8-hosted-phase-eleven-carry-sixth01-receipt-51960023635-1",
}
PREFIX = "reports/research/EightPrefixCertificateNative/e8-native-scalar-moving622-phaseelevencarrysixth01-51960023635"
PART = 4 * 1024**2
DIRECT_MEMBER_MAX = PART
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 17918246216
PACKED_MEMBER = "result_packet/native_result.zip"
PACK_RECEIPT_MEMBER = "result_packet/PACKER_RECEIPT.json"
TRANSPORT_MEMBER = "result_packet/transport_artifact.json"
PACKER_SHA = "778bf67fe564d41a429ccee4cf74b4094f70cae48f3a7b240d7eb57636f333e9"
RESULT_INTAKE_SHA = "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2"
SOURCE_PLAN_SHA = "b1efeb919978a27a3b40d5e771b4f4783886584077639a8bf430017adfa67e15"
SOURCE_COMMIT = "c996074ccf67e49bc94aeadaafa324753ded329f"
SOURCE_TREE = "0597ddbe4b26386c8f627dd314b337ab11d094fc"
ACCEPTED_PARENT = {
    "pairs": 622,
    "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
    "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
    "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
}
TOKEN = None
RECEIPT = None
STATE = {"status": "STARTED", "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
         "original_head": ORIGINAL_HEAD, "original_attempt": 1,
         "proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,
         "commit_writes": 0, "ref_writes": 0, "uploads": [], "trees": [], "files": [],
         "artifacts": [], "metadata_only": True}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, hdrs, newurl):
        return None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def save():
    if RECEIPT is not None:
        temp = RECEIPT.with_suffix(".tmp")
        temp.write_text(json.dumps(STATE, indent=2, sort_keys=True) + "\n")
        temp.replace(RECEIPT)

def stop(signum, frame):
    signal.setitimer(signal.ITIMER_REAL, 0)
    raise TimeoutError("bounded immutable artifact publication")

def request(path, method="GET", body=None, redirect=False):
    assert path.startswith("/") and not path.startswith("//")
    if method == "POST":
        assert path in ("/git/blobs", "/git/trees")
    else:
        assert method == "GET" and body is None
        assert path.startswith(("/actions/", "/git/commits/"))
    raw = None if body is None else json.dumps(body, separators=(",", ":")).encode()
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        data=raw, method=method, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "User-Agent": "e8-exact-foundation-artifact-publication",
        "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(req, timeout=45) as r:
            assert r.status in (200, 201)
            data = r.read(8 * 1024**2 + 1)
            assert len(data) <= 8 * 1024**2
            return json.loads(data)
    except urllib.error.HTTPError as err:
        if redirect and err.code == 302:
            url = err.headers["Location"]
            p = urllib.parse.urlsplit(url)
            assert p.scheme == "https" and p.hostname and not p.username and not p.password
            return url
        raise RuntimeError("GitHub API returned status " + str(err.code)) from None

def upload_blob(data, label):
    expected = git_blob(data)
    record = {"label": label, "bytes": len(data), "sha256": sha(data),
              "expected_git_blob": expected, "status": "STARTED"}
    STATE["uploads"].append(record); save()
    response = request("/git/blobs", "POST",
        {"encoding": "base64", "content": base64.b64encode(data).decode("ascii")})
    assert response["sha"] == expected
    record.update(status="UPLOADED_EXACT", git_blob_sha=response["sha"]); save()
    return expected

def download(aid):
    size, digest, label = EXPECTED[aid]
    a = request("/actions/artifacts/" + str(aid))
    assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]
    assert a["name"] == EXPECTED_NAMES[aid]
    assert a["digest"] == "sha256:" + digest
    assert a["workflow_run"]["id"] == ORIGINAL_RUN
    assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD
    record = {"artifact_id": aid, "bytes": size, "sha256": digest,
              "label": label, "status": "DOWNLOAD_STARTED"}
    STATE["artifacts"].append(record); save()
    url = request("/actions/artifacts/" + str(aid) + "/zip", redirect=True)
    data = bytearray()
    with urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(url, headers={"User-Agent": "e8-exact-artifact-reader"}), timeout=45) as r:
        assert r.status == 200
        while True:
            b = r.read(1024**2)
            if not b: break
            data.extend(b)
            assert len(data) <= size
    assert len(data) == size and sha(data) == digest
    record["status"] = "DOWNLOADED_ORIGINAL_BYTES"; save()
    return bytes(data)

def inspect_packed_member(z, aid, infos):
    if aid != PACKED_ARTIFACT:
        return None
    by_name = {info.filename: info for info in infos}
    assert len(by_name) == len(infos)
    if PACKED_MEMBER not in by_name:
        return None  # Raw archive and available original failure members remain preservable.
    receipt_info = by_name[PACK_RECEIPT_MEMBER]
    transport_info = by_name[TRANSPORT_MEMBER]
    member = by_name[PACKED_MEMBER]
    for info in (receipt_info, transport_info, member):
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
    assert 0 < receipt_info.file_size <= MAX_MEMBER
    assert 0 < transport_info.file_size <= MAX_MEMBER
    raw = z.read(receipt_info)
    transport_raw = z.read(transport_info)
    assert len(raw) == receipt_info.file_size and len(transport_raw) == transport_info.file_size
    receipt, transport = json.loads(raw), json.loads(transport_raw)
    assert receipt["schema"] == "e8-native-result-packer-v1"
    assert receipt["status"] == "TRANSPORT_PREPARED_PENDING_INTAKE"
    assert receipt["packer_sha256"] == PACKER_SHA
    assert receipt["required_result_intake_sha256"] == RESULT_INTAKE_SHA
    for key in ("proofs_executed", "compilers_executed", "checkers_executed",
                "queries_executed", "intakes_executed", "new_mathematical_credit"):
        assert receipt[key] == 0
    assert receipt["original_gate_manifest_unchanged"] is True
    assert receipt["source_checkout_written"] is False
    assert receipt["source_checkout_refs_written"] is False
    assert receipt["all_current_target_and_failure_evidence_retained"] is True
    assert receipt["transport_artifact"] == {"bytes": len(transport_raw), "sha256": sha(transport_raw)}
    run = "e8-native-scalar-moving622-phaseelevencarrysixth01-" + str(ORIGINAL_RUN)
    assert receipt["native_run_id"] == transport["native_run_id"] == run
    assert receipt["source_commit"] == transport["source_commit"] == SOURCE_COMMIT
    assert receipt["source_tree"] == transport["source_tree"] == SOURCE_TREE
    assert transport["source_plan_sha256"] == SOURCE_PLAN_SHA
    assert receipt["original_master_status"] == transport["master_status"]
    assert receipt["reported_passed_target_order"] == transport["accepted_target_order"]
    assert transport["baseline_pair_count"] == ACCEPTED_PARENT["pairs"]
    assert transport["baseline_source_plan_sha256"] == ACCEPTED_PARENT["source_plan_sha256"]
    assert transport["baseline_intake_receipt_sha256"] == ACCEPTED_PARENT["intake_receipt_sha256"]
    assert transport["baseline_modules_sha256"] == ACCEPTED_PARENT["modules_sha256"]
    size, digest = transport["bytes"], transport["sha256"]
    assert receipt["outer_zip"] == {"bytes": size, "sha256": digest}
    assert type(size) is int and 0 < size == member.file_size <= MAX_EXPANDED
    assert isinstance(digest, str) and len(digest) == 64
    assert all(char in "0123456789abcdef" for char in digest)
    return {"artifact_id": aid, "member": PACKED_MEMBER, "bytes": size,
        "sha256": digest, "compressed_bytes": member.compress_size,
        "original_zip_mode": oct(member.external_attr >> 16),
        "original_crc32": member.CRC,
        "pack_receipt": {"member": PACK_RECEIPT_MEMBER, "bytes": len(raw), "sha256": sha(raw)},
        "original_transport": {"member": TRANSPORT_MEMBER, "bytes": len(transport_raw), "sha256": sha(transport_raw)},
        "original_accepted_input_observed": ACCEPTED_PARENT,
        "original_reported_passed_order": transport["accepted_target_order"],
        "original_master_status": transport["master_status"],
        "representation": "opaque_member_parts" if size > DIRECT_MEMBER_MAX else "original_member_file",
        "direct_publication_threshold": DIRECT_MEMBER_MAX,
        "ordinary_member_cap": MAX_MEMBER, "unchanged_total_expanded_cap": MAX_EXPANDED,
        "inner_archive_expanded": False, "recompression": False,
        "acceptance_revalidation_performed": False}

def main():
    global TOKEN, RECEIPT
    if not __debug__: raise RuntimeError("Python optimization is forbidden")
    assert type(ORIGINAL_RUN) is int and ORIGINAL_RUN > 0
    assert type(ORIGINAL_JOB) is int and ORIGINAL_JOB > 0
    assert isinstance(ORIGINAL_HEAD, str) and len(ORIGINAL_HEAD) == 40
    assert all(c in "0123456789abcdef" for c in ORIGINAL_HEAD)
    assert ORIGINAL_CONCLUSION in ("success", "failure")
    assert PREFIX == "reports/research/EightPrefixCertificateNative/e8-native-scalar-moving622-phaseelevencarrysixth01-" + str(ORIGINAL_RUN)
    assert len(EXPECTED) == 2 and set(EXPECTED_NAMES) == set(EXPECTED)
    assert PACKED_ARTIFACT in EXPECTED and EXPECTED[PACKED_ARTIFACT][2] == "original_output"
    assert sorted(value[2] for value in EXPECTED.values()) == ["original_output", "original_upload_receipt"]
    for aid, value in EXPECTED.items():
        assert type(aid) is int and aid > 0 and len(value) == 3
        size, digest, label = value
        assert type(size) is int and 0 < size <= MAX_EXPANDED
        assert isinstance(digest, str) and len(digest) == 64
        assert all(c in "0123456789abcdef" for c in digest)
        stem = "e8-hosted-phase-eleven-carry-sixth01" + ("-receipt" if label == "original_upload_receipt" else "")
        assert EXPECTED_NAMES[aid] == stem + "-" + str(ORIGINAL_RUN) + "-1"
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / "e8-phase-eleven-carry-sixth01-native-result-artifact-publication01"
    assert not out.exists()
    out.mkdir(mode=0o700)
    RECEIPT = out / "PUBLICATION_RECEIPT.json"
    STATE["publisher_source_sha256"] = sha(Path(__file__).read_bytes())
    STATE["publisher_commit"] = os.environ["GITHUB_SHA"]
    STATE["publisher_run"] = int(os.environ["GITHUB_RUN_ID"])
    save()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(s, stop)
    signal.setitimer(signal.ITIMER_REAL, 1200)
    started = time.monotonic()
    try:
        current = request("/actions/runs/" + str(STATE["publisher_run"]))
        assert current["head_sha"] == STATE["publisher_commit"]
        assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW
        assert current["run_attempt"] == 1
        prior = request("/actions/workflows/" + str(current["workflow_id"]) +
            "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
        assert prior["total_count"] == len(prior["workflow_runs"]) == 1
        assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]
        original = request("/actions/runs/" + str(ORIGINAL_RUN))
        assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1
        assert original["status"] == "completed" and original["conclusion"] == ORIGINAL_CONCLUSION
        assert original["head_branch"] == ORIGINAL_BRANCH
        assert original["path"] == ORIGINAL_WORKFLOW
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB
        assert jobs["jobs"][0]["conclusion"] == ORIGINAL_CONCLUSION
        source = request("/git/commits/" + STATE["publisher_commit"])
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["original_run_metadata"] = {k: original[k] for k in
            ("id", "head_sha", "head_branch", "path", "run_attempt", "status", "conclusion")}
        pending = []
        pending_bytes = 0
        blob_cache = {}
        seen_paths = set()
        def flush():
            nonlocal tree, pending, pending_bytes
            if not pending: return
            record = {"status": "STARTED", "base_tree": tree, "entries": len(pending)}
            STATE["trees"].append(record); save()
            result = request("/git/trees", "POST", {"base_tree": tree, "tree": pending})
            assert isinstance(result["sha"], str) and len(result["sha"]) == 40
            tree = result["sha"]; record.update(status="CREATED", tree=tree)
            pending = []; pending_bytes = 0; STATE["current_tree"] = tree; save()
        def add(path, data, origin):
            nonlocal pending_bytes
            assert path.startswith(PREFIX + "/") and path not in seen_paths
            seen_paths.add(path)
            h = sha(data); oid = git_blob(data)
            row = {"path": path, "bytes": len(data), "sha256": h, "git_blob_sha": oid, "origin": origin}
            entry = {"path": path, "mode": "100644", "type": "blob"}
            try: text = data.decode("utf-8")
            except UnicodeDecodeError: text = None
            if origin.get("opaque_original_zip") or origin.get("original_member_part"): text = None
            if text is not None and len(data) <= 800000:
                entry["content"] = text; pending_bytes += len(data)
            else:
                if oid not in blob_cache:
                    blob_cache[oid] = upload_blob(data, path)
                entry["sha"] = blob_cache[oid]
            pending.append(entry); STATE["files"].append(row)
            if pending_bytes >= 1000000 or len(pending) >= 150: flush()
        def add_large_original_member(z, info, aid, binding):
            assert aid in EXPECTED and DIRECT_MEMBER_MAX < info.file_size
            if binding is None:
                assert info.file_size <= MAX_MEMBER
            else:
                assert aid == PACKED_ARTIFACT and info.filename == PACKED_MEMBER
                assert binding["member"] == info.filename and binding["bytes"] == info.file_size
                assert info.file_size <= MAX_EXPANDED
            digest = hashlib.sha256()
            object_digest = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            offset = 0
            pieces = []
            prefix = PREFIX + "/original_member_parts/" + str(aid) + "/" + info.filename
            with z.open(info) as stream:
                while True:
                    piece = stream.read(PART)
                    if not piece:
                        break
                    assert 0 < len(piece) <= PART and offset + len(piece) <= info.file_size
                    digest.update(piece); object_digest.update(piece)
                    path = prefix + "/part-" + str(len(pieces)).zfill(3) + ".bin"
                    add(path, piece, {"artifact_id": aid, "zip_member": info.filename,
                        "offset": offset, "opaque_original_member": True, "original_member_part": True})
                    pieces.append({"path": path, "offset": offset, "bytes": len(piece),
                        "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
                    offset += len(piece)
                assert stream.read(1) == b""
            assert offset == info.file_size
            if binding is not None:
                assert digest.hexdigest() == binding["sha256"]
            manifest = {"schema": "e8-exact-original-large-zip-member-parts-v1",
                "artifact_id": aid, "original_member": info.filename,
                "original_member_path": PREFIX + "/" + EXPECTED[aid][2] + "/" + info.filename,
                "original_member_bytes": offset, "original_member_sha256": digest.hexdigest(),
                "original_member_git_blob_sha": object_digest.hexdigest(),
                "original_member_git_blob_created": False,
                "original_zip_mode": oct(info.external_attr >> 16), "original_crc32": info.CRC,
                "parts": pieces, "pack_receipt_binding": binding,
                "all_original_member_bytes_preserved": True,
                "inner_archive_expanded": False, "recompression": False}
            add(prefix + "/PARTS.json",
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_original_member_slice_manifest": True})
            STATE.setdefault("large_original_members", []).append(manifest)
            save()
            return manifest
        for aid in sorted(EXPECTED):
            data = download(aid)
            archive_parts = []
            for i, offset in enumerate(range(0, len(data), PART)):
                piece = data[offset:offset + PART]
                path = PREFIX + "/original_archives/" + str(aid) + "/part-" + str(i).zfill(3) + ".bin"
                add(path, piece, {"artifact_id": aid, "offset": offset, "opaque_original_zip": True})
                archive_parts.append({"path": path, "offset": offset, "bytes": len(piece),
                    "sha256": sha(piece), "git_blob_sha": git_blob(piece)})
            parts_manifest = {"artifact_id": aid, "archive_bytes": len(data), "archive_sha256": sha(data),
                              "parts": archive_parts, "recompression": False}
            add(PREFIX + "/original_archives/" + str(aid) + "/PARTS.json",
                (json.dumps(parts_manifest, indent=2, sort_keys=True) + "\n").encode(),
                {"generated_exact_byte_slice_manifest": True})
            flush()
            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"
            save()
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                infos = z.infolist()
                assert 0 < len(infos) <= 10000
                assert sum(i.file_size for i in infos) <= MAX_EXPANDED
                packed = inspect_packed_member(z, aid, infos)
                inspection = {"artifact_id": aid, "archive_bytes": len(data),
                    "archive_sha256": sha(data), "member_count": len(infos),
                    "expanded_bytes": sum(i.file_size for i in infos),
                    "packed_member": packed,
                    "members": [{"name": i.filename, "bytes": i.file_size,
                        "compressed_bytes": i.compress_size, "crc32": i.CRC,
                        "original_zip_mode": oct(i.external_attr >> 16),
                        "directory": i.is_dir(),
                        "planned_representation": "directory_metadata" if i.is_dir() else
                            ("opaque_member_parts" if i.file_size > DIRECT_MEMBER_MAX else "original_member_file")} for i in infos],
                    "no_inner_archive_expansion": True, "no_recompression": True}
                STATE.setdefault("archive_inspections", []).append(inspection); save()
                add(PREFIX + "/archive_inspections/" + str(aid) + ".json",
                    (json.dumps(inspection, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_original_archive_directory_observation": True})
                flush()
                names = set()
                original_members = []
                for info in infos:
                    name = info.filename; rel = PurePosixPath(name)
                    assert name not in names and "\\" not in name and "\0" not in name
                    assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts
                    assert rel.parts and rel.as_posix() == name.rstrip("/")
                    names.add(name)
                    kind = stat.S_IFMT(info.external_attr >> 16)
                    assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1
                    if info.is_dir():
                        original_members.append({"original_member": name, "original_zip_mode": oct(info.external_attr >> 16),
                            "bytes": info.file_size, "compressed_bytes": info.compress_size, "crc32": info.CRC,
                            "representation": "directory_metadata", "logical_whole_member_published": False})
                        continue
                    assert kind != stat.S_IFDIR and 0 <= info.file_size
                    binding = packed if aid == PACKED_ARTIFACT and name == PACKED_MEMBER else None
                    if info.file_size > DIRECT_MEMBER_MAX:
                        member_manifest = add_large_original_member(z, info, aid, binding)
                        original_members.append({"original_member": name,
                            "original_member_path": member_manifest["original_member_path"],
                            "bytes": info.file_size, "compressed_bytes": info.compress_size, "crc32": info.CRC,
                            "original_zip_mode": oct(info.external_attr >> 16),
                            "sha256": member_manifest["original_member_sha256"],
                            "git_blob_sha": member_manifest["original_member_git_blob_sha"],
                            "representation": "opaque_member_parts", "logical_whole_member_published": False,
                            "parts_manifest_path": PREFIX + "/original_member_parts/" + str(aid) + "/" + name + "/PARTS.json"})
                        continue
                    assert info.file_size <= MAX_MEMBER
                    raw = z.read(info)
                    assert len(raw) == info.file_size
                    if binding is not None:
                        assert sha(raw) == binding["sha256"]
                    logical_path = PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix()
                    add(logical_path, raw,
                        {"artifact_id": aid, "zip_member": name, "original_zip_mode": oct(info.external_attr >> 16)})
                    original_members.append({"original_member": name, "original_member_path": logical_path,
                        "bytes": len(raw), "compressed_bytes": info.compress_size, "crc32": info.CRC,
                        "original_zip_mode": oct(info.external_attr >> 16),
                        "sha256": sha(raw), "git_blob_sha": git_blob(raw),
                        "representation": "original_member_file", "logical_whole_member_published": True})
                assert len(original_members) == len(infos)
                member_inventory = {"schema": "e8-complete-original-artifact-member-inventory-v1",
                    "artifact_id": aid, "archive_bytes": len(data), "archive_sha256": sha(data),
                    "member_count": len(infos), "members": original_members,
                    "all_original_bytes_preserved": True, "no_recompression": True,
                    "no_acceptance_or_intake_revalidation": True}
                add(PREFIX + "/original_member_inventories/" + str(aid) + ".json",
                    (json.dumps(member_inventory, indent=2, sort_keys=True) + "\n").encode(),
                    {"generated_complete_original_member_inventory": True})
                STATE.setdefault("original_member_inventories", []).append(member_inventory)
                save()
            STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()
        flush()
        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF", output_tree=tree,
                     seconds=time.monotonic() - started, complete_member_count=len(STATE["files"]))
        signal.setitimer(signal.ITIMER_REAL, 0); save()
        print("BEGIN_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY",
                     error_type=type(error).__name__, seconds=time.monotonic() - started)
        save()
        print("BEGIN_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")
        raise RuntimeError("Immutable metadata publication failed; original receipt is authoritative") from None
    finally:
        TOKEN = None

if __name__ == "__main__":
    main()
