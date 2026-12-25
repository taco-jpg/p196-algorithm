#!/usr/bin/env python3
"""One original ZIP custody pass; no target program, proof, or log fetch."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import time
import zipfile

ROOT = Path("/tmp/p196_fixed_cut_chain_original_custody_51819971414")
ARCHIVE = ROOT / "original.zip"
EXPECTED_BYTES = 5742222
EXPECTED_SHA = "8416a3bb0be50938c77957102efea8c38607f65be52db06b56709321f5533780"
MAX_MEMBERS = 8192
MAX_MEMBER_BYTES = 32 * 1024 * 1024
MAX_TOTAL_BYTES = 256 * 1024 * 1024
MAX_SELECTED_BYTES = 128 * 1024 * 1024

def need(ok, message):
    if not ok:
        raise ValueError(message)

def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(data)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def canonical(name):
    need(type(name) is str and name and "\0" not in name and "\\" not in name, "Invalid original path")
    need(not name.startswith("/") and all(p not in ("", ".", "..") for p in name.split("/")), "Noncanonical original path")
    need(str(PurePosixPath(name)) == name and ":" not in name.split("/")[0], "Unsafe original path")
    return name

def main():
    need(not (ROOT / "intake_started.json").exists(), "Original intake already started; no repetition")
    need(not (ROOT / "original_members").exists() and not (ROOT / "selected").exists(), "Fresh custody output required")
    roles = json.loads((ROOT / "roles.json").read_text())["roles"]
    need(len(roles) == 58 and len({r["role"] for r in roles}) == 58 and
         len({r["archive_member"] for r in roles}) == 58, "Exact reviewed role domain")
    for r in roles:
        need(r["archive_member"] == r["logical_path"].lstrip("/"), "Original logical-to-archive mapping")
        canonical(r["archive_member"])
        canonical(r["publication_path"])
    receipt = {
        "schema": "p196-fixed-cut-chain-original-direct-custody-v1",
        "status": "STARTED",
        "run_id": 51819971414, "job_id": 160204397440, "attempt": 1,
        "source_commit": "b5d410e3f6b014dcaaeaf7d25389eac22f2cd41a",
        "artifact_id": 17861328355,
        "archive_bytes": EXPECTED_BYTES, "archive_sha256": EXPECTED_SHA,
        "provider_artifact_downloads": 1, "archive_scans": 0, "member_body_reads": 0,
        "original_job_log_successful_reads": 0, "original_job_log_failed_zero_byte_reads": 2,
        "stdout_decoder_calls": 0, "nested_archives_opened": 0,
        "compiler_calls": 0, "kernel_replays": 0, "solver_calls": 0, "native_queries": 0,
        "original_proof_status": "PENDING_RAW_EVIDENCE_INSPECTION",
        "library_file_id": "libfile_86e3e7d055d881918dbd9af21988e6da", "library_version": 0
    }
    dump(ROOT / "intake_started.json", receipt)
    started = time.monotonic()
    inventory, selected, seen = [], {}, set()
    total = selected_bytes = 0
    try:
        need(ARCHIVE.stat().st_size == EXPECTED_BYTES and digest(ARCHIVE) == EXPECTED_SHA, "Pinned original archive identity")
        lib = json.loads((ROOT / "library_receipt.json").read_text())["structuredContent"]
        need(lib["status"] == "succeeded" and lib["library_file_id"] == receipt["library_file_id"] and
             lib["current_version_number"] == 0 and lib["file_size_bytes"] == EXPECTED_BYTES, "Exact raw ZIP Library custody")
        saved = ROOT / "p196_finite_cut_chain_original_51819971414.zip"
        for a in lib.get("xattrs", []):
            os.setxattr(saved, a["name"], a["value"].encode())
            need(os.getxattr(saved, a["name"]) == a["value"].encode(), "Library xattr readback")
        os.setxattr(saved, "user.library-file-id", lib["library_file_id"].encode())
        need(os.getxattr(saved, "user.library-file-id").decode() == lib["library_file_id"], "Library identity readback")
        wanted = {r["archive_member"]: r for r in roles}
        receipt["archive_scans"] = 1
        with zipfile.ZipFile(ARCHIVE, "r") as archive:
            infos = archive.infolist()
            need(len(infos) <= MAX_MEMBERS, "Bounded member inventory")
            for info in infos:
                need(time.monotonic() - started < 600, "Bounded original custody pass")
                original = info.orig_filename
                directory = info.is_dir()
                name = canonical(original[:-1] if directory and original.endswith("/") else original)
                need(name not in seen and not (info.flag_bits & 1), "Duplicate or encrypted original member")
                seen.add(name)
                mode = (info.external_attr >> 16) & 0xFFFF
                kind = stat.S_IFMT(mode)
                need(kind in (0, stat.S_IFREG, stat.S_IFDIR) and (kind != stat.S_IFDIR or directory),
                     "Original entry must be regular or directory; no symlinks")
                need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                     0 <= info.file_size <= MAX_MEMBER_BYTES, "Bounded supported member")
                total += info.file_size
                need(total <= MAX_TOTAL_BYTES and (not directory or info.file_size == 0), "Bounded uncompressed inventory")
                row = {"member": original, "canonical_path": name, "directory": directory,
                       "bytes": info.file_size, "compressed_bytes": info.compress_size,
                       "crc32": info.CRC, "compression": info.compress_type, "mode": mode, "flag_bits": info.flag_bits}
                if directory:
                    row["sha256"] = hashlib.sha256(b"").hexdigest()
                    inventory.append(row)
                    continue
                output = ROOT / "original_members" / name
                output.parent.mkdir(parents=True, exist_ok=True)
                h = hashlib.sha256()
                git = hashlib.sha1(("blob " + str(info.file_size) + "\0").encode())
                count = 0
                with archive.open(info, "r") as source, output.open("xb") as dest:
                    for block in iter(lambda: source.read(1024 * 1024), b""):
                        count += len(block)
                        need(count <= info.file_size and count <= MAX_MEMBER_BYTES, "Bounded original member body")
                        h.update(block)
                        git.update(block)
                        dest.write(block)
                receipt["member_body_reads"] += 1
                need(count == info.file_size, "Complete original member body")
                row.update(sha256=h.hexdigest(), git_blob=git.hexdigest(), local_path=str(output))
                inventory.append(row)
                if name in wanted:
                    r = wanted[name]
                    selected_bytes += count
                    need(selected_bytes <= MAX_SELECTED_BYTES, "Bounded selected custody")
                    dest = ROOT / r["publication_path"]
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    os.link(output, dest)
                    selected[r["role"]] = dict(r, status="EXACT_ORIGINAL_MEMBER", bytes=count,
                        sha256=row["sha256"], git_blob=row["git_blob"], local_path=str(dest))
        records = [selected.get(r["role"], dict(r, status="ABSENT_FROM_ORIGINAL_ARTIFACT")) for r in roles]
        dump(ROOT / "original_member_inventory.json", {
            "schema": "p196-original-artifact-member-inventory-v1", "member_count": len(inventory),
            "regular_files": receipt["member_body_reads"], "total_uncompressed_bytes": total,
            "members": inventory, "archive_scans": 1, "nested_archives_opened": 0,
            "all_regular_member_digests_complete": True
        })
        dump(ROOT / "original_role_inventory.json", {
            "schema": "p196-original-fixed-batch-role-inventory-v1", "roles": records, "fixed_roles": 58,
            "selected_files": len(selected), "selected_bytes": selected_bytes,
            "absence_is_not_a_proof_outcome": True,
            "reviewed_stdout_bounds": {"per_file_bytes": 2 * 1024 * 1024, "total_bytes": 8 * 1024 * 1024},
            "all_selected_within_stdout_per_file_bound": all(r["bytes"] <= 2 * 1024 * 1024 for r in selected.values()),
            "selected_within_stdout_total_bound": selected_bytes <= 8 * 1024 * 1024
        })
        receipt.update(status="PASS_EXACT_ORIGINAL_ZIP_CUSTODY",
                       member_count=len(inventory), total_uncompressed_bytes=total,
                       selected_roles=len(selected), absent_roles=[r["role"] for r in records if r["status"] != "EXACT_ORIGINAL_MEMBER"],
                       selected_bytes=selected_bytes, wall_seconds=time.monotonic() - started)
        dump(ROOT / "intake_receipt.json", receipt)
        outcomes = {}
        for role in ("coordinator_failure", "batch_verification", "0_compile_receipt", "0_official_receipt",
                     "1_compile_receipt", "1_official_receipt", "2_compile_receipt", "2_official_receipt"):
            if role in selected:
                value = json.loads(Path(selected[role]["local_path"]).read_text())
                outcomes[role] = {key: value[key] for key in ("status", "module", "returncode", "error_type", "error", "completed_stages") if key in value}
        print(json.dumps({"custody": receipt, "observed_raw_status_fields": outcomes}))
    except BaseException as error:
        receipt.update(status="FAILED_ORIGINAL_CUSTODY", error_type=type(error).__name__,
                       error=str(error), wall_seconds=time.monotonic() - started,
                       preserved_inventory_rows=len(inventory))
        dump(ROOT / "intake_failure.json", receipt)
        dump(ROOT / "partial_member_inventory.json", {"members": inventory})
        raise

if __name__ == "__main__":
    main()

