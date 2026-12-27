#!/usr/bin/env python3
"""Restore the exact saved runtime without invoking Lean or the checker."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import shutil
import stat
import subprocess
import sys
import urllib.error
sys.dont_write_bytecode = True

ZIP_BYTES = 560416578
ZIP_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
INSTALLER_SHA = "90c197db9b646eca087f6818c67297eee556dbf9ba9eee346520de3dfd6e844d"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
MANIFEST_SHA = "5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
ROOT = Path("/dev/shm/p196-native-runtime36")
MANIFEST = Path("/dev/shm/p196-native-runtime36-files_manifest.json")
INSTALL_RECEIPT = Path("/dev/shm/p196-native-runtime36-install-receipt.json")
FILE_BYTES = 1829387837
BLOCK = 1024 * 1024
PLAN_SHA = "0afcfd0bf8862431f95a5911b87cde6f8623de442fa16d552f15440d880c7272"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(BLOCK), b""):
            h.update(block)
    return h.hexdigest()


def canonical(value):
    require(isinstance(value, str) and os.path.isabs(value) and
            os.path.normpath(value) == value, "Canonical absolute path required")
    path = Path(value)
    require(path.anchor == "/", "Single POSIX root required")
    for p in (path, *path.parents):
        require(not p.is_symlink(), "Symlink path")
    return path


def safe_error(error):
    result = {"type": type(error).__name__}
    if isinstance(error, urllib.error.HTTPError):
        result["http_status"] = error.code
    elif isinstance(error, ValueError):
        result["detail"] = str(error)
    elif isinstance(error, OSError):
        result["errno"] = error.errno
    return result


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def restore(packet, work, copywork):
    rec = {
        "schema": "p196-native637-runtime-restoration/v1", "status": "IN_PROGRESS",
        "artifact_id": 17860608186, "artifact_run_id": 51818078399,
        "artifact_head": "e93ebf8f64f29fc8703b26f482e685a881cb9adc",
        "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA,
        "installer_sha256": INSTALLER_SHA, "downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "runtime_builds": 0,
        "accepted_object_reads": 0, "accepted_rebuilds": 0, "accepted_replays": 0,
        "acceptance_assessments": 0, "download_attempts": 0,
        "installer_python_attempts": 0, "automatic_retry": False,
        "partial_output_preserved": True,
        "partial_download_policy": "No download is made by this runtime consumer; the readonly provider ZIP, installer output, logs and receipts remain.",
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    receipt = work / "runtime_restoration_receipt.json"
    write(receipt, rec)
    code = 2
    try:
        installer = packet / "install_runtime36.py"
        downloader = packet / "historical_inventory_downloader.py"
        require(sha(installer) == INSTALLER_SHA and sha(downloader) == DOWNLOADER_SHA,
                "Runtime control source differs")
        for p in (ROOT, MANIFEST, INSTALL_RECEIPT):
            canonical(str(p))
            require(not os.path.lexists(p), "Prior runtime evidence must remain untouched")
        require(shutil.disk_usage(work).free >= ZIP_BYTES + 64 * BLOCK,
                "Insufficient disk for the runtime ZIP and evidence")
        require(shutil.disk_usage(ROOT.parent).free >= FILE_BYTES + 64 * BLOCK,
                "Insufficient tmpfs space for the fixed runtime")
        rec["disk_free_before"] = shutil.disk_usage(work).free
        rec["tmpfs_free_before"] = shutil.disk_usage(ROOT.parent).free
        rec["cpu_affinity_before"] = sorted(os.sched_getaffinity(0))
        rec["memory_before"] = Path("/proc/meminfo").read_text()
        plan_raw = (packet / "target_plan.json").read_bytes()
        require(hashlib.sha256(plan_raw).hexdigest() == PLAN_SHA, "Runtime plan differs")
        plan = json.loads(plan_raw)
        require(plan["accepted_catalog_unchanged"] == 653 and
                [p["id"] for p in plan["providers"]] == ["original636", "original614"] and
                "runtime_archive" in plan["providers"][0] and
                "runtime_archive" not in plan["providers"][1],
                "Runtime is supplied only by original636 within the exact two-provider plan")
        provider = plan["providers"][0]
        copy_receipt_path = canonical(str(copywork / provider["receipt_file"]))
        copy_receipt_raw = copy_receipt_path.read_bytes()
        copy_receipt = json.loads(copy_receipt_raw)
        for key, expected in provider["receipt_expected"].items():
            require(type(copy_receipt.get(key)) is type(expected) and
                    copy_receipt[key] == expected, "Runtime copy receipt differs: " + key)
        for key in provider["zero_counters"]:
            require(type(copy_receipt.get(key)) is int and copy_receipt[key] == 0,
                    "Runtime byte provider performed forbidden work")
        require(copy_receipt["new_job"] == rec["new_job"] and
                all(rec["new_job"].values()) and rec["new_job"]["GITHUB_RUN_ATTEMPT"] == "1",
                "Runtime copy receipt belongs to another original job")
        observed, pin = copy_receipt["runtime_archive"], provider["runtime_archive"]
        for key in ("relative", "bytes", "sha256", "mode"):
            require(type(observed.get(key)) is type(pin[key]) and observed[key] == pin[key],
                    "Saved runtime ZIP identity differs")
        require(pin["bytes"] == ZIP_BYTES and pin["sha256"] == ZIP_SHA and pin["mode"] == "0444",
                "Pinned runtime bytes differ")
        member, suffix = observed["member"], pin["archive_suffix"]
        require((member == suffix or member.endswith("/" + suffix)) and
                not member.startswith("/") and os.path.normpath(member) == member and
                ".." not in Path(member).parts and "\\" not in member and
                observed["original_work_suffix"] == suffix and
                member[:-len(suffix)] == copy_receipt["first_observed_archive_prefix"],
                "Saved runtime archive location differs")
        require(observed["crc32_status"] == "FIRST_OBSERVED_IN_EXACT_ZIP" and
                type(observed["crc32"]) is int and 0 <= observed["crc32"] < 2**32,
                "Saved runtime CRC observation is absent")
        archive = canonical(str(copywork / pin["relative"]))
        require(copywork in archive.parents and stat.S_ISREG(archive.stat().st_mode) and
                stat.S_IMODE(archive.stat().st_mode) == 0o444 and
                archive.stat().st_size == ZIP_BYTES and sha(archive) == ZIP_SHA,
                "Saved runtime ZIP bytes or readonly mode differ")
        rec["provider_receipt_sha256"] = hashlib.sha256(copy_receipt_raw).hexdigest()
        rec["runtime_archive_path"] = str(archive)
        rec["runtime_archive_member"] = member
        rec["runtime_transport"] = "ORIGINAL636_PROVIDER_SAVED_RUNTIME_ZIP"
        rec["transport_artifact_id"] = 17948323791
        rec["transport_artifact_sha256"] = plan["providers"][0]["receipt_expected"]["actual_zip_sha256"]
        rec["download_status"] = "REUSED_EXACT_ALREADY_COPIED_RUNTIME_ZIP_NO_DOWNLOAD"
        rec["installer_python_attempts"] = 1
        command = [sys.executable, "-I", str(installer), "--runtime-zip", str(archive)]
        rec["installer_python_command"] = command
        write(receipt, rec)
        env = dict(os.environ)
        env.pop("P196_GITHUB_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        with (work / "install_runtime36.log").open("x") as log:
            run = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT,
                                 env=env, timeout=1200, check=False)
        rec["installer_python_exit_code"] = run.returncode
        require(run.returncode == 0, "Pinned installer failed")
        raw = INSTALL_RECEIPT.read_bytes()
        installed = json.loads(raw)
        require(installed["status"] == "PASS_EXACT_PINNED_RUNTIME_INSTALLED_WITHOUT_EXECUTION"
                and installed["installation_verified"] is True, "Installer receipt is not PASS")
        for key in ("tool_executions", "tool_builds", "proof_calls", "intake_calls",
                    "p196_accepted_object_reads", "network_calls"):
            require(installed[key] == 0, "Installer execution scope differs")
        require(installed["files_manifest_sha256"] == MANIFEST_SHA and
                sha(MANIFEST) == MANIFEST_SHA and
                installed["manifest_entry_count"] == 5116 and
                installed["installed_entry_count"] == 5118 and
                installed["regular_file_bytes"] == FILE_BYTES, "Runtime inventory differs")
        require(installed["lean"] == {"path": str(ROOT / "lean4/bin/lean"), "sha256": LEAN_SHA}
                and installed["checker"] ==
                {"path": str(ROOT / "checker/.lake/build/bin/lean4checker"), "sha256": CHECKER_SHA},
                "Runtime tools or paths differ")
        require(sha(archive) == ZIP_SHA, "Copied runtime ZIP changed")
        require(sha(copy_receipt_path) == rec["provider_receipt_sha256"] and
                stat.S_IMODE(archive.stat().st_mode) == 0o444,
                "Provider receipt or runtime ZIP mode changed during installation")
        rec.update(status="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION",
                   installer_receipt_sha256=hashlib.sha256(raw).hexdigest(),
                   installed_tree_sha256=installed["installed_tree_sha256"],
                   lean=installed["lean"], checker=installed["checker"],
                   lean_sysroot=str(ROOT / "lean4"), accepted_catalog_unchanged=653,
                   disk_free_after=shutil.disk_usage(work).free,
                   tmpfs_free_after=shutil.disk_usage(ROOT.parent).free)
        code = 0
    except BaseException as error:
        rec.update(status="FAILED_RUNTIME_RESTORATION_EVIDENCE_RETAINED", error=safe_error(error))
    finally:
        write(receipt, rec)
        print(json.dumps(rec, sort_keys=True), flush=True)
    return code


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True)
    parser.add_argument("--copy636-work", required=True)
    args = parser.parse_args()
    packet = canonical(str(Path(__file__).absolute().parent))
    work = canonical(args.work)
    copywork = canonical(args.copy636_work)
    require(not work.exists() and work.parent.is_dir(), "Fresh runtime-copy work required")
    require(copywork.is_dir(), "Prepared original636 copy is absent")
    paths = [packet, work, copywork, ROOT]
    for i, a in enumerate(paths):
        for b in paths[i + 1:]:
            require(a != b and a not in b.parents and b not in a.parents,
                    "Runtime, provider, packet and output roots must be disjoint")
    work.mkdir(mode=0o700)
    return restore(packet, work, copywork)


if __name__ == "__main__":
    raise SystemExit(main())
