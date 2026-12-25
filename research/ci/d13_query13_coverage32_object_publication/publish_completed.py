#!/usr/bin/env python3
"""Recover one exact completed artifact and publish accepted bytes. No Lean action."""
import hashlib, json, os, resource, stat, subprocess, sys, time
import urllib.error, urllib.request, zipfile
from pathlib import Path, PurePosixPath

REPO = Path(__file__).resolve().parents[3]
MANIFEST = Path(__file__).with_name("source_pins.json")
CHUNK = 1024 * 1024
LIMIT = 32 * 1024 * 1024

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h, count = hashlib.sha256(), 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block); count += len(block)
    return h.hexdigest(), count

def atomic(path, value):
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n"); stream.flush(); os.fsync(stream.fileno())
    os.replace(temporary, path)

def safe_member(name):
    need(isinstance(name, str) and name and "\\" not in name, "Invalid archive member")
    p = PurePosixPath(name)
    need(not p.is_absolute() and all(x not in ("", ".", "..") for x in name.split("/")),
         "Unsafe archive member")
    return p

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def github_json(url, token):
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-accepted-object-publication",
               "X-GitHub-Api-Version": "2022-11-28", "Authorization": "Bearer " + token}
    request = urllib.request.Request(url, headers=headers)
    with urllib.request.build_opener(NoRedirect).open(request, timeout=90) as response:
        data = response.read(1024 * 1024 + 1)
    need(len(data) <= 1024 * 1024, "Artifact metadata exceeded limit")
    return json.loads(data)

def download_artifact(c, out, record):
    token = os.environ.get("GH_TOKEN", "")
    need(bool(token), "Missing artifact read credential")
    base = "https://api.github.com/repos/" + c["repository"] + "/actions/artifacts/" + str(c["artifact"]["id"])
    metadata = github_json(base, token)
    a = c["artifact"]
    need(metadata["id"] == a["id"] and metadata["expired"] is False, "Wrong or expired artifact")
    need(metadata["size_in_bytes"] == a["bytes"] and metadata["digest"] == "sha256:" + a["sha256"],
         "Artifact metadata identity differs")
    need(metadata["workflow_run"]["id"] == c["source_gate"]["run_id"]
         and metadata["workflow_run"]["head_sha"] == c["source_gate"]["source_commit"]
         and metadata["workflow_run"]["head_branch"] == "research/d13-query13-product-coverage-split-ci",
         "Artifact workflow identity differs")
    record["artifact_metadata"] = {k: metadata[k] for k in ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run")}
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-accepted-object-publication",
               "X-GitHub-Api-Version": "2022-11-28", "Authorization": "Bearer " + token}
    request = urllib.request.Request(base + "/zip", headers=headers)
    opener = urllib.request.build_opener(NoRedirect)
    try:
        response = opener.open(request, timeout=90)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), "Artifact request failed")
        location = error.headers.get("Location", "")
        need(location.startswith("https://"), "Non-HTTPS artifact redirect")
        error.close()
        response = urllib.request.urlopen(urllib.request.Request(location,
            headers={"User-Agent": "p196-accepted-object-publication"}), timeout=90)
    archive = out / "completed-artifact.zip"
    count, h = 0, hashlib.sha256()
    with response, archive.open("xb") as target:
        for block in iter(lambda: response.read(CHUNK), b""):
            count += len(block)
            need(count <= a["bytes"], "Artifact exceeded expected size")
            h.update(block); target.write(block)
        target.flush(); os.fsync(target.fileno())
    need((h.hexdigest(), count) == (a["sha256"], a["bytes"]), "Artifact archive hash or size differs")
    record["archive"] = {"sha256": h.hexdigest(), "bytes": count, "complete": True,
                         "redirect_received_authorization": False}
    return archive

def extract_selected(c, archive, root):
    need(not os.path.lexists(root), "Never reuse an old extraction root")
    root.mkdir()
    rows = {}
    with zipfile.ZipFile(archive) as z:
        entries = z.infolist()
        need(len(entries) <= 10000, "Unexpected archive entry count")
        names = [item.filename for item in entries]
        need(len(names) == len(set(names)), "Duplicate archive members")
        by_name = {item.filename: item for item in entries}
        for name, pin in c["extraction_files"].items():
            relative = safe_member(name)
            need(name in by_name, "Missing selected artifact member: " + name)
            info = by_name[name]
            need(not info.is_dir() and not info.flag_bits & 1, "Invalid selected archive file")
            mode = info.external_attr >> 16
            need(not stat.S_ISLNK(mode), "Archive symlink rejected")
            need(0 <= info.file_size <= LIMIT, "Selected file exceeds limit")
            if pin["bytes"] is not None:
                need(info.file_size == pin["bytes"], "Selected member length differs: " + name)
            destination = root.joinpath(*relative.parts)
            destination.parent.mkdir(parents=True, exist_ok=True)
            h, count = hashlib.sha256(), 0
            with z.open(info) as source, destination.open("xb") as target:
                for block in iter(lambda: source.read(CHUNK), b""):
                    count += len(block); need(count <= LIMIT, "Selected stream exceeds limit")
                    h.update(block); target.write(block)
                target.flush(); os.fsync(target.fileno())
            need(count == info.file_size and h.hexdigest() == pin["sha256"],
                 "Selected member hash or size differs: " + name)
            destination.chmod(0o444)
            rows[name] = {"sha256": h.hexdigest(), "bytes": count}
    return rows

def helper_limits():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))

def main():
    need(len(sys.argv) == 3, "Expected output directory and manifest digest")
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    out = Path(sys.argv[1]).resolve()
    need(out.parent == runner and out.name.startswith("d13-query13-coverage32-object-publication-"),
         "Output must be a fresh owned runner directory")
    out.mkdir(exist_ok=False)
    receipt = out / "extraction-receipt.json"
    record = {"schema": "p196.accepted-object-extraction.actual.v1", "status": "running",
              "execution_commit": os.environ.get("GITHUB_SHA"), "compiler_invocations": 0,
              "checker_invocations": 0, "reconstruction_invocations": 0,
              "original_receipts_rewritten": False, "automatic_retry": False,
              "started_unix": time.time(), "stage": "pin_validation"}
    atomic(receipt, record)
    try:
        need(digest(MANIFEST)[0] == sys.argv[2], "Publication manifest changed")
        c = json.loads(MANIFEST.read_text())
        need(c["status"] == "PREPARED_REPORTS_ONLY_NO_PROOF_EXECUTION"
             and c["controller_sha256"] == digest(Path(__file__))[0], "Controller pin differs")
        need(c["repository"] == "taco-jpg/p196-algorithm"
             and os.environ["GITHUB_REPOSITORY"] == c["repository"]
             and os.environ["GITHUB_REF_NAME"] == c["branch"], "Wrong repository or branch")
        need(c["compiler_invocations"] == c["checker_invocations"] == c["recovery_recompilations"] == 0,
             "Unexpected proof action requested")
        selected = c["selected_targets"] + c["selected_recovered"]
        need(c["selected_recovered"] == [] and 0 < len(selected) <= 32
             and len(selected) == len(set(selected))
             and len(c["original_target_order"]) == 32
             and selected == c["original_target_order"][:len(selected)], "Selection differs")
        helper = REPO / c["helper"]["path"]
        need(digest(helper)[0] == c["helper"]["sha256"], "Publication helper changed")
        record.update(manifest_sha256=sys.argv[2], helper_sha256=c["helper"]["sha256"],
                      source_gate=c["source_gate"], selected=selected, stage="artifact_download")
        atomic(receipt, record)
        archive = download_artifact(c, out, record)
        record["stage"] = "selected_byte_extraction"; atomic(receipt, record)
        need(c["original_gate_root_basename"] == "d13-query13-product-coverage-split-coverage", "Unexpected old gate root")
        gate_root = runner / c["original_gate_root_basename"]
        extracted = extract_selected(c, archive, gate_root)
        record["extracted_files"] = extracted
        master = json.loads((gate_root / "strict-object-verification.json").read_text())
        need(master["status"] in ("passed", "failed")
             and master["status"] == c["source_gate"]["original_master_status"]
             and master["source_commit"] == c["source_gate"]["source_commit"]
             and master["manifest_sha256"] == c["source_gate"]["pins_sha256"]
             and master["completed_targets"] == c["selected_targets"], "Original completed gate differs")
        original_pins = json.loads((gate_root / "source_pins.json").read_text())
        need(original_pins["target_order"] == c["original_target_order"], "Original target order differs")
        for name in selected:
            actual_root = str(gate_root / "payload" / original_pins["targets"][name]["source"])
            need(master["targets"][name]["source"] == actual_root,
                 "Original absolute receipt root differs; do not rewrite raw receipts")
        record["stage"] = "accepted_byte_publication"; atomic(receipt, record)
        args = [sys.executable, "-I", str(helper), "--gate-output", str(gate_root),
                "--repo-root", str(REPO), "--report-dir", c["report_dir"],
                "--pins-sha256", c["source_gate"]["pins_sha256"],
                "--source-commit", c["source_gate"]["source_commit"]]
        for name in c["selected_targets"]:
            args += ["--target", name]
        for name in c["selected_recovered"]:
            args += ["--recovered", name]
        clean_env = {"PATH": os.environ.get("PATH", ""), "LANG": "C.UTF-8",
                     "LC_ALL": "C.UTF-8", "PYTHONUTF8": "1"}
        started = time.monotonic()
        action = subprocess.run(args, cwd=REPO, env=clean_env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                timeout=180, preexec_fn=helper_limits, start_new_session=True)
        (out / "helper.stdout").write_text(action.stdout, encoding="utf-8")
        (out / "helper.stderr").write_text(action.stderr, encoding="utf-8")
        record["helper_action"] = {"command": args, "exit_code": action.returncode,
            "seconds": time.monotonic()-started, "stdout_sha256": digest(out/"helper.stdout")[0],
            "stderr_sha256": digest(out/"helper.stderr")[0], "credential_environment": False,
            "single_cpu": True, "address_space_limit_bytes": 512*1024**2, "cpu_limit_seconds": 120,
            "wall_limit_seconds": 180}
        need(action.returncode == 0, "Accepted-object publication helper failed")
        result = json.loads(action.stdout)
        need(result["status"] == "published" and result["modules"] == selected
             and result["not_published"] == {}, "A selected accepted object was not published")
        report = REPO.joinpath(*safe_member(c["report_dir"]).parts)
        manifest_path = report / "manifest.json"
        need(digest(manifest_path)[0] == result["manifest_sha256"], "Published manifest differs")
        publication = json.loads(manifest_path.read_text())
        need(set(publication["published"]) == set(selected)
             and publication["source_commit"] == c["source_gate"]["source_commit"]
             and publication["original_master_sha256"] == c["source_gate"]["master_sha256"]
             and publication["compiler_or_replay_invoked"] is False, "Published provenance differs")
        for relative, pin in publication["files"].items():
            path = report.joinpath(*safe_member(relative).parts)
            need(digest(path) == (pin["sha256"], pin["bytes"]), "Published payload changed")
        for name, pin in extracted.items():
            need(digest(gate_root.joinpath(*safe_member(name).parts)) == (pin["sha256"], pin["bytes"]),
                 "Original extracted bytes changed")
        need(digest(archive) == (c["artifact"]["sha256"], c["artifact"]["bytes"]),
             "Original artifact changed")
        need(digest(MANIFEST)[0] == sys.argv[2]
             and digest(Path(__file__))[0] == c["controller_sha256"]
             and digest(helper)[0] == c["helper"]["sha256"], "Publication source changed")
        record.update(status="passed", stage="complete", publication=result,
                      all_extracted_original_bytes_unchanged=True,
                      original_archive_unchanged=True, source_and_helper_unchanged=True,
                      completed_unix=time.time())
    except BaseException as error:
        record.update(status="failed", completed_unix=time.time(),
                      error=str(error) if isinstance(error, ValueError) else type(error).__name__)
        if isinstance(error, urllib.error.HTTPError):
            record["http_status"] = error.code
        raise
    finally:
        atomic(receipt, record)
    print(json.dumps({"status": record["status"], "receipt_sha256": digest(receipt)[0],
                      "publication_manifest_sha256": record["publication"]["manifest_sha256"]}))

if __name__ == "__main__":
    main()
