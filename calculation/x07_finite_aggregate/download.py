"""Pin and download the exact successful finite-run artifact cohort."""
from __future__ import annotations
import json
import os
from pathlib import Path
import shutil
import urllib.error
import urllib.parse
import urllib.request
from intake import require, digest, extract_zip, validate_artifact_metadata, validate_extracted_zip

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class GitHub:
    def __init__(self, repository, token):
        require(repository == "taco-jpg/p196-algorithm", "Unexpected repository")
        self.base = "https://api.github.com/repos/" + repository
        self.token = token

    def request(self, url, *, redirects=True):
        require(url.startswith(self.base + "/"), "Unexpected authenticated API host/path")
        headers = {"Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-source-bound-intake"}
        if self.token:
            headers["Authorization"] = "Bearer " + self.token
        req = urllib.request.Request(url, headers=headers)
        opener = urllib.request.build_opener() if redirects else urllib.request.build_opener(NoRedirect)
        return opener.open(req, timeout=45)

    def json(self, relative):
        with self.request(self.base + relative) as response:
            return json.load(response)

    def artifacts(self, run_id):
        found, page = [], 1
        while True:
            result = self.json(f"/actions/runs/{run_id}/artifacts?per_page=100&page={page}")
            found.extend(result["artifacts"])
            if len(found) >= result["total_count"]:
                break
            require(result["artifacts"], "Truncated artifact pagination")
            page += 1
        require(len({row["id"] for row in found}) == len(found), "Repeated artifact identity")
        return found

    def download(self, artifact_id, destination):
        # Never forward the GitHub authorization header to a signed storage URL.
        url = self.base + f"/actions/artifacts/{artifact_id}/zip"
        try:
            response = self.request(url, redirects=False)
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308), "Artifact redirect failed")
            location = error.headers.get("Location", "")
            parsed = urllib.parse.urlparse(location)
            require(parsed.scheme == "https" and parsed.netloc and not parsed.username,
                    "Unsafe artifact redirect")
            response = urllib.request.urlopen(
                urllib.request.Request(location, headers={"User-Agent": "p196-source-bound-intake"}),
                timeout=45)
        destination = Path(destination)
        temporary = destination.with_suffix(".partial")
        with response, temporary.open("wb") as target:
            while block := response.read(1024 * 1024):
                target.write(block)
        temporary.replace(destination)

def artifact_requests(config, plan):
    finite = config["finite"]
    prefix = f'x07-finite-{finite["run_id"]}-{finite["run_attempt"]}'
    requests = []
    for shard in range(8):
        requests.append({"name": f"{prefix}-s{shard}-prepare", "kind": "prepare", "shard": shard})
        for index, entry in enumerate(plan["common_modules"]):
            requests.append({"name": f"{prefix}-s{shard}-common{index}", "kind": "common",
                             "shard": shard, "module": entry["module"], "slot": index})
    for entry in plan["leaves"]:
        requests.append({"name": f'{prefix}-s{entry["shard"]}-leaf{entry["slot"]}',
                         "kind": "leaf", "shard": entry["shard"], "slot": entry["slot"],
                         "module": entry["module"]})
    require(len(requests) == 85 and len({row["name"] for row in requests}) == 85,
            "Incomplete finite artifact cohort")
    return requests

def discover(config, plan, directory, write_json):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    inventory_path = directory / "inventory.json"
    result = {"schema": 1, "status": "incomplete", "artifacts": [],
              "mathematical_acceptance_claimed": False, "ledger_written": False}
    write_json(inventory_path, result)
    api = GitHub(config["repository"], os.environ.get("GITHUB_TOKEN", ""))
    try:
        finite = config["finite"]
        run = api.json(f'/actions/runs/{finite["run_id"]}')
        require(run.get("head_sha") == finite["source_commit"]
                and str(run.get("run_attempt")) == str(finite["run_attempt"])
                and run.get("path") == finite["workflow_path"],
                "Wrong finite workflow run")
        require(run.get("status") == "completed" and run.get("conclusion") == "success",
                "Finite workflow has not completed successfully")
        result["finite_run"] = run
        rows = api.artifacts(finite["run_id"])
        requests = artifact_requests(config, plan)
        base = config["base"]
        base_rows = api.artifacts(base["run_id"])
        requested = []
        for request in requests:
            candidates = [row for row in rows if row["name"] == request["name"]]
            require(len(candidates) == 1, "Missing/duplicate artifact: " + request["name"])
            requested.append((request, candidates[0], finite))
        candidates = [row for row in base_rows if row["id"] == base["artifact_id"]]
        require(len(candidates) == 1, "Missing pinned accepted-base artifact")
        requested.append(({"kind": "base", "name": base["artifact_name"]}, candidates[0], base))
        for request, row, provenance in requested:
            expected = {"name": request["name"], "run_id": provenance["run_id"],
                        "source_commit": provenance["source_commit"]}
            if request["kind"] == "base":
                expected.update(id=base["artifact_id"], zip_sha256=base["zip_sha256"])
            archive_hash = validate_artifact_metadata(row, expected)
            folder = directory / "artifacts" / str(row["id"])
            folder.mkdir(parents=True, exist_ok=True)
            archive = folder / "artifact.zip"
            if archive.exists() and (archive.stat().st_size != row["size_in_bytes"]
                                     or digest(archive) != archive_hash):
                # Only this downloader's corrupt cache is replaced; the immutable
                # GitHub artifact digest remains mandatory.
                archive.unlink()
            if not archive.exists():
                api.download(row["id"], archive)
            require(archive.stat().st_size == row["size_in_bytes"], "ZIP byte size mismatch")
            extracted = folder / "extracted"
            require(digest(archive) == archive_hash, "Downloaded ZIP digest mismatch")
            if extracted.exists():
                require(not extracted.is_symlink(), "Extraction root is a symlink")
                try:
                    validate_extracted_zip(archive, extracted)
                except ValueError as error:
                    write_json(folder / "extraction_recovery.json",
                               {"status": "replacing_incomplete_own_cache",
                                "reason": str(error), "zip_sha256": archive_hash})
                    shutil.rmtree(extracted)
                    extract_zip(archive, extracted, archive_hash)
            else:
                extract_zip(archive, extracted, archive_hash)
            result["artifacts"].append({**request, "metadata": row,
                                        "zip_sha256": archive_hash,
                                        "archive": str(archive), "directory": str(extracted)})
            write_json(inventory_path, result)
        result["status"] = "downloaded_not_mathematically_validated"
    except Exception as error:
        result["status"] = "blocked"
        result["error"] = repr(error)
    write_json(inventory_path, result)
    return 0 if result["status"] == "downloaded_not_mathematically_validated" else 1

