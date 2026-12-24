#!/usr/bin/env python3
"""Bind three retained Anchor/Closure gates to exact 865 inputs; no Lean invocation."""
import argparse,ast,copy,gzip,hashlib,io,json,os,pprint,re,stat,subprocess,sys,tarfile,unittest,urllib.request,urllib.parse,zipfile
from pathlib import Path,PurePosixPath
REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
MAX_ARCHIVE_BYTES=12*1024*1024
MAX_MEMBER_BYTES=24*1024*1024
ROOT=Path(os.environ.get("P196_EVIDENCE_ROOT",os.environ.get("GITHUB_WORKSPACE",Path.cwd()))).resolve()
BASE=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"p196-active-865-finalize"
BASE.mkdir(parents=True,exist_ok=True)

def require(value, message):
    if not value:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        require(parsed.scheme == "https", "Non-HTTPS artifact redirect")
        require(parsed.hostname and not parsed.username and not parsed.password,
                "Invalid artifact redirect destination")
        result = super().redirect_request(req, fp, code, msg, headers, newurl)
        if urllib.parse.urlsplit(req.full_url).hostname != parsed.hostname:
            result.remove_header("Authorization")
            result.unredirected_hdrs.pop("Authorization", None)
            result.unredirected_hdrs.pop("authorization", None)
        return result


def download(url, limit):
    require(url.startswith(API + "/"), "Unapproved initial API URL")
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    headers = {"Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "p196-retained-evidence-installer"}
    if token:
        headers["Authorization"] = "Bearer " + token
    request = urllib.request.Request(url, headers=headers)
    with urllib.request.build_opener(SafeRedirect()).open(request, timeout=90) as response:
        data = response.read(limit + 1)
    require(len(data) <= limit, "Downloaded evidence exceeds its bounded size")
    return data


def api(path):
    return json.loads(download(API + path, 4 * 1024 * 1024))


def path_at(root, relative):
    p = PurePosixPath(relative)
    require(not p.is_absolute() and p.parts and ".." not in p.parts,
            "Unsafe repository evidence path")
    result = root.joinpath(*p.parts)
    require(result.resolve().is_relative_to(root), "Evidence path leaves repository")
    return result


def bound_archive(root, artifact, relative, pending):
    expected = artifact["digest"]
    require(expected.startswith("sha256:") and len(expected) == 71,
            "Artifact lacks exact SHA-256 metadata")
    target = path_at(root, relative)
    if target.exists():
        require(target.is_file() and not target.is_symlink(), "Artifact path is not a regular file")
        body = target.read_bytes()
    else:
        body = download(API + "/actions/artifacts/" + str(artifact["id"]) + "/zip",
                        MAX_ARCHIVE_BYTES)
    require(len(body) == artifact["size_in_bytes"], "Artifact ZIP size mismatch")
    require(sha256(body) == expected[7:], "Artifact ZIP digest mismatch")
    require(artifact.get("expired") is False, "Retained metadata says artifact expired")
    pending[relative] = body
    with zipfile.ZipFile(io.BytesIO(body)) as z:
        members = z.infolist()
        names = [m.filename for m in members]
        require(len(names) == len(set(names)), "Artifact has duplicate member names")
        require(sum(m.file_size for m in members) <= 80 * 1024 * 1024,
                "Artifact expanded size exceeds bound")
        out = {}
        for m in members:
            p = PurePosixPath(m.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in m.filename,
                    "Unsafe artifact member")
            require(not stat.S_ISLNK(m.external_attr >> 16), "Artifact contains a symlink")
            if m.is_dir():
                continue
            require(m.file_size <= MAX_MEMBER_BYTES, "Artifact member too large")
            out[m.filename] = z.read(m)
        return out


def successful_ci(record, required_steps):
    original_run, original_job = record["run"], record["job"]
    run_id, job_id = original_run["id"], original_job["id"]
    run = api("/actions/runs/" + str(run_id))
    job = api("/actions/jobs/" + str(job_id))
    for observed in (original_run, run):
        require(observed["id"] == run_id and observed["head_sha"] == original_run["head_sha"]
                and observed["status"] == "completed" and observed["conclusion"] == "success",
                "Required original workflow did not complete successfully")
    for observed in (original_job, job):
        require(observed["id"] == job_id and observed["run_id"] == run_id
                and observed["status"] == "completed" and observed["conclusion"] == "success",
                "Required original job did not complete successfully")
        steps = observed.get("steps", [])
        for name in required_steps:
            matches = [s for s in steps if s["name"] == name]
            require(len(matches) == 1 and matches[0]["conclusion"] == "success",
                    "Required original step did not pass: " + name)
    artifact = record["artifact"]
    require(artifact["workflow_run"]["id"] == run_id
            and artifact["workflow_run"]["head_sha"] == run["head_sha"],
            "Artifact metadata belongs to a different workflow source")
    return {
        "event": run["event"], "run_id": run_id, "job_id": job_id,
        "workflow_head_sha": run["head_sha"], "workflow_path": run["path"],
        "conclusion": run["conclusion"], "job_conclusion": job["conclusion"],
        "run_url": run["html_url"], "job_url": job.get("html_url") or (
            "https://github.com/" + REPOSITORY + "/actions/runs/" + str(run_id) + "/job/" + str(job_id)),
        "required_successful_steps": required_steps,
    }


def store_pending(root, pending):
    for relative, body in pending.items():
        p = path_at(root, relative)
        p.parent.mkdir(parents=True, exist_ok=True)
        temp = p.with_name(p.name + ".installing")
        require(not temp.exists(), "Unexpected installer temporary file already exists")
        temp.write_bytes(body)
        os.replace(temp, p)






SEED = json.loads("{\"schema\":1,\"target\":\"8653bd568362d4fd2a7a24b14aee5a7453086685\",\"previous\":\"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"previous_accepted_integration_commit\":\"61d7f1b1e657d84868b6e5222c34babeb4a20565\",\"expected\":{\"active_modules\":6821,\"registered_projects\":552,\"endpoint_entries\":12160,\"mathematical_inputs\":7075},\"expected_unique_endpoint_names\":11563,\"expected_input_fingerprint_sha256\":\"bb1097a36851d018f6a4a2d971ee746bd79b317ce4e5a7eabd89b3ff0319afb9\",\"original_executions\":[{\"id\":\"anchor\",\"run\":{\"id\":51588214357,\"head_sha\":\"3be05e13d0d9d598f280fc0322caf976154a897b\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-41ada-actual196-anchor-normal-form.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51588214357\",\"run_attempt\":1,\"created_at\":\"2026-12-24T12:47:54Z\",\"updated_at\":\"2026-12-24T12:51:32Z\"},\"job\":{\"id\":159446795624,\"run_id\":51588214357,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51588214357/job/159446795624\",\"head_sha\":\"3be05e13d0d9d598f280fc0322caf976154a897b\",\"started_at\":\"2026-12-24T12:48:01Z\",\"completed_at\":\"2026-12-24T12:51:31Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T12:48:02Z\",\"completed_at\":\"2026-12-24T12:48:03Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T12:48:03Z\",\"completed_at\":\"2026-12-24T12:48:38Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T12:48:38Z\",\"completed_at\":\"2026-12-24T12:48:38Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T12:48:38Z\",\"completed_at\":\"2026-12-24T12:49:28Z\"},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T12:49:28Z\",\"completed_at\":\"2026-12-24T12:50:01Z\"},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T12:50:01Z\",\"completed_at\":\"2026-12-24T12:50:03Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T12:50:03Z\",\"completed_at\":\"2026-12-24T12:50:18Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8,\"started_at\":\"2026-12-24T12:50:18Z\",\"completed_at\":\"2026-12-24T12:50:18Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T12:50:18Z\",\"completed_at\":\"2026-12-24T12:50:47Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T12:50:47Z\",\"completed_at\":\"2026-12-24T12:51:08Z\"},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T12:51:08Z\",\"completed_at\":\"2026-12-24T12:51:10Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T12:51:10Z\",\"completed_at\":\"2026-12-24T12:51:11Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T12:51:11Z\",\"completed_at\":\"2026-12-24T12:51:29Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":26,\"started_at\":\"2026-12-24T12:51:29Z\",\"completed_at\":\"2026-12-24T12:51:29Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":27,\"started_at\":\"2026-12-24T12:51:29Z\",\"completed_at\":\"2026-12-24T12:51:29Z\"}]},\"artifact\":{\"id\":17768497853,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2ODQ5Nzg1Mw==\",\"name\":\"actual196-anchor-normal-form-51588214357-1\",\"size_in_bytes\":405170,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17768497853\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17768497853/zip\",\"expired\":false,\"digest\":\"sha256:af9a041b4a64bc2c99216c582547c651dc964b0118f300880c9034e74189cd6e\",\"created_at\":\"2026-12-24T12:51:11Z\",\"updated_at\":\"2026-12-24T12:51:11Z\",\"expires_at\":\"2027-01-23T12:51:10Z\",\"workflow_run\":{\"id\":51588214357,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-actual196-anchor-normal-form\",\"head_sha\":\"3be05e13d0d9d598f280fc0322caf976154a897b\"}},\"report_path\":\"reports/research/Actual196AnchorNormalForm/verification.json\",\"report_blob\":\"12e4c9b7c38c63bfce3ca32b1b81dd5e11d1ba84\",\"report_sha256\":\"3ac0b8de5038f3e05bc0657a194b53b2aacb78eacfecd7b4fc2aa1848d5a7dce\",\"report_basename\":\"actual196-anchor-normal-form-verification.json\",\"log_basename\":\"actual196-anchor-normal-form-verification.log\",\"archive_path\":\"docs/audit/history/anchor_524d9a5_artifact.zip\",\"source_commit\":\"524d9a5e8aad6e0833e4af99c6529ac6e4119397\",\"base\":\"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"counts\":{\"selected_modules\":2,\"audited_projects\":1,\"endpoint_entries\":9,\"cached_replay_keys\":0,\"fresh_replays\":2},\"required_steps\":[\"Reconcile current main without changing verified source bytes\",\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\"],\"source_parents\":[\"3be05e13d0d9d598f280fc0322caf976154a897b\"],\"workflow_blob\":\"c596cdce4057893ffba0c9351e4bb49f303c6950\",\"workflow_head_to_source_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\"],\"workflow_preparation_kind\":\"documentation-only\"},{\"id\":\"anchor_n\",\"run\":{\"id\":51589751852,\"head_sha\":\"9872db3fc713060f5b1549c4fb42e86b4eab8dff\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-41ada-actual196-anchor-normal-form-n.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51589751852\",\"run_attempt\":1,\"created_at\":\"2026-12-24T12:57:37Z\",\"updated_at\":\"2026-12-24T13:01:09Z\"},\"job\":{\"id\":159451925084,\"run_id\":51589751852,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51589751852/job/159451925084\",\"head_sha\":\"9872db3fc713060f5b1549c4fb42e86b4eab8dff\",\"started_at\":\"2026-12-24T12:57:44Z\",\"completed_at\":\"2026-12-24T13:01:08Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T12:57:45Z\",\"completed_at\":\"2026-12-24T12:57:46Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T12:57:46Z\",\"completed_at\":\"2026-12-24T12:58:20Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T12:58:20Z\",\"completed_at\":\"2026-12-24T12:58:20Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T12:58:20Z\",\"completed_at\":\"2026-12-24T12:59:08Z\"},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T12:59:08Z\",\"completed_at\":\"2026-12-24T12:59:39Z\"},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T12:59:39Z\",\"completed_at\":\"2026-12-24T12:59:43Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T12:59:43Z\",\"completed_at\":\"2026-12-24T12:59:57Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8,\"started_at\":\"2026-12-24T12:59:57Z\",\"completed_at\":\"2026-12-24T12:59:57Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T12:59:57Z\",\"completed_at\":\"2026-12-24T13:00:28Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T13:00:28Z\",\"completed_at\":\"2026-12-24T13:00:49Z\"},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T13:00:49Z\",\"completed_at\":\"2026-12-24T13:00:50Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T13:00:50Z\",\"completed_at\":\"2026-12-24T13:00:51Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T13:00:51Z\",\"completed_at\":\"2026-12-24T13:01:06Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":26,\"started_at\":\"2026-12-24T13:01:06Z\",\"completed_at\":\"2026-12-24T13:01:07Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":27,\"started_at\":\"2026-12-24T13:01:07Z\",\"completed_at\":\"2026-12-24T13:01:07Z\"}]},\"artifact\":{\"id\":17768059808,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2ODA1OTgwOA==\",\"name\":\"actual196-anchor-normal-form-n-51589751852-1\",\"size_in_bytes\":434173,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17768059808\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17768059808/zip\",\"expired\":false,\"digest\":\"sha256:3365382a9610cf3a10dfcb0e32d5df8a5d5228844ddcf4ebd0a343267898698f\",\"created_at\":\"2026-12-24T13:00:51Z\",\"updated_at\":\"2026-12-24T13:00:51Z\",\"expires_at\":\"2027-01-23T13:00:50Z\",\"workflow_run\":{\"id\":51589751852,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-actual196-anchor-normal-form-n\",\"head_sha\":\"9872db3fc713060f5b1549c4fb42e86b4eab8dff\"}},\"report_path\":\"reports/research/Actual196AnchorNormalFormN/verification.json\",\"report_blob\":\"23ae9f7bc21285418af8c5beba377ba3ddc9f7e1\",\"report_sha256\":\"a95ee74614a68744b46dc43a1376fd4dce5ea1ca771c7bb5f76c16d931900585\",\"report_basename\":\"actual196-anchor-normal-form-n-verification.json\",\"log_basename\":\"actual196-anchor-normal-form-n-verification.log\",\"archive_path\":\"docs/audit/history/anchor_n_0af7510_artifact.zip\",\"source_commit\":\"0af751078dccc6a3f982c18cbfc60e50bb5aaac9\",\"base\":\"6cc00339b64099331f0b67f751a08ff6ade0cad3\",\"counts\":{\"selected_modules\":2,\"audited_projects\":1,\"endpoint_entries\":4,\"cached_replay_keys\":0,\"fresh_replays\":2},\"required_steps\":[\"Reconcile current main without changing verified source bytes\",\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\"],\"source_parents\":[\"9872db3fc713060f5b1549c4fb42e86b4eab8dff\"],\"workflow_blob\":\"1080607f057d3e806040517f1f0f88265e4b87a6\",\"workflow_preparation_kind\":\"documentation-only\",\"workflow_head_to_source_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\"]},{\"id\":\"closure\",\"run\":{\"id\":51589997540,\"head_sha\":\"3f521e74c51eb17d11105c58dd2c30259ad8df14\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-41ada-native-encoding-closure-completeness.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51589997540\",\"run_attempt\":1,\"created_at\":\"2026-12-24T12:59:14Z\",\"updated_at\":\"2026-12-24T13:02:35Z\"},\"job\":{\"id\":159452754823,\"run_id\":51589997540,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51589997540/job/159452754823\",\"head_sha\":\"3f521e74c51eb17d11105c58dd2c30259ad8df14\",\"started_at\":\"2026-12-24T12:59:20Z\",\"completed_at\":\"2026-12-24T13:02:31Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T12:59:21Z\",\"completed_at\":\"2026-12-24T12:59:22Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T12:59:22Z\",\"completed_at\":\"2026-12-24T13:00:07Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T13:00:07Z\",\"completed_at\":\"2026-12-24T13:00:07Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T13:00:07Z\",\"completed_at\":\"2026-12-24T13:00:54Z\"},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T13:00:54Z\",\"completed_at\":\"2026-12-24T13:01:21Z\"},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T13:01:21Z\",\"completed_at\":\"2026-12-24T13:01:23Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T13:01:23Z\",\"completed_at\":\"2026-12-24T13:01:34Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8,\"started_at\":\"2026-12-24T13:01:34Z\",\"completed_at\":\"2026-12-24T13:01:34Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T13:01:34Z\",\"completed_at\":\"2026-12-24T13:01:55Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T13:01:55Z\",\"completed_at\":\"2026-12-24T13:02:12Z\"},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T13:02:12Z\",\"completed_at\":\"2026-12-24T13:02:14Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T13:02:14Z\",\"completed_at\":\"2026-12-24T13:02:16Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T13:02:16Z\",\"completed_at\":\"2026-12-24T13:02:29Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":26,\"started_at\":\"2026-12-24T13:02:29Z\",\"completed_at\":\"2026-12-24T13:02:29Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":27,\"started_at\":\"2026-12-24T13:02:29Z\",\"completed_at\":\"2026-12-24T13:02:29Z\"}]},\"artifact\":{\"id\":17769846950,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2OTg0Njk1MA==\",\"name\":\"native-encoding-closure-completeness-51589997540-1\",\"size_in_bytes\":446053,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17769846950\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17769846950/zip\",\"expired\":false,\"digest\":\"sha256:162adff2d5722cc60cca6ba95ca72cc02c713337cdee3599d091566766e7d4f3\",\"created_at\":\"2026-12-24T13:02:15Z\",\"updated_at\":\"2026-12-24T13:02:15Z\",\"expires_at\":\"2027-01-23T13:02:14Z\",\"workflow_run\":{\"id\":51589997540,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-native-encoding-closure-completeness\",\"head_sha\":\"3f521e74c51eb17d11105c58dd2c30259ad8df14\"}},\"report_path\":\"reports/research/NativeEncodingClosureCompleteness/verification.json\",\"report_blob\":\"532e182c31180f07c7e41be8be1c2a51de27d7cb\",\"report_sha256\":\"7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608\",\"report_basename\":\"native-encoding-closure-completeness-verification.json\",\"log_basename\":\"native-encoding-closure-completeness-verification.log\",\"archive_path\":\"docs/audit/history/closure_d356bbc_artifact.zip\",\"source_commit\":\"d356bbcf959b6fa77126988e3ce13a51ec899ff8\",\"base\":\"6eb4bbd112b33720132e4c063fcc0eaa5addfddd\",\"counts\":{\"selected_modules\":2,\"audited_projects\":1,\"endpoint_entries\":9,\"cached_replay_keys\":0,\"fresh_replays\":2},\"required_steps\":[\"Reconcile current main without changing verified source bytes\",\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\"],\"source_parents\":[\"3f521e74c51eb17d11105c58dd2c30259ad8df14\",\"6eb4bbd112b33720132e4c063fcc0eaa5addfddd\"],\"workflow_blob\":\"da659d489310625d864ddc2e146f59f1d9f7296f\",\"workflow_preparation_kind\":\"merge-current-main\",\"workflow_head_to_source_paths\":[\".github/workflows/research-41ada-actual196-anchor-normal-form-n.yml\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean\",\"lean/registry.d/Actual196AnchorNormalFormN.json\",\"reports/research/Actual196AnchorNormalFormN/README.md\",\"reports/research/Actual196AnchorNormalFormN/canonical_publication_summary.json\",\"reports/research/Actual196AnchorNormalFormN/independent_source_review.json\",\"reports/research/Actual196AnchorNormalFormN/preparation_controls.json\",\"reports/research/Actual196AnchorNormalFormN/prior_bridge_readback.json\",\"reports/research/Actual196AnchorNormalFormN/prior_work_audit.json\",\"reports/research/Actual196AnchorNormalFormN/publication_manifest.json\",\"reports/research/Actual196AnchorNormalFormN/source_manifest.json\",\"reports/research/Actual196AnchorNormalFormN/verification.json\"],\"workflow_merge_added_inputs\":{\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean\":\"362566339201e751f6bab8c7be3d31d617d49462\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean\":\"4cb7e94ef5415b1111e3b83c04c03beabe4c0262\",\"lean/registry.d/Actual196AnchorNormalFormN.json\":\"eeea2741a9c36372deb3f2e231a8216c63316177\"},\"report_added_to_base\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClosedPaths.lean\":\"aba6fe97f74cb407ae843800c45d2f216d4bce30\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean\":\"36cad908a8f5b6ee299f81a8c52c4f7a2d1b574d\",\"lean/registry.d/NativeEncodingClosureCompleteness.json\":\"cec5e28cf8510ee20db0b826eccc8c154d6e3979\"}}],\"context_comparisons\":[{\"source_commit\":\"49e7e0d2da148c234d6db2b7d519724c59205193\",\"base_commit\":\"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"comparison_url\":\"https://github.com/taco-jpg/p196-algorithm/compare/49e7e0d2da148c234d6db2b7d519724c59205193...1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"49e7e0d2da148c234d6db2b7d519724c59205193\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196NativeSuffixCore/README.md\",\"reports/research/Actual196NativeSuffixCore/canonical_publication_summary.json\",\"reports/research/Actual196NativeSuffixCore/object_recovery_execution.json\",\"reports/research/Actual196NativeSuffixCore/verification.json\"]},{\"source_commit\":\"524d9a5e8aad6e0833e4af99c6529ac6e4119397\",\"base_commit\":\"6cc00339b64099331f0b67f751a08ff6ade0cad3\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/524d9a5e8aad6e0833e4af99c6529ac6e4119397...6cc00339b64099331f0b67f751a08ff6ade0cad3\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"524d9a5e8aad6e0833e4af99c6529ac6e4119397\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196AnchorNormalForm/README.md\",\"reports/research/Actual196AnchorNormalForm/canonical_publication_summary.json\",\"reports/research/Actual196AnchorNormalForm/verification.json\"]},{\"source_commit\":\"0af751078dccc6a3f982c18cbfc60e50bb5aaac9\",\"base_commit\":\"6eb4bbd112b33720132e4c063fcc0eaa5addfddd\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/0af751078dccc6a3f982c18cbfc60e50bb5aaac9...6eb4bbd112b33720132e4c063fcc0eaa5addfddd\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"0af751078dccc6a3f982c18cbfc60e50bb5aaac9\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196AnchorNormalFormN/README.md\",\"reports/research/Actual196AnchorNormalFormN/canonical_publication_summary.json\",\"reports/research/Actual196AnchorNormalFormN/verification.json\"]},{\"source_commit\":\"d356bbcf959b6fa77126988e3ce13a51ec899ff8\",\"base_commit\":\"8653bd568362d4fd2a7a24b14aee5a7453086685\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/d356bbcf959b6fa77126988e3ce13a51ec899ff8...8653bd568362d4fd2a7a24b14aee5a7453086685\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"d356bbcf959b6fa77126988e3ce13a51ec899ff8\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/NativeEncodingClosureCompleteness/README.md\",\"reports/research/NativeEncodingClosureCompleteness/canonical_publication_summary.json\",\"reports/research/NativeEncodingClosureCompleteness/verification.json\"]}],\"added_input_git_blob_sha1\":{\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalForm.lean\":\"0125a49076f1e1df65cafed0822e6c1c659daab7\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Relabeling.lean\":\"465caf3f6603165692061322f2dd55882bbb2899\",\"lean/registry.d/Actual196AnchorNormalForm.json\":\"86910bfea4ab3b0eb80a2cb7922329066dd5b234\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClosedPaths.lean\":\"aba6fe97f74cb407ae843800c45d2f216d4bce30\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean\":\"36cad908a8f5b6ee299f81a8c52c4f7a2d1b574d\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean\":\"362566339201e751f6bab8c7be3d31d617d49462\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean\":\"4cb7e94ef5415b1111e3b83c04c03beabe4c0262\",\"lean/registry.d/Actual196AnchorNormalFormN.json\":\"eeea2741a9c36372deb3f2e231a8216c63316177\",\"lean/registry.d/NativeEncodingClosureCompleteness.json\":\"cec5e28cf8510ee20db0b826eccc8c154d6e3979\"},\"exact_upstream_adapters\":{\"reports/research/Actual196PositiveSampleProvenance/publication_manifest.json\":\"7b2154f7d847320b440546fe8dd63d4aeb84c32e\",\"reports/research/Actual196PositiveSampleProvenance/schema-binding.json\":\"c649e7eda2ff7d3997535d425001ccc47fb6f8b2\",\"reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json\":\"eef76f55a467695bb171c72c833521e5bd44ba5b\",\"reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json\":\"f7a806414d8fd2790be313ce855c11d1fbe140f6\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json\":\"0edf07fedb109e64283782ba330472757a65f780\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json\":\"664d9463ebfa4063876989f49dc66daab61e62f9\",\"reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json\":\"5e3fe78cd0c678fb9bd4081b01e9081a0ee0169c\",\"research/checkpoints/4363-t240-fifth/verify-labelled21-manifest-bindings.py\":\"3accbdbc2d826ef73ed58b9cf619be029b70cb75\",\"research/checkpoints/4363-t240-fifth/verify-positive-manifest-binding.py\":\"a6c6747a9d0aedb94459aaa9cdff397f01b62cca\",\"reports/research/Actual196NativeSuffixCore/publication_manifest.json\":\"16f0ad70c731a032ef3e8cacca54b50dd5aa7c48\",\"reports/research/Actual196NativeSuffixCore/source_history/publication_manifest.json.before.txt\":\"f2f20642418742bb2484e40fe517cfc67236e886\",\"reports/research/Actual196NativeSuffixCore/source_history/source_manifest.json.before.txt\":\"970e8b87b713fe431d650fe709b81528d8c3a4c0\",\"reports/research/Actual196NativeSuffixCore/source_manifest.json\":\"06be8e23ef4bdaaba756c2f299bad48752d388a5\",\"reports/research/Actual196AnchorNormalForm/source_manifest.json\":\"cbf2310671e5d1a334d738931756f90445341122\",\"reports/research/Actual196AnchorNormalForm/publication_manifest.json\":\"722f73f2a6752f39fc441b6646dc0561c26a3dae\",\"reports/research/Actual196AnchorNormalFormN/source_manifest.json\":\"d1414612398950b531dbb910c9d6c50032dcc792\",\"reports/research/Actual196AnchorNormalFormN/publication_manifest.json\":\"37ab7c6756657583c790b81da9f0d6a831dca82a\",\"reports/research/NativeEncodingClosureCompleteness/source_manifest.json\":\"16ac091b57f0b90c6654915d5c4391f8bfa5f77d\",\"reports/research/NativeEncodingClosureCompleteness/publication_manifest.json\":\"cb637fcd9a1c70cbf6534c251c48076fb0de8950\"},\"historical_original_reports\":[{\"id\":\"anchor\",\"path\":\"reports/research/Actual196AnchorNormalForm/verification.json\",\"git_blob_sha1\":\"12e4c9b7c38c63bfce3ca32b1b81dd5e11d1ba84\",\"sha256\":\"3ac0b8de5038f3e05bc0657a194b53b2aacb78eacfecd7b4fc2aa1848d5a7dce\"},{\"id\":\"anchor_n\",\"path\":\"reports/research/Actual196AnchorNormalFormN/verification.json\",\"git_blob_sha1\":\"23ae9f7bc21285418af8c5beba377ba3ddc9f7e1\",\"sha256\":\"a95ee74614a68744b46dc43a1376fd4dce5ea1ca771c7bb5f76c16d931900585\"},{\"id\":\"closure\",\"path\":\"reports/research/NativeEncodingClosureCompleteness/verification.json\",\"git_blob_sha1\":\"532e182c31180f07c7e41be8be1c2a51de27d7cb\",\"sha256\":\"7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608\"}],\"no_new_lean_execution\":true}")

CONFIG_TESTS = "\nclass Pinned865ConfigurationTests(unittest.TestCase):\n    def test_three_pins_append_to_the_preserved_ten_execution_union(self):\n        self.assertGreaterEqual(len(checker.DEFAULT_EXTENSIONS), 12)\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[9:12], (\n            \"reports/research/Actual196AnchorNormalForm/verification.json\",\n            \"reports/research/Actual196AnchorNormalFormN/verification.json\",\n            \"reports/research/NativeEncodingClosureCompleteness/verification.json\"))\n        expected = {\"524d9a5e8aad6e0833e4af99c6529ac6e4119397\":[\"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"3ac0b8de5038f3e05bc0657a194b53b2aacb78eacfecd7b4fc2aa1848d5a7dce\"],\"0af751078dccc6a3f982c18cbfc60e50bb5aaac9\":[\"6cc00339b64099331f0b67f751a08ff6ade0cad3\",\"a95ee74614a68744b46dc43a1376fd4dce5ea1ca771c7bb5f76c16d931900585\"],\"d356bbcf959b6fa77126988e3ce13a51ec899ff8\":[\"6eb4bbd112b33720132e4c063fcc0eaa5addfddd\",\"7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608\"]}\n        for source, (base, raw_sha) in expected.items():\n            pin = checker.PINNED_METADATA_REPORTS[source]\n            self.assertEqual((pin[\"report_base\"], pin[\"report_sha256\"]), (base, raw_sha))\n            self.assertEqual(pin[\"patches\"], [\"PeriodicCapGluing\"])\n            self.assertNotEqual(pin[\"reported_inputs_fingerprint_sha256\"],\n                                pin[\"current_scoped_inputs_fingerprint_sha256\"])\n\n    def context_fixture(self):\n        source = \"d356bbcf959b6fa77126988e3ce13a51ec899ff8\"\n        base = \"8653bd568362d4fd2a7a24b14aee5a7453086685\"\n        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])\n        previous = {\"source_commit\": source} | {key: binding[key] for key in (\n            \"source_tree_sha256\", \"registry_sha256\", \"verification_script_sha256\",\n            \"verification_support_sha256\")}\n        return source, base, binding, previous\n\n    def test_new_publication_context_preserves_original_report_identity(self):\n        source, base, binding, previous = self.context_fixture()\n        result = checker.context_binding(previous, base)\n        self.assertEqual(result[\"kind\"], \"pinned-git-comparison\")\n        self.assertEqual((result[\"source_commit\"], result[\"base_commit\"]), (source, base))\n        self.assertEqual(result[\"registry_sha256\"],\n                         checker.PINNED_METADATA_REPORTS[source][\"reported_registry_sha256\"])\n\n    def test_new_context_cannot_hide_a_source_or_verifier_edit(self):\n        source, base, binding, previous = self.context_fixture()\n        binding[\"complete_changed_paths\"].append(\"lean/P196/Hidden.lean\")\n        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):\n            with self.assertRaisesRegex(checker.EvidenceError, \"mathematical or verification input\"):\n                checker.context_binding(previous, base)\n\n    def test_new_context_rejects_a_wrong_report_fingerprint(self):\n        source, base, binding, previous = self.context_fixture()\n        previous[\"registry_sha256\"] = \"0\" * 64\n        with self.assertRaisesRegex(checker.EvidenceError, \"context fingerprint mismatch\"):\n            checker.context_binding(previous, base)\n"

def git(*args, env=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, env=env)

def ensure_commit(commit):
    found = subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"],
                           cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if found.returncode:
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", commit],
                       cwd=ROOT, check=True)
    require(git("rev-parse", commit + "^{commit}").decode().strip() == commit,
            "Fetched commit identity differs")

def mapping(commit):
    result = {}
    for row in git("ls-tree", "-r", "-z", commit, "--", "lean").split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        path = path.decode()
        mode, kind, oid = meta.decode().split()
        if ".lake" not in PurePosixPath(path).parts and (
            path.endswith((".lean", ".json", ".toml")) or PurePosixPath(path).name == "lean-toolchain"):
            require(mode == "100644" and kind == "blob", "Unsupported mathematical input")
            result[path] = oid
    return result

def parents(commit):
    return [line.split()[1] for line in git("cat-file", "-p", commit).decode().split("\n\n", 1)[0].splitlines()
            if line.startswith("parent ")]

def additive_inputs(old, new, expected_additions):
    require(all(new.get(path) == oid for path, oid in old.items()),
            "An already accepted mathematical input changed or disappeared")
    added = {path: oid for path, oid in new.items() if path not in old}
    require(added == expected_additions, "Added mathematical inputs differ from exact reviewed intake")
    return added

def artifact_member(members, basename):
    matches = [path for path in members if PurePosixPath(path).name == basename]
    require(len(matches) == 1, "Artifact member is absent or ambiguous: " + basename)
    return matches[0], members[matches[0]]

def documentation_paths(paths):
    require(isinstance(paths, list) and len(paths) == len(set(paths)) and len(paths) < 300,
            "Documentation comparison is incomplete or contains duplicate paths")
    require(all(isinstance(path, str) and not PurePosixPath(path).is_absolute()
                and ".." not in PurePosixPath(path).parts
                and not path.startswith(("lean/", "tools/", ".github/")) for path in paths),
            "Documentation context changes a protected input")

def validate_context(context, report):
    source, base = context["source_commit"], context["base_commit"]
    require(report["source_commit"] == source, "Context uses a different report source")
    require(context["status"] == "ahead" and context["merge_base"] == source
            and context["ahead_by"] == context["total_commits"] == 1
            and context["behind_by"] == 0, "Unexpected publication comparison topology")
    documentation_paths(context["complete_changed_paths"])
    require(parents(base) == [source], "Publication is not the exact one-parent continuation")
    require(mapping(source) == mapping(base), "Publication context changed a mathematical input")
    changed = git("diff", "--name-only", source, base).decode().splitlines()
    require(sorted(changed) == sorted(context["complete_changed_paths"]),
            "Observed complete comparison differs from recorded paths")
    return {
        key: copy.deepcopy(value) for key, value in context.items()
        if key not in ("source_commit", "base_commit")
    } | {key: report[key] for key in (
        "source_tree_sha256", "registry_sha256", "verification_script_sha256", "verification_support_sha256")}

def exact_old_metadata():
    expected = {
        "lean_ci_verification.json": (
            "docs/audit/lean_ci_verification.json",
            "5693983bfb90cc8fa6bc268bc1b8736fe607b2f9ef42e9c28dde24a66fd3059c"),
        "lean_input_manifest.json": (
            "docs/audit/lean_input_manifest.json",
            "42104d1a0b104d334e889c77380c3cbbd6c4b5a74fea864402190c8b7b58db4b"),
        "composition_validation.json": (
            "docs/audit/current_composition_validation.json",
            "42ddcec59046ccaedbd4fa5d8ef0fe76c15c9c773a6c0534a96e28c4630325cb"),
    }
    result = {}
    for name, (path, digest) in expected.items():
        body = path_at(ROOT, path).read_bytes()
        require(sha256(body) == digest, "Accepted 1ee metadata changed: " + path)
        result[name] = body
    return result

class InstallerGuardTests(unittest.TestCase):
    def test_exact_addition(self):
        self.assertEqual(additive_inputs({"a": "1"}, {"a": "1", "b": "2"}, {"b": "2"}), {"b": "2"})
    def test_reject_changed_earlier_source(self):
        with self.assertRaisesRegex(ValueError, "already accepted"):
            additive_inputs({"a": "1"}, {"a": "3", "b": "2"}, {"b": "2"})
    def test_reject_missing_old_input(self):
        with self.assertRaisesRegex(ValueError, "already accepted"):
            additive_inputs({"a": "1"}, {"b": "2"}, {"b": "2"})
    def test_reject_unreviewed_added_global_input(self):
        with self.assertRaisesRegex(ValueError, "reviewed intake"):
            additive_inputs({"a": "1"}, {"a": "1", "b": "2", "lean/extra.json": "3"}, {"b": "2"})
    def test_reject_wrong_added_blob(self):
        with self.assertRaisesRegex(ValueError, "reviewed intake"):
            additive_inputs({"a": "1"}, {"a": "1", "b": "9"}, {"b": "2"})
    def test_reject_ambiguous_report_member(self):
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            artifact_member({"a/report.json": b"1", "b/report.json": b"1"}, "report.json")
    def test_reject_protected_context_path(self):
        for path in ("lean/P196/Old.lean", "tools/verify.py", ".github/workflows/verify.yml"):
            with self.assertRaisesRegex(ValueError, "protected"):
                documentation_paths([path])
    def test_accept_safe_documentation_comparison(self):
        documentation_paths(["docs/FILE_INDEX.md", "reports/research/Test/verification.json"])

def main():
    guardlog = io.StringIO()
    guard = unittest.TextTestRunner(stream=guardlog, verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(InstallerGuardTests))
    require(guard.wasSuccessful() and guard.testsRun == 8, "Installer rejection guards failed")
    (BASE / "installer-guard-tests.log").write_text(guardlog.getvalue())
    require(os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN"),
            "A read-only Actions token is required to recheck original run/job/artifact identity")
    old_raw = exact_old_metadata()
    old_receipt = json.loads(old_raw["lean_ci_verification.json"])
    old_manifest = json.loads(old_raw["lean_input_manifest.json"])
    old_summary = json.loads(old_raw["composition_validation.json"])
    require(old_receipt["status"] == old_manifest["status"] == old_summary["status"] == "passed",
            "Previous complete coverage was not accepted")
    require(old_receipt["audited_commit"] == SEED["previous"], "Wrong previous accepted snapshot")
    checker = ROOT / "tools/check_composed_evidence.py"
    testfile = ROOT / "tools/test_check_composed_evidence.py"
    old_code, old_tests = checker.read_bytes(), testfile.read_bytes()
    require(sha256(old_code) == "15939f5518c05996294e786d2a33a4997da925644bd018a12eaf4b96903b4f46",
            "Accepted 1ee checker differs")
    require(sha256(old_tests) == "5950e7a0fa89b3590de80004f43dd0a0e5fa62fc002c40101c0df318bec93518",
            "Accepted 1ee regression source differs")
    sys.path.insert(0, str(ROOT / "tools"))
    import check_composed_evidence as e
    commits = {SEED["target"], SEED["previous"]}
    for record in SEED["original_executions"]:
        commits.update((record["source_commit"], record["base"], record["run"]["head_sha"]))
    for context in SEED["context_comparisons"]:
        commits.update((context["source_commit"], context["base_commit"]))
    for commit in sorted(commits):
        ensure_commit(commit)
    snap = e.snapshot(ROOT)
    current, upstream = snap["input_git_blob_sha1"], mapping(SEED["target"])
    require(len(current) == SEED["expected"]["mathematical_inputs"] and set(current) == set(upstream),
            "Current input universe is not exact 865")
    added = additive_inputs(old_manifest["input_git_blob_sha1"], current,
                            SEED["added_input_git_blob_sha1"])
    periodic = e.PINNED_REGISTRY_SCOPE_EDITS["PeriodicCapGluing"]
    require({p for p in current if current[p] != upstream[p]} == {periodic["path"]},
            "Current source context differs outside the already approved Periodic scope prose")
    require(current[periodic["path"]] == periodic["current_blob"]
            and upstream[periodic["path"]] == periodic["original_blob"],
            "Periodic registry is not the exact approved old/current pair")
    require(len(snap["source_modules_sha256"]) == SEED["expected"]["active_modules"]
            and len(snap["registry"]["projects"]) == SEED["expected"]["registered_projects"]
            and sum(len(p["endpoints"]) for p in snap["registry"]["projects"].values())
                == SEED["expected"]["endpoint_entries"], "Final module/registry/endpoint scope differs")
    adapters = {}
    for path, oid in SEED["exact_upstream_adapters"].items():
        data = path_at(ROOT, path).read_bytes()
        require(git_blob(data) == oid, "Upstream exact schema adapter was altered: " + path)
        adapters[path] = {"git_blob_sha1": oid, "sha256": sha256(data), "bytes": len(data)}
    original_reports = {}
    for row in SEED["historical_original_reports"]:
        data = path_at(ROOT, row["path"]).read_bytes()
        require(git_blob(data) == row["git_blob_sha1"] and sha256(data) == row["sha256"],
                "An original research report was changed")
        original_reports[row["id"]] = json.loads(data)
    pending, pins, reports, executions, observations = {}, {}, [], [], []
    for record in SEED["original_executions"]:
        ci = successful_ci(record, record["required_steps"])
        artifact = record["artifact"]
        now = api("/actions/artifacts/" + str(artifact["id"]))
        for field in ("id", "name", "size_in_bytes", "digest"):
            require(now[field] == artifact[field], "Original artifact metadata changed: " + field)
        require(not now["expired"] and now["workflow_run"]["id"] == record["run"]["id"]
                and now["workflow_run"]["head_sha"] == record["run"]["head_sha"],
                "Original artifact expiration/source binding differs")
        members = bound_archive(ROOT, artifact, record["archive_path"], pending)
        report_member, raw = artifact_member(members, record["report_basename"])
        log_member, log = artifact_member(members, record["log_basename"])
        require(sha256(raw) == record["report_sha256"] and git_blob(raw) == record["report_blob"],
                "Exact original report identity differs")
        require(path_at(ROOT, record["report_path"]).read_bytes() == raw,
                "Canonical report path differs from original artifact")
        report = json.loads(raw)
        e.validate_phases(report, record["id"])
        require(report["mode"] == "changed" and report["source_commit"] == record["source_commit"]
                and report["base"] == record["base"], "Original report source/base/mode differs")
        require(parents(report["source_commit"]) == record["source_parents"],
                "Original verifier checkout parents differ")
        workflow_path = ci["workflow_path"]
        workflow_source = git("show", report["source_commit"] + ":" + workflow_path)
        workflow_head = git("show", ci["workflow_head_sha"] + ":" + workflow_path)
        require(workflow_source == workflow_head and git_blob(workflow_source) == record["workflow_blob"],
                "Original workflow bytes differ from the exact reviewed controller")
        if ci["workflow_head_sha"] != report["source_commit"]:
            kind = record["workflow_preparation_kind"]
            if kind == "documentation-only":
                require(record["id"] in ("anchor", "anchor_n")
                        and record["source_parents"] == [ci["workflow_head_sha"]],
                        "Workflow source is not the exact one-parent preparation")
                documentation_paths(record["workflow_head_to_source_paths"])
                require(mapping(ci["workflow_head_sha"]) == mapping(report["source_commit"]),
                        "Documentation-only preparation changed mathematical inputs")
            elif kind == "merge-current-main":
                require(record["id"] == "closure"
                        and record["source_parents"] == [ci["workflow_head_sha"], report["base"]],
                        "Workflow source is not the exact recorded main reconciliation")
                additive_inputs(mapping(ci["workflow_head_sha"]), mapping(report["source_commit"]),
                                record["workflow_merge_added_inputs"])
                additive_inputs(mapping(report["base"]), mapping(report["source_commit"]),
                                record["report_added_to_base"])
            else:
                raise ValueError("Unsupported workflow source preparation")
            changed = git("diff", "--name-only", ci["workflow_head_sha"],
                          report["source_commit"]).decode().splitlines()
            require(sorted(changed) == sorted(record["workflow_head_to_source_paths"]),
                    "Workflow preparation changed unrecorded paths")
        counts, replay = record["counts"], report["phases"]["kernel_replay"]
        require(len(report["requested_build_modules"]) == counts["selected_modules"]
                and len(report["requested_audit_projects"]) == counts["audited_projects"]
                and report["phases"]["axioms"]["endpoint_entries_checked"] == counts["endpoint_entries"]
                and replay["accepted_unchanged_count"] == counts["cached_replay_keys"]
                and replay["requested_replay_count"] == counts["fresh_replays"],
                "Original build/replay/endpoint scope differs")
        marker = "ALL CHECKS PASSED (changed files only, against " + report["base"] + ")"
        require(marker in log.decode().splitlines(), "Exact original completion marker is absent")
        original = mapping(report["source_commit"])
        require(set(original) <= set(current), "Intermediate input map contains a missing current input")
        scoped_current = {p: current[p] for p in original}
        require({p for p in original if original[p] != scoped_current[p]} == {periodic["path"]}
                and original[periodic["path"]] == periodic["original_blob"],
                "Original report context changes more than the exact approved scope prose")
        names = {name for name, origin in snap["origins"].items() if origin in original}
        scoped_registry = copy.deepcopy(snap["registry"])
        scoped_registry["projects"] = {name: value for name, value in scoped_registry["projects"].items()
                                       if name in names}
        require(len(names) == report["registered_projects"], "Intermediate group universe differs")
        require(set(report["source_modules_sha256"]) ==
                {e.module_name(path) for path in original if e.is_module_input(path)}
                and all(snap["source_modules_sha256"].get(name) == digest
                        for name, digest in report["source_modules_sha256"].items()),
                "Intermediate source hashes do not equal the current source bytes")
        original_registry = copy.deepcopy(scoped_registry)
        original_registry["projects"]["PeriodicCapGluing"]["scope"] = periodic["original_scope"]
        require(sha256(json.dumps(original_registry, sort_keys=True).encode()) == report["registry_sha256"],
                "Original merged registry cannot be reconstructed exactly")
        pins[report["source_commit"]] = {
            "report_sha256": sha256(raw), "report_base": report["base"],
            "reported_registry_sha256": report["registry_sha256"],
            "reported_source_tree_sha256": report["source_tree_sha256"],
            "current_scoped_registry_sha256": sha256(json.dumps(scoped_registry, sort_keys=True).encode()),
            "reported_inputs_fingerprint_sha256": e.fingerprint(original),
            "current_scoped_inputs_fingerprint_sha256": e.fingerprint(scoped_current),
            "lean_tree": git("rev-parse", report["source_commit"] + ":lean").decode().strip(),
            "patches": ["PeriodicCapGluing"],
        }
        original_report = original_reports[record["id"]]
        require(replay["accepted_module_keys"] ==
                    original_report["phases"]["kernel_replay"]["accepted_module_keys"]
                and all(report["source_modules_sha256"][name] ==
                        original_report["source_modules_sha256"][name]
                        for name in replay["accepted_module_keys"]),
                "Latest receipt does not retain the exact original module sources/keys")
        for tool in ("verify.py", "lean_source.py"):
            require(git("show", report["source_commit"] + ":tools/" + tool) ==
                    (ROOT / "tools" / tool).read_bytes(), "Canonical source tool changed: " + tool)
        ci.update(mode="changed", source_commit=report["source_commit"], base=report["base"],
                  verifier_step_conclusion="success", binder_step_conclusion="success",
                  completed_verification_at_utc=report["updated_at_utc"])
        executions.append({
            "id": record["id"], "ci": ci,
            "report": {"path": record["report_path"], "sha256": sha256(raw)},
            "artifact": {
                "id": artifact["id"], "name": artifact["name"], "path": record["archive_path"],
                "sha256": artifact["digest"][7:], "size_bytes": artifact["size_in_bytes"],
                "report_member": report_member, "log_member": log_member, "log_sha256": sha256(log),
                "completion_marker": marker, "completion_marker_found": True,
                "member_sha256": {name: sha256(data) for name, data in sorted(members.items())},
            },
            "counts": counts,
            "identity": {key: report[key] for key in (
                "source_tree_sha256", "registry_sha256",
                "verification_script_sha256", "verification_support_sha256")},
        })
        observations.append(record | {
            "API_status_refreshed_by_installer": True, "original_artifact_SHA256_checked": True,
            "actual_report_member": report_member, "actual_log_member": log_member,
        })
        reports.append(report)
    require(mapping(reports[-1]["source_commit"]) == upstream,
            "Final report does not bind every 865 mathematical input")
    prior_report = json.loads(path_at(ROOT, e.DEFAULT_EXTENSIONS[-1]).read_bytes())
    context_reports = [prior_report] + reports
    contexts = {}
    for context, report in zip(SEED["context_comparisons"], context_reports):
        contexts[(context["source_commit"], context["base_commit"])] = validate_context(context, report)
    code = old_code.decode()
    parsed = ast.parse(code)
    defaults = [node for node in parsed.body if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "DEFAULT_EXTENSIONS" for t in node.targets)]
    require(len(defaults) == 1, "Ambiguous checker defaults declaration")
    node = defaults[0]
    old_paths = ast.literal_eval(node.value)
    require(len(old_paths) == 9 and tuple(old_paths) == e.DEFAULT_EXTENSIONS,
            "Accepted 1ee ordered scopes differ")
    new_paths = tuple(old_paths) + tuple(record["report_path"] for record in SEED["original_executions"])
    lines = code.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno] = [
        "DEFAULT_EXTENSIONS = " + pprint.pformat(new_paths, width=100) + "\n"]
    code = "".join(lines)
    insert = "\n# Exact 865 retained gates; no verifier or acceptance-rule change.\n"
    insert += "PINNED_METADATA_REPORTS.update(" + pprint.pformat(pins, sort_dicts=True, width=100) + ")\n"
    for pair, binding in contexts.items():
        insert += "CONTEXT_BINDINGS[" + repr(pair) + "] = " + pprint.pformat(binding, sort_dicts=True, width=100) + "\n"
    require(code.count("\ndef main(argv=None):") == 1, "Ambiguous checker insertion point")
    code = code.replace("\ndef main(argv=None):", insert + "\ndef main(argv=None):", 1)
    before_functions = [ast.dump(n) for n in parsed.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    after_functions = [ast.dump(n) for n in ast.parse(code).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    require(before_functions == after_functions, "Checker acceptance logic was changed")
    checker.write_text(code)
    tests = old_tests.decode()
    require(tests.count('\nif __name__ == "__main__":') == 1, "Ambiguous focused-test insertion point")
    tests = tests.replace('\nif __name__ == "__main__":',
                          "\n" + CONFIG_TESTS + '\nif __name__ == "__main__":', 1)
    compile(tests, str(testfile), "exec")
    testfile.write_text(tests)
    regression = BASE / "865-regression.log"
    with regression.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover",
                               "-s", "tools", "-p", "test_check_composed_evidence.py"],
                              cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    expected_tests = 78
    require(done.returncode == 0 and ("Ran " + str(expected_tests) + " tests").encode() in regression.read_bytes()
            and re.search(rb"(?:^|\n)OK\s*$", regression.read_bytes()), "Focused 865 regression gate failed")
    summary_path = BASE / "865-composition.json"
    with summary_path.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "tools/check_composed_evidence.py", "--include-inputs"],
                              cwd=ROOT, stdout=out)
    require(done.returncode == 0, "Strict current ordered composition failed")
    summary_raw = summary_path.read_bytes()
    summary = json.loads(summary_raw)
    require(summary["status"] == "passed" and summary["mode"] == "composed" and not summary["errors"],
            "Strict composition was not accepted")
    for key, value in SEED["expected"].items():
        require(summary["coverage"][key] == value, "Strict coverage count differs: " + key)
    require(len({name for project in snap["registry"]["projects"].values()
                 for name in project["endpoints"]}) == SEED["expected_unique_endpoint_names"],
            "Distinct endpoint name count differs")
    require(summary["identity"]["input_fingerprint_sha256"] ==
            SEED["expected_input_fingerprint_sha256"], "Exact final input fingerprint differs")
    require(summary["input_git_blob_sha1"] == current and len(summary["extensions"]) == 12,
            "Strict composition input/ordered-cohort universe differs")
    for result, execution in zip(summary["extensions"][-3:], executions):
        execution["composition_context"] = result

    history_path = "docs/audit/history/composed_active_1ee8e0c.tar.gz"
    compressed = io.BytesIO()
    with gzip.GzipFile(fileobj=compressed, mode="wb", mtime=0, filename="") as gz:
        with tarfile.open(fileobj=gz, mode="w") as archive:
            for name, raw in sorted(old_raw.items()):
                info = tarfile.TarInfo(name)
                info.size, info.mode, info.mtime = len(raw), 0o644, 0
                archive.addfile(info, io.BytesIO(raw))
    history_raw = compressed.getvalue()
    history_target = ROOT / history_path
    require(not history_target.exists() or history_target.read_bytes() == history_raw,
            "Existing 1ee history has different original bytes")
    pending[history_path] = history_raw
    index = BASE / "proof-index-865"
    require(not index.exists(), "Unexpected proof-only temporary index")
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree", SEED["target"], env=env)
    oid = git("hash-object", "-w", periodic["path"]).decode().strip()
    require(oid == periodic["current_blob"], "Current corrected registry Git identity differs")
    git("update-index", "--cacheinfo", "100644," + oid + "," + periodic["path"], env=env)
    tree = git("write-tree", env=env).decode().strip()
    lean_tree = git("rev-parse", tree + ":lean").decode().strip()
    context_path = "docs/audit/registry_metadata_context_8653bd5.json"
    context = {
        "schema": 2, "status": "passed",
        "kind": "exact-approved-subset-and-source-base-bindings",
        "report_pins": pins,
        "publication_contexts": [
            {"source_commit": pair[0], "base_commit": pair[1], **binding}
            for pair, binding in contexts.items()],
        "original_reports_modified": False, "no_new_lean_execution": True,
        "upstream_schema_adapters_preserved": adapters,
    }
    pending[context_path] = encode(context)
    records_path = "docs/audit/history/retained_865_workflow_records.json"
    pending[records_path] = encode({
        "schema": 1, "executions": observations, "context": context,
        "no_new_lean_execution": True,
        "original_research_reports_preserved": SEED["historical_original_reports"],
    })
    summary_repo = "docs/audit/current_composition_validation.json"
    pending[summary_repo] = summary_raw
    tests_repo = "docs/audit/history/865_composition_regression.log"
    guards_repo = "docs/audit/history/865_installer_guard_tests.log"
    pending[tests_repo] = regression.read_bytes()
    pending[guards_repo] = guardlog.getvalue().encode()
    helper_bytes, test_bytes = checker.read_bytes(), testfile.read_bytes()
    validation = {
        "status": "passed", "scope": "Retained original execution, exact input identity and regression checks only",
        "strict_command": "python3 -B tools/check_composed_evidence.py --include-inputs",
        "strict_summary_path": summary_repo, "strict_summary_sha256": sha256(summary_raw),
        "checker_sha256": sha256(helper_bytes), "checker_git_blob_sha1": git_blob(helper_bytes),
        "focused_tests": expected_tests, "tests_path": tests_repo,
        "tests_sha256": sha256(pending[tests_repo]), "test_code_sha256": sha256(test_bytes),
        "installer_rejection_tests": guard.testsRun, "installer_test_log": guards_repo,
        "installer_test_log_sha256": sha256(pending[guards_repo]),
        "performed_lean_compilation": False, "performed_kernel_replay": False,
        "single_full_ci_run_claimed": False,
        "generation_workflow_run_id": os.environ.get("GITHUB_RUN_ID"),
        "generation_workflow_head": os.environ.get("GITHUB_SHA"),
        "generation_workflow_conclusion_at_generation":
            "not claimed; proof acceptance derives from retained original successful gates",
    }
    manifest = copy.deepcopy(old_manifest)
    manifest.update(
        baseline_commit=SEED["target"], upstream_main_commit=SEED["target"],
        input_count=len(current), input_git_blob_sha1=current,
        inputs_fingerprint_sha256=summary["identity"]["input_fingerprint_sha256"],
        current_composed_lean_git_tree=lean_tree,
        latest_reported_lean_git_tree=pins[reports[-1]["source_commit"]]["lean_tree"],
        verified_source_commits=old_manifest["verified_source_commits"] + [r["source_commit"] for r in reports],
        verified_ci_runs=old_manifest["verified_ci_runs"] + [r["run"]["id"] for r in SEED["original_executions"]],
        identity_and_composition_validation=validation)
    manifest_raw = encode(manifest)
    cov = summary["coverage"]
    receipt = copy.deepcopy(old_receipt)
    receipt.update(
        audited_commit=SEED["target"], upstream_main_commit=SEED["target"], claim=summary["claim"],
        extensions=old_receipt["extensions"] + executions, coverage=cov,
        counts={
            "active_lean_modules": cov["active_modules"], "registered_projects": cov["registered_projects"],
            "endpoint_entries": cov["endpoint_entries"],
            "unique_endpoint_names": len({name for p in snap["registry"]["projects"].values()
                                          for name in p["endpoints"]}),
            "mathematical_inputs": cov["mathematical_inputs"],
            "baseline_modules": cov["unchanged_baseline_modules"], "added_modules": len(cov["new_modules"]),
            "extension_selected_module_union": cov["checked_extension_modules"],
            "baseline_only_projects": cov["baseline_only_projects"],
            "baseline_only_endpoint_entries": cov["baseline_only_endpoint_entries"],
            "changed_or_new_projects": cov["extension_audited_projects"],
            "changed_or_new_endpoint_entries": cov["extension_audited_endpoint_entries"],
        })
    receipt["ci"]["source_runs"] = manifest["verified_ci_runs"]
    receipt["ci"]["explanation"] = (
        "Thirteen original successful canonical executions cover one full baseline and twelve exact changed-mode "
        "scopes. This retained-evidence validation performed no Lean build or kernel replay.")
    receipt["identity"] = {
        **summary["identity"], "input_manifest": "lean_input_manifest.json",
        "input_manifest_sha256": sha256(manifest_raw), "current_composed_lean_git_tree": lean_tree,
        "latest_reported_lean_git_tree": pins[reports[-1]["source_commit"]]["lean_tree"],
        "single_verified_checkout_matches_all_current_inputs": False,
        "composed_coverage_matches_current_inputs": True, "registry_metadata_context": context_path,
    }
    receipt["composition_validation"] = {
        "path": summary_repo, "sha256": sha256(summary_raw), "mode": "composed", "status": "passed"}
    receipt["identity_and_composition_validation"] = validation
    receipt["history"]["previous_1ee_composition"] = {
        "path": history_path, "sha256": sha256(history_raw), "members": sorted(old_raw),
        "counts": old_receipt["counts"], "receipt_sha256": sha256(old_raw["lean_ci_verification.json"]),
        "manifest_sha256": sha256(old_raw["lean_input_manifest.json"]),
        "source_commit": SEED["previous"], "original_member_bytes_exact": True,
    }
    receipt["retained_865_workflow_records"] = {
        "path": records_path, "sha256": sha256(pending[records_path])}
    receipt["limits"] = summary["limits"] + [
        "Current 6821-module coverage is the union of a 6578-module full baseline and twelve original changed-mode scopes; no single full 6821-module execution is asserted.",
        "The three newest original gates each selected two modules with two fresh kernel replays and zero cached acceptances: Actual196AnchorNormalForm audited nine entries, Actual196AnchorNormalFormN four, and NativeEncodingClosureCompleteness nine.",
        "The newest reports already contain corrected ScalarPairing prose. Their only approved old/current metadata difference is the exact PeriodicCapGluing scope string; raw reports and both input fingerprints remain separately bound.",
        "All preceding accepted receipts and original successful, failed, source-reconstruction and publication attempts remain preserved; metadata validation does not rerun those proofs.",
        "Upstream current and historical source-manifest schema adapters remain exact and intact.",
        "Final organization audit and main publication remain separate gates; neither is claimed by this proof-evidence receipt.",
    ]
    intake_path = "docs/audit/865_proof_intake.json"
    pending[intake_path] = encode({
        "schema": 1, "status": "passed", "previous_accepted_snapshot": SEED["previous"],
        "current_snapshot": SEED["target"], "counts": receipt["counts"],
        "all_previous_mathematical_inputs_unchanged": True, "added_inputs": added,
        "new_modules": sorted(set(reports[-1]["source_modules_sha256"])
                              - set(prior_report["source_modules_sha256"])),
        "source_base_contexts": context["publication_contexts"],
        "original_successful_execution_records": records_path,
        "upstream_schema_adapters_preserved": adapters,
        "core_verifier_modified": False, "acceptance_logic_modified": False,
        "performed_lean_compilation": False, "performed_kernel_replay": False,
    })
    pending["docs/audit/lean_input_manifest.json"] = manifest_raw
    pending["docs/audit/lean_ci_verification.json"] = encode(receipt)
    pending["tools/check_composed_evidence.py"] = helper_bytes
    pending["tools/test_check_composed_evidence.py"] = test_bytes
    store_pending(ROOT, pending)
    identity_log = BASE / "current-input-identity.log"
    with identity_log.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "tools/check_lean_evidence.py"],
                              cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    require(done.returncode == 0, "Final current input identity check failed")
    result = {
        "schema": 1, "status": "passed", "source_commit": SEED["target"],
        "counts": receipt["counts"], "identity": receipt["identity"],
        "no_new_lean_execution": True, "single_full_ci_run_claimed": False,
        "identity_log_sha256": sha256(identity_log.read_bytes()),
        "written_files": {p: {"bytes": len(b), "sha256": sha256(b), "git_blob_sha1": git_blob(b)}
                          for p, b in sorted(pending.items())},
    }
    (BASE / "finalization-result.json").write_bytes(encode(result))
    print("CURRENT_865_EVIDENCE_READY " + json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
