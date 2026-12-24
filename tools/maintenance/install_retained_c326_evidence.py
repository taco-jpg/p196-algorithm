#!/usr/bin/env python3
"""Bind retained Query/Fifth canonical gates to exact c326 inputs; no Lean invocation."""
import argparse,ast,copy,gzip,hashlib,io,json,os,pprint,re,stat,subprocess,sys,tarfile,unittest,urllib.request,urllib.parse,zipfile
from pathlib import Path,PurePosixPath
REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
MAX_ARCHIVE_BYTES=12*1024*1024
MAX_MEMBER_BYTES=24*1024*1024
ROOT=Path(os.environ.get("P196_EVIDENCE_ROOT",os.environ.get("GITHUB_WORKSPACE",Path.cwd()))).resolve()
BASE=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"p196-active-c326-finalize"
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






SEED = json.loads("{\"schema\":1,\"target\":\"c326b93216cd8674fe71f18b1da9e65af77b9a14\",\"previous\":\"ebecf62e083034c8faae625e69c190530974ed38\",\"expected\":{\"active_modules\":6809,\"registered_projects\":546,\"endpoint_entries\":12123,\"mathematical_inputs\":7057},\"original_executions\":[{\"id\":\"query\",\"run\":{\"id\":51575631245,\"head_sha\":\"36bf577f330cf14c3d08ff3c59faae338448bf27\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-41ada-actual196-query-assignments.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51575631245\",\"run_attempt\":1,\"created_at\":\"2026-12-24T11:29:35Z\",\"updated_at\":\"2026-12-24T11:32:56Z\"},\"job\":{\"id\":159404841089,\"run_id\":51575631245,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51575631245/job/159404841089\",\"head_sha\":\"36bf577f330cf14c3d08ff3c59faae338448bf27\",\"started_at\":\"2026-12-24T11:29:42Z\",\"completed_at\":\"2026-12-24T11:32:55Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T11:29:42Z\",\"completed_at\":\"2026-12-24T11:29:43Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T11:29:43Z\",\"completed_at\":\"2026-12-24T11:30:09Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T11:30:09Z\",\"completed_at\":\"2026-12-24T11:30:09Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T11:30:09Z\",\"completed_at\":\"2026-12-24T11:30:56Z\"},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T11:30:56Z\",\"completed_at\":\"2026-12-24T11:31:28Z\"},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T11:31:28Z\",\"completed_at\":\"2026-12-24T11:31:31Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T11:31:31Z\",\"completed_at\":\"2026-12-24T11:31:44Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8,\"started_at\":\"2026-12-24T11:31:44Z\",\"completed_at\":\"2026-12-24T11:31:44Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T11:31:44Z\",\"completed_at\":\"2026-12-24T11:32:13Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T11:32:13Z\",\"completed_at\":\"2026-12-24T11:32:35Z\"},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T11:32:35Z\",\"completed_at\":\"2026-12-24T11:32:36Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T11:32:36Z\",\"completed_at\":\"2026-12-24T11:32:37Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T11:32:37Z\",\"completed_at\":\"2026-12-24T11:32:54Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":26,\"started_at\":\"2026-12-24T11:32:54Z\",\"completed_at\":\"2026-12-24T11:32:54Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":27,\"started_at\":\"2026-12-24T11:32:54Z\",\"completed_at\":\"2026-12-24T11:32:54Z\"}]},\"artifact\":{\"id\":17764058311,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2NDA1ODMxMQ==\",\"name\":\"actual196-query-assignments-51575631245-1\",\"size_in_bytes\":298746,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17764058311\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17764058311/zip\",\"expired\":false,\"digest\":\"sha256:e16613c1b2278623b215ade89248ed70d544788cc8403cd8df2ef4ee0b09cdff\",\"created_at\":\"2026-12-24T11:32:37Z\",\"updated_at\":\"2026-12-24T11:32:37Z\",\"expires_at\":\"2027-01-23T11:32:37Z\",\"workflow_run\":{\"id\":51575631245,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-actual196-query-assignments\",\"head_sha\":\"36bf577f330cf14c3d08ff3c59faae338448bf27\"}},\"report_path\":\"reports/research/Actual196TwentyOneQueryAssignments/verification.json\",\"report_blob\":\"ecc0e6bb89a80bf7c88eedec246ceb1549b6f379\",\"report_sha256\":\"aaa25be064f040ec5c86c43590b2fec99849e8cc0566bbab519e36670eb2caac\",\"report_basename\":\"actual196-query-assignments-verification.json\",\"log_basename\":\"actual196-query-assignments-verification.log\",\"archive_path\":\"docs/audit/history/query_a23f5ff_artifact.zip\",\"source_commit\":\"a23f5ff58fbda569e4dc5c62351070636348fee9\",\"base\":\"ebecf62e083034c8faae625e69c190530974ed38\",\"counts\":{\"selected_modules\":2,\"audited_projects\":1,\"endpoint_entries\":8,\"cached_replay_keys\":0,\"fresh_replays\":2},\"required_steps\":[\"Reconcile current main without changing verified source bytes\",\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\"],\"source_parents\":[\"36bf577f330cf14c3d08ff3c59faae338448bf27\",\"ebecf62e083034c8faae625e69c190530974ed38\"]},{\"id\":\"fifth\",\"run\":{\"id\":51579468855,\"head_sha\":\"631bb87d82940cb2db5496fb870db0f3d8a76182\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-4363-t240-fifth-domains.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51579468855\",\"run_attempt\":1,\"created_at\":\"2026-12-24T11:53:40Z\",\"updated_at\":\"2026-12-24T11:56:18Z\"},\"job\":{\"id\":159417634576,\"run_id\":51579468855,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51579468855/job/159417634576\",\"head_sha\":\"631bb87d82940cb2db5496fb870db0f3d8a76182\",\"started_at\":\"2026-12-24T11:53:47Z\",\"completed_at\":\"2026-12-24T11:56:17Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T11:53:47Z\",\"completed_at\":\"2026-12-24T11:53:48Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T11:53:48Z\",\"completed_at\":\"2026-12-24T11:54:11Z\"},{\"name\":\"Validate exact positive-sample manifest schema binding\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T11:54:11Z\",\"completed_at\":\"2026-12-24T11:54:11Z\"},{\"name\":\"Validate current and failed historical labelled21 manifest bindings\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T11:54:11Z\",\"completed_at\":\"2026-12-24T11:54:11Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T11:54:11Z\",\"completed_at\":\"2026-12-24T11:54:12Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T11:54:12Z\",\"completed_at\":\"2026-12-24T11:55:02Z\"},{\"name\":\"Validate and restore immutable original accepted Fifth objects\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T11:55:02Z\",\"completed_at\":\"2026-12-24T11:55:03Z\"},{\"name\":\"Bind exact sources and original accepted object keys\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8,\"started_at\":\"2026-12-24T11:55:03Z\",\"completed_at\":\"2026-12-24T11:55:03Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthRankConsumer\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T11:55:03Z\",\"completed_at\":\"2026-12-24T11:55:11Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthFiniteData\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T11:55:11Z\",\"completed_at\":\"2026-12-24T11:55:11Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P0\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T11:55:11Z\",\"completed_at\":\"2026-12-24T11:55:12Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P1\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T11:55:12Z\",\"completed_at\":\"2026-12-24T11:55:12Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P2\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T11:55:12Z\",\"completed_at\":\"2026-12-24T11:55:12Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P3\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":14,\"started_at\":\"2026-12-24T11:55:12Z\",\"completed_at\":\"2026-12-24T11:55:12Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":15,\"started_at\":\"2026-12-24T11:55:12Z\",\"completed_at\":\"2026-12-24T11:55:13Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P5\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":16,\"started_at\":\"2026-12-24T11:55:13Z\",\"completed_at\":\"2026-12-24T11:55:13Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P6\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":17,\"started_at\":\"2026-12-24T11:55:13Z\",\"completed_at\":\"2026-12-24T11:55:13Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P7\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":18,\"started_at\":\"2026-12-24T11:55:13Z\",\"completed_at\":\"2026-12-24T11:55:13Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P8\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":19,\"started_at\":\"2026-12-24T11:55:13Z\",\"completed_at\":\"2026-12-24T11:55:14Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P9\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":20,\"started_at\":\"2026-12-24T11:55:14Z\",\"completed_at\":\"2026-12-24T11:55:14Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P10\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":21,\"started_at\":\"2026-12-24T11:55:14Z\",\"completed_at\":\"2026-12-24T11:55:14Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthCertificates.P11\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":22,\"started_at\":\"2026-12-24T11:55:14Z\",\"completed_at\":\"2026-12-24T11:55:15Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthFinite\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":23,\"started_at\":\"2026-12-24T11:55:15Z\",\"completed_at\":\"2026-12-24T11:55:15Z\"},{\"name\":\"Build P196.W20ScalarT240.FifthGraph\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":24,\"started_at\":\"2026-12-24T11:55:15Z\",\"completed_at\":\"2026-12-24T11:55:15Z\"},{\"name\":\"Confirm unchanged original accepted keys after dependency checks\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":25,\"started_at\":\"2026-12-24T11:55:15Z\",\"completed_at\":\"2026-12-24T11:55:15Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":26,\"started_at\":\"2026-12-24T11:55:15Z\",\"completed_at\":\"2026-12-24T11:55:22Z\"},{\"name\":\"Compare complete Lean domain and rank exports with retained data\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":27,\"started_at\":\"2026-12-24T11:55:22Z\",\"completed_at\":\"2026-12-24T11:55:23Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":28,\"started_at\":\"2026-12-24T11:55:23Z\",\"completed_at\":\"2026-12-24T11:55:23Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":29,\"started_at\":\"2026-12-24T11:55:23Z\",\"completed_at\":\"2026-12-24T11:55:45Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":30,\"started_at\":\"2026-12-24T11:55:45Z\",\"completed_at\":\"2026-12-24T11:56:01Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":31,\"started_at\":\"2026-12-24T11:56:01Z\",\"completed_at\":\"2026-12-24T11:56:03Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":32,\"started_at\":\"2026-12-24T11:56:03Z\",\"completed_at\":\"2026-12-24T11:56:15Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":64,\"started_at\":\"2026-12-24T11:56:15Z\",\"completed_at\":\"2026-12-24T11:56:15Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":65,\"started_at\":\"2026-12-24T11:56:15Z\",\"completed_at\":\"2026-12-24T11:56:15Z\"}]},\"artifact\":{\"id\":17763759766,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2Mzc1OTc2Ng==\",\"name\":\"t240-fifth-domains-51579468855-1\",\"size_in_bytes\":3119831,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17763759766\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17763759766/zip\",\"expired\":false,\"digest\":\"sha256:1aca94fe2e2dfd1c5a7afd38c85eaf6971922d2c5067ff3bba4ba5e9fddf37f9\",\"created_at\":\"2026-12-24T11:56:02Z\",\"updated_at\":\"2026-12-24T11:56:02Z\",\"expires_at\":\"2027-01-23T11:56:01Z\",\"workflow_run\":{\"id\":51579468855,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/4363-t240-fifth-domains\",\"head_sha\":\"631bb87d82940cb2db5496fb870db0f3d8a76182\"}},\"report_path\":\"reports/research/W20ScalarT240FifthDomains/publication-verification.json\",\"report_blob\":\"5e47746e3136f7d76890860e35737145503d8868\",\"report_sha256\":\"1917fcaa57c0f0658d14596bd8e4eebf12294116d8e1ded131199532728cf139\",\"report_basename\":\"t240-fifth-domains-verification.json\",\"log_basename\":\"t240-fifth-domains-verification.log\",\"archive_path\":\"docs/audit/history/fifth_631bb87_artifact.zip\",\"source_commit\":\"631bb87d82940cb2db5496fb870db0f3d8a76182\",\"base\":\"120654292790a5aa424a0a1052594cfe6ac83430\",\"counts\":{\"selected_modules\":16,\"audited_projects\":1,\"endpoint_entries\":31,\"cached_replay_keys\":16,\"fresh_replays\":0},\"required_steps\":[\"Validate exact positive-sample manifest schema binding\",\"Validate current and failed historical labelled21 manifest bindings\",\"Run unchanged source verification gate\",\"Compare complete Lean domain and rank exports with retained data\",\"Preserve successful source-bound receipt\"],\"source_parents\":[\"b949902015bed7a568b8705448f7f2a074e776cd\",\"cc713a251ed6e2430fbadccc0842a7d8e6a734ab\"]}],\"context_comparisons\":[{\"source_commit\":\"592e14248fa7922acc7edef55a640d8dc250867f\",\"base_commit\":\"ebecf62e083034c8faae625e69c190530974ed38\",\"comparison_url\":\"https://github.com/taco-jpg/p196-algorithm/compare/592e14248fa7922acc7edef55a640d8dc250867f...ebecf62e083034c8faae625e69c190530974ed38\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"592e14248fa7922acc7edef55a640d8dc250867f\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/catalog/files.csv\",\"docs/catalog/summary.json\",\"reports/research/Actual196PositiveSampleProvenance/canonical_publication_summary.json\",\"reports/research/Actual196PositiveSampleProvenance/verification.json\"]},{\"source_commit\":\"a23f5ff58fbda569e4dc5c62351070636348fee9\",\"base_commit\":\"120654292790a5aa424a0a1052594cfe6ac83430\",\"comparison_url\":\"https://github.com/taco-jpg/p196-algorithm/compare/a23f5ff58fbda569e4dc5c62351070636348fee9...120654292790a5aa424a0a1052594cfe6ac83430\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"a23f5ff58fbda569e4dc5c62351070636348fee9\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196TwentyOneQueryAssignments/README.md\",\"reports/research/Actual196TwentyOneQueryAssignments/canonical_publication_summary.json\",\"reports/research/Actual196TwentyOneQueryAssignments/verification.json\"]},{\"source_commit\":\"631bb87d82940cb2db5496fb870db0f3d8a76182\",\"base_commit\":\"c326b93216cd8674fe71f18b1da9e65af77b9a14\",\"comparison_url\":\"https://github.com/taco-jpg/p196-algorithm/compare/631bb87d82940cb2db5496fb870db0f3d8a76182...c326b93216cd8674fe71f18b1da9e65af77b9a14\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"631bb87d82940cb2db5496fb870db0f3d8a76182\",\"complete_changed_paths\":[\"docs/ARCHIVE_CONTENTS.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196PositiveSampleProvenance/schema-binding.json\",\"reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json\",\"reports/research/W20ScalarT240FifthDomains/object-restoration.json\",\"reports/research/W20ScalarT240FifthDomains/publication-verification.json\",\"research/checkpoints/4363-t240-fifth/publication.json\"]}],\"added_input_git_blob_sha1\":{\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryAssignments.lean\":\"1bd3da51dfca252780614c73498dc7256e872f95\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryDistinctness.lean\":\"086f1000250e23236868d2bbeb613b3c56b1d9a1\",\"lean/P196/W20ScalarT240/FifthCertificates/P0.lean\":\"a7d7f18f65be354b539a9e0c2b083106e5b7c317\",\"lean/P196/W20ScalarT240/FifthCertificates/P1.lean\":\"c70c3e90a9141b7d44345e70c2addbfebda37189\",\"lean/P196/W20ScalarT240/FifthCertificates/P10.lean\":\"a366b777365f16935096ca58a9fb4931c3847efe\",\"lean/P196/W20ScalarT240/FifthCertificates/P11.lean\":\"29fcd754a5143c75f31070b78aef7bc73604716f\",\"lean/P196/W20ScalarT240/FifthCertificates/P2.lean\":\"28fc8d4d2d4fd80003fb524438a0656ed940d3ad\",\"lean/P196/W20ScalarT240/FifthCertificates/P3.lean\":\"85fcd21678f8b21acec0ab1c8a27a697c8b6ef25\",\"lean/P196/W20ScalarT240/FifthCertificates/P4.lean\":\"7256db8a512910d2bcb2182eeee3025767edab08\",\"lean/P196/W20ScalarT240/FifthCertificates/P5.lean\":\"9b769c1b6bf3c2aa9cb5001b44c40f7910f20068\",\"lean/P196/W20ScalarT240/FifthCertificates/P6.lean\":\"f659c50e66e2734682d776d01521a277e53a2616\",\"lean/P196/W20ScalarT240/FifthCertificates/P7.lean\":\"408f64224df5838e7e8bc055eb1969533fc3902e\",\"lean/P196/W20ScalarT240/FifthCertificates/P8.lean\":\"76ebfd155b7a0ef3674e1c6b9dbe60a42b20a2ed\",\"lean/P196/W20ScalarT240/FifthCertificates/P9.lean\":\"cd404058c8c2ed016dbd8c141c34d274bc63813d\",\"lean/P196/W20ScalarT240/FifthFinite.lean\":\"9cba48383d38a3dba0f2780c8f179e124d2db242\",\"lean/P196/W20ScalarT240/FifthFiniteData.lean\":\"e92bf622f755526ba3f81bb2b6ca017741574bf3\",\"lean/P196/W20ScalarT240/FifthGraph.lean\":\"54e7e47aa365813465d6f362ef532da18c23a15c\",\"lean/P196/W20ScalarT240/FifthRankConsumer.lean\":\"ef7bc91fe49aba5f15b4c987235c5eceb7e0ed89\",\"lean/registry.d/Actual196TwentyOneQueryAssignments.json\":\"db08e8d03f033a049e5e13d198784146f359ce3b\",\"lean/registry.d/W20ScalarT240FifthDomains.json\":\"080ed87cd5ae470f42c8bfff79c8b64c09319baa\"},\"exact_upstream_adapters\":{\"reports/research/Actual196PositiveSampleProvenance/publication_manifest.json\":\"7b2154f7d847320b440546fe8dd63d4aeb84c32e\",\"reports/research/Actual196PositiveSampleProvenance/schema-binding.json\":\"c649e7eda2ff7d3997535d425001ccc47fb6f8b2\",\"reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json\":\"eef76f55a467695bb171c72c833521e5bd44ba5b\",\"reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json\":\"f7a806414d8fd2790be313ce855c11d1fbe140f6\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json\":\"0edf07fedb109e64283782ba330472757a65f780\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json\":\"664d9463ebfa4063876989f49dc66daab61e62f9\",\"reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json\":\"5e3fe78cd0c678fb9bd4081b01e9081a0ee0169c\",\"research/checkpoints/4363-t240-fifth/verify-labelled21-manifest-bindings.py\":\"3accbdbc2d826ef73ed58b9cf619be029b70cb75\",\"research/checkpoints/4363-t240-fifth/verify-positive-manifest-binding.py\":\"a6c6747a9d0aedb94459aaa9cdff397f01b62cca\"},\"historical_fifth_reports\":[{\"path\":\"reports/research/W20ScalarT240FifthDomains/verification.json\",\"git_blob_sha1\":\"ed302c9ecb0bf6594cbd4d7bfae2e8b2792bde75\",\"sha256\":\"2f33cb7e7e54c3f222a5ff2a982e07c4cbef6b6ef87c06d54fe9713dac86c2a1\"},{\"path\":\"reports/research/W20ScalarT240FifthDomains/integration-verification.json\",\"git_blob_sha1\":\"80368381a85125470c0b269b7e680ffb3668639e\",\"sha256\":\"5a79e548b4d180bc3109bcc8a81e5ba5153f22ea8be2e9e7ae8f013d2c54733a\"}],\"no_new_lean_execution\":true}")

CONFIG_TESTS = "\nclass PinnedC326ConfigurationTests(unittest.TestCase):\n    def test_new_report_pins_and_order_match_original_receipts(self):\n        self.assertEqual(len(checker.DEFAULT_EXTENSIONS), 6)\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[-2:], (\n            \"reports/research/Actual196TwentyOneQueryAssignments/verification.json\",\n            \"reports/research/W20ScalarT240FifthDomains/publication-verification.json\"))\n        expected = {\n            \"a23f5ff58fbda569e4dc5c62351070636348fee9\": (\n                \"ebecf62e083034c8faae625e69c190530974ed38\",\n                \"aaa25be064f040ec5c86c43590b2fec99849e8cc0566bbab519e36670eb2caac\"),\n            \"631bb87d82940cb2db5496fb870db0f3d8a76182\": (\n                \"120654292790a5aa424a0a1052594cfe6ac83430\",\n                \"1917fcaa57c0f0658d14596bd8e4eebf12294116d8e1ded131199532728cf139\"),\n        }\n        for source, (base, raw_sha) in expected.items():\n            pin = checker.PINNED_METADATA_REPORTS[source]\n            self.assertEqual((pin[\"report_base\"], pin[\"report_sha256\"]), (base, raw_sha))\n            self.assertEqual(pin[\"patches\"], [\"PeriodicCapGluing\"])\n            self.assertNotEqual(pin[\"reported_inputs_fingerprint_sha256\"],\n                                pin[\"current_scoped_inputs_fingerprint_sha256\"])\n\n    def context_fixture(self):\n        source = \"a23f5ff58fbda569e4dc5c62351070636348fee9\"\n        base = \"120654292790a5aa424a0a1052594cfe6ac83430\"\n        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])\n        previous = {\"source_commit\": source} | {key: binding[key] for key in (\n            \"source_tree_sha256\", \"registry_sha256\", \"verification_script_sha256\",\n            \"verification_support_sha256\")}\n        return source, base, binding, previous\n\n    def test_new_documentation_context_retains_exact_report_fingerprints(self):\n        source, base, binding, previous = self.context_fixture()\n        result = checker.context_binding(previous, base)\n        self.assertEqual(result[\"kind\"], \"pinned-git-comparison\")\n        self.assertEqual((result[\"source_commit\"], result[\"base_commit\"]), (source, base))\n        self.assertEqual(result[\"registry_sha256\"],\n                         checker.PINNED_METADATA_REPORTS[source][\"reported_registry_sha256\"])\n\n    def test_new_documentation_context_rejects_hidden_proof_change(self):\n        source, base, binding, previous = self.context_fixture()\n        binding[\"complete_changed_paths\"].append(\"lean/P196/Hidden.lean\")\n        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):\n            with self.assertRaisesRegex(checker.EvidenceError, \"mathematical or verification input\"):\n                checker.context_binding(previous, base)\n\n    def test_new_documentation_context_rejects_wrong_prior_fingerprint(self):\n        source, base, binding, previous = self.context_fixture()\n        previous[\"source_tree_sha256\"] = \"0\" * 64\n        with self.assertRaisesRegex(checker.EvidenceError, \"context fingerprint mismatch\"):\n            checker.context_binding(previous, base)\n"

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
            "b15d426ac7431c843b672073a3d4895083ff703dd7fe55bfdc9da88162b06734"),
        "lean_input_manifest.json": (
            "docs/audit/lean_input_manifest.json",
            "f27a07fde1fbfb57e2df210d4404b10f37cde9aec70ad7c62c62d594d75669f1"),
        "composition_validation.json": (
            "docs/audit/current_composition_validation.json",
            "5999094c03e3e946747c3f881b811ed3f8e2b6672927dd8cd5d35aea27ec2969"),
    }
    result = {}
    for name, (path, digest) in expected.items():
        body = path_at(ROOT, path).read_bytes()
        require(sha256(body) == digest, "Accepted ebec metadata changed: " + path)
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
    require(sha256(old_code) == "926a1ba0cb5f4e5909688abcd07eba78b767a3b529c810c5822d60ea9d3fbbdc",
            "Accepted ebec checker differs")
    require(sha256(old_tests) == "df7a9933fa3f19f947bc16d58105ebe2a46c262c13f07fd0406a9c6809c01cc2",
            "Accepted ebec regression source differs")
    sys.path.insert(0, str(ROOT / "tools"))
    import check_composed_evidence as e
    commits = {SEED["target"], SEED["previous"]}
    for record in SEED["original_executions"]:
        commits.update((record["source_commit"], record["base"]))
    for context in SEED["context_comparisons"]:
        commits.update((context["source_commit"], context["base_commit"]))
    for commit in sorted(commits):
        ensure_commit(commit)
    snap = e.snapshot(ROOT)
    current, upstream = snap["input_git_blob_sha1"], mapping(SEED["target"])
    require(len(current) == SEED["expected"]["mathematical_inputs"] and set(current) == set(upstream),
            "Current input universe is not exact c326")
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
    original_fifth = None
    for row in SEED["historical_fifth_reports"]:
        data = path_at(ROOT, row["path"]).read_bytes()
        require(git_blob(data) == row["git_blob_sha1"] and sha256(data) == row["sha256"],
                "An original Fifth report was changed")
        if row["path"].endswith("/verification.json"):
            original_fifth = json.loads(data)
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
        if ci["workflow_head_sha"] != report["source_commit"]:
            require(record["id"] == "query"
                    and record["source_parents"] == [ci["workflow_head_sha"], report["base"]],
                    "Workflow-head/report-source difference is not the exact recorded reconciliation")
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
        if record["id"] == "fifth":
            require(original_fifth is not None
                    and replay["accepted_module_keys"] ==
                        original_fifth["phases"]["kernel_replay"]["accepted_module_keys"]
                    and all(report["source_modules_sha256"][name] ==
                            original_fifth["source_modules_sha256"][name]
                            for name in replay["accepted_module_keys"]),
                    "Fifth publication no longer reuses the exact original accepted sources/keys")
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
            "Final report does not bind every c326 mathematical input")
    prior_report = json.loads(path_at(ROOT, e.DEFAULT_EXTENSIONS[-1]).read_bytes())
    context_reports = [prior_report, reports[0], reports[1]]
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
    require(len(old_paths) == 4 and tuple(old_paths) == e.DEFAULT_EXTENSIONS,
            "Accepted ebec ordered scopes differ")
    new_paths = tuple(old_paths) + tuple(record["report_path"] for record in SEED["original_executions"])
    lines = code.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno] = [
        "DEFAULT_EXTENSIONS = " + pprint.pformat(new_paths, width=100) + "\n"]
    code = "".join(lines)
    insert = "\n# Exact c326 retained gates; no verifier or acceptance-rule change.\n"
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
    regression = BASE / "c326-regression.log"
    with regression.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover",
                               "-s", "tools", "-p", "test_check_composed_evidence.py"],
                              cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    expected_tests = 70
    require(done.returncode == 0 and ("Ran " + str(expected_tests) + " tests").encode() in regression.read_bytes()
            and re.search(rb"(?:^|\n)OK\s*$", regression.read_bytes()), "Focused c326 regression gate failed")
    summary_path = BASE / "c326-composition.json"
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
    require(summary["input_git_blob_sha1"] == current and len(summary["extensions"]) == 6,
            "Strict composition input/ordered-cohort universe differs")
    for result, execution in zip(summary["extensions"][-2:], executions):
        execution["composition_context"] = result

    history_path = "docs/audit/history/composed_active_ebecf62.tar.gz"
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
            "Existing ebec history has different original bytes")
    pending[history_path] = history_raw
    index = BASE / "proof-index-c326"
    require(not index.exists(), "Unexpected proof-only temporary index")
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree", SEED["target"], env=env)
    oid = git("hash-object", "-w", periodic["path"]).decode().strip()
    require(oid == periodic["current_blob"], "Current corrected registry Git identity differs")
    git("update-index", "--cacheinfo", "100644," + oid + "," + periodic["path"], env=env)
    tree = git("write-tree", env=env).decode().strip()
    lean_tree = git("rev-parse", tree + ":lean").decode().strip()
    context_path = "docs/audit/registry_metadata_context_c326b93.json"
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
    records_path = "docs/audit/history/retained_c326_workflow_records.json"
    pending[records_path] = encode({
        "schema": 1, "executions": observations, "context": context,
        "no_new_lean_execution": True,
        "original_fifth_reports_preserved": SEED["historical_fifth_reports"],
    })
    summary_repo = "docs/audit/current_composition_validation.json"
    pending[summary_repo] = summary_raw
    tests_repo = "docs/audit/history/c326_composition_regression.log"
    guards_repo = "docs/audit/history/c326_installer_guard_tests.log"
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
        "Seven original successful canonical executions cover one full baseline and six exact changed-mode "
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
    receipt["history"]["previous_ebec_composition"] = {
        "path": history_path, "sha256": sha256(history_raw), "members": sorted(old_raw),
        "counts": old_receipt["counts"], "receipt_sha256": sha256(old_raw["lean_ci_verification.json"]),
        "manifest_sha256": sha256(old_raw["lean_input_manifest.json"]),
        "source_commit": SEED["previous"], "original_member_bytes_exact": True,
    }
    receipt["retained_c326_workflow_records"] = {
        "path": records_path, "sha256": sha256(pending[records_path])}
    receipt["limits"] = summary["limits"] + [
        "Current 6809-module coverage is the union of a 6578-module full baseline and six original changed-mode scopes; no single full 6809-module execution is asserted.",
        "The two newest original gates selected 2 Query modules/8 entries with 2 fresh replays, and 16 Fifth modules/31 entries with 16 exact accepted keys reused and zero fresh replays.",
        "The newest reports already contain corrected ScalarPairing prose. Their only approved old/current metadata difference is the exact PeriodicCapGluing scope string; raw reports and both input fingerprints remain separately bound.",
        "All preceding accepted receipts and original successful, failed, source-reconstruction and publication attempts remain preserved; metadata validation does not rerun those proofs.",
        "Upstream current and historical source-manifest schema adapters remain exact and intact.",
        "Final organization audit and main publication remain separate gates; neither is claimed by this proof-evidence receipt.",
    ]
    intake_path = "docs/audit/c326_proof_intake.json"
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
    print("CURRENT_C326_EVIDENCE_READY " + json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
