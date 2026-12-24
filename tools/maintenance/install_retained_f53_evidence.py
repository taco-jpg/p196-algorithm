#!/usr/bin/env python3
"""Bind two retained original RIGHT sixteen-edge and DFA-padding gates to exact f53 inputs; no Lean invocation."""
import argparse,ast,copy,gzip,hashlib,io,json,os,pprint,re,stat,subprocess,sys,tarfile,unittest,urllib.request,urllib.parse,zipfile
from pathlib import Path,PurePosixPath
REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
MAX_ARCHIVE_BYTES=12*1024*1024
MAX_MEMBER_BYTES=24*1024*1024
ROOT=Path(os.environ.get("P196_EVIDENCE_ROOT",os.environ.get("GITHUB_WORKSPACE",Path.cwd()))).resolve()
BASE=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"p196-active-f53-finalize"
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






SEED = json.loads("{\"schema\":1,\"target\":\"f53d96cfc8711d27bf2c3088667bcd0af26a66ed\",\"previous\":\"9ff57c54751da220f1d2b1bac9e7774ccca7d0e6\",\"previous_accepted_integration_commit\":\"7d065a56f6981071d3ab5eb68a46da8ff37d3c42\",\"expected\":{\"active_modules\":6894,\"registered_projects\":568,\"endpoint_entries\":12286,\"mathematical_inputs\":7164},\"expected_unique_endpoint_names\":11689,\"expected_input_fingerprint_sha256\":\"e150e2026cef485069ba723bbcaca9e3ed049c8fbd4af62b353a834af6c46a3f\",\"original_executions\":[{\"id\":\"right_sixteen\",\"run\":{\"id\":51606293223,\"name\":\"f86 RIGHT root sixteen-edge certificates\",\"node_id\":\"WFR_kwLOVHvrqM8AAAAMA_mK5w\",\"head_branch\":\"research/f86-spatial-three-right-root-sixteen-20261224\",\"head_sha\":\"b59d76dc4e513b17d46d46e3a5e78904b60c8e34\",\"path\":\".github/workflows/research-f86-spatial-three-right-root-sixteen.yml\",\"display_title\":\"Prepare exact sixteen-edge RIGHT pair certificates for canonical veri…\",\"run_number\":1,\"event\":\"push\",\"status\":\"completed\",\"conclusion\":\"success\",\"workflow_id\":466958022,\"check_suite_id\":139453725137,\"check_suite_node_id\":\"CS_kwDOVHvrqM8AAAAgeBb50Q\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51606293223\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51606293223\",\"pull_requests\":[],\"created_at\":\"2026-12-24T14:37:28Z\",\"updated_at\":\"2026-12-24T14:46:12Z\",\"actor\":{\"login\":\"sodium-qed\",\"id\":128518157,\"node_id\":\"U_kgDOB6kIDQ\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/128518157?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/sodium-qed\",\"html_url\":\"https://github.com/sodium-qed\",\"followers_url\":\"https://api.github.com/users/sodium-qed/followers\",\"following_url\":\"https://api.github.com/users/sodium-qed/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/sodium-qed/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/sodium-qed/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/sodium-qed/subscriptions\",\"organizations_url\":\"https://api.github.com/users/sodium-qed/orgs\",\"repos_url\":\"https://api.github.com/users/sodium-qed/repos\",\"events_url\":\"https://api.github.com/users/sodium-qed/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/sodium-qed/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"run_attempt\":1,\"referenced_workflows\":[],\"run_started_at\":\"2026-12-24T14:37:28Z\",\"triggering_actor\":{\"login\":\"sodium-qed\",\"id\":128518157,\"node_id\":\"U_kgDOB6kIDQ\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/128518157?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/sodium-qed\",\"html_url\":\"https://github.com/sodium-qed\",\"followers_url\":\"https://api.github.com/users/sodium-qed/followers\",\"following_url\":\"https://api.github.com/users/sodium-qed/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/sodium-qed/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/sodium-qed/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/sodium-qed/subscriptions\",\"organizations_url\":\"https://api.github.com/users/sodium-qed/orgs\",\"repos_url\":\"https://api.github.com/users/sodium-qed/repos\",\"events_url\":\"https://api.github.com/users/sodium-qed/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/sodium-qed/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"jobs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51606293223/jobs\",\"logs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51606293223/logs\",\"check_suite_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/check-suites/139453725137\",\"artifacts_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51606293223/artifacts\",\"cancel_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51606293223/cancel\",\"rerun_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51606293223/rerun\",\"previous_attempt_url\":null,\"workflow_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/workflows/466958022\",\"head_commit\":{\"id\":\"b59d76dc4e513b17d46d46e3a5e78904b60c8e34\",\"tree_id\":\"f36b4842dde09b0465fbb8b556e274f2ed8db393\",\"message\":\"Prepare exact sixteen-edge RIGHT pair certificates for canonical verification\",\"timestamp\":\"2026-12-24T14:33:09Z\",\"author\":{\"name\":\"sodium-qed\",\"email\":\"128518157+sodium-qed@users.noreply.github.com\"},\"committer\":{\"name\":\"sodium-qed\",\"email\":\"128518157+sodium-qed@users.noreply.github.com\"}},\"repository\":{\"id\":1417407400,\"node_id\":\"R_kgDOVHvrqA\",\"name\":\"p196-algorithm\",\"full_name\":\"taco-jpg/p196-algorithm\",\"private\":false,\"owner\":{\"login\":\"taco-jpg\",\"id\":173271134,\"node_id\":\"U_kgDOClPoXg\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/173271134?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/taco-jpg\",\"html_url\":\"https://github.com/taco-jpg\",\"followers_url\":\"https://api.github.com/users/taco-jpg/followers\",\"following_url\":\"https://api.github.com/users/taco-jpg/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/taco-jpg/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/taco-jpg/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/taco-jpg/subscriptions\",\"organizations_url\":\"https://api.github.com/users/taco-jpg/orgs\",\"repos_url\":\"https://api.github.com/users/taco-jpg/repos\",\"events_url\":\"https://api.github.com/users/taco-jpg/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/taco-jpg/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"html_url\":\"https://github.com/taco-jpg/p196-algorithm\",\"description\":null,\"fork\":false,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm\",\"forks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/forks\",\"keys_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/keys{/key_id}\",\"collaborators_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/collaborators{/collaborator}\",\"teams_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/teams\",\"hooks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/hooks\",\"issue_events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/events{/number}\",\"events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/events\",\"assignees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/assignees{/user}\",\"branches_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/branches{/branch}\",\"tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/tags\",\"blobs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs{/sha}\",\"git_tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/tags{/sha}\",\"git_refs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/refs{/sha}\",\"trees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees{/sha}\",\"statuses_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/statuses/{sha}\",\"languages_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/languages\",\"stargazers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/stargazers\",\"contributors_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contributors\",\"subscribers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscribers\",\"subscription_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscription\",\"commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/commits{/sha}\",\"git_commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits{/sha}\",\"comments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/comments{/number}\",\"issue_comment_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/comments{/number}\",\"contents_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contents/{+path}\",\"compare_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/{base}...{head}\",\"merges_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/merges\",\"archive_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/{archive_format}{/ref}\",\"downloads_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/downloads\",\"issues_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues{/number}\",\"pulls_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/pulls{/number}\",\"milestones_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/milestones{/number}\",\"notifications_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/notifications{?since,all,participating}\",\"labels_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/labels{/name}\",\"releases_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/releases{/id}\",\"deployments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/deployments\"},\"head_repository\":{\"id\":1417407400,\"node_id\":\"R_kgDOVHvrqA\",\"name\":\"p196-algorithm\",\"full_name\":\"taco-jpg/p196-algorithm\",\"private\":false,\"owner\":{\"login\":\"taco-jpg\",\"id\":173271134,\"node_id\":\"U_kgDOClPoXg\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/173271134?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/taco-jpg\",\"html_url\":\"https://github.com/taco-jpg\",\"followers_url\":\"https://api.github.com/users/taco-jpg/followers\",\"following_url\":\"https://api.github.com/users/taco-jpg/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/taco-jpg/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/taco-jpg/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/taco-jpg/subscriptions\",\"organizations_url\":\"https://api.github.com/users/taco-jpg/orgs\",\"repos_url\":\"https://api.github.com/users/taco-jpg/repos\",\"events_url\":\"https://api.github.com/users/taco-jpg/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/taco-jpg/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"html_url\":\"https://github.com/taco-jpg/p196-algorithm\",\"description\":null,\"fork\":false,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm\",\"forks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/forks\",\"keys_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/keys{/key_id}\",\"collaborators_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/collaborators{/collaborator}\",\"teams_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/teams\",\"hooks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/hooks\",\"issue_events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/events{/number}\",\"events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/events\",\"assignees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/assignees{/user}\",\"branches_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/branches{/branch}\",\"tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/tags\",\"blobs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs{/sha}\",\"git_tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/tags{/sha}\",\"git_refs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/refs{/sha}\",\"trees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees{/sha}\",\"statuses_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/statuses/{sha}\",\"languages_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/languages\",\"stargazers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/stargazers\",\"contributors_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contributors\",\"subscribers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscribers\",\"subscription_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscription\",\"commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/commits{/sha}\",\"git_commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits{/sha}\",\"comments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/comments{/number}\",\"issue_comment_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/comments{/number}\",\"contents_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contents/{+path}\",\"compare_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/{base}...{head}\",\"merges_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/merges\",\"archive_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/{archive_format}{/ref}\",\"downloads_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/downloads\",\"issues_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues{/number}\",\"pulls_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/pulls{/number}\",\"milestones_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/milestones{/number}\",\"notifications_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/notifications{?since,all,participating}\",\"labels_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/labels{/name}\",\"releases_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/releases{/id}\",\"deployments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/deployments\"}},\"job\":{\"id\":159507119155,\"name\":\"verify\",\"status\":\"completed\",\"conclusion\":\"success\",\"run_id\":51606293223,\"logs_url\":null,\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2},{\"name\":\"Install the pinned Lean toolchain\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3},{\"name\":\"Restore authentic build and replay caches\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4},{\"name\":\"Check existing repository tooling\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5},{\"name\":\"Reconcile and verify exact source before publishing\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6},{\"name\":\"Preserve exact source and verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7},{\"name\":\"Preserve authentic build and replay progress\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":16},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":17}]},\"artifact\":{\"id\":17775329598,\"name\":\"f86-spatial-three-right-root-sixteen-51606293223-1\",\"size_in_bytes\":6817748,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17775329598\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17775329598/zip\",\"expired\":false,\"created_at\":\"2026-12-24T14:45:54Z\",\"expires_at\":\"2027-01-23T14:45:53Z\",\"updated_at\":\"2026-12-24T14:45:54Z\",\"digest\":\"sha256:7bc7f3e19cf28f613b1174b9bd457641da53546650604710afef822a8cfcd738\",\"workflow_run\":{\"id\":51606293223,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/f86-spatial-three-right-root-sixteen-20261224\",\"head_sha\":\"b59d76dc4e513b17d46d46e3a5e78904b60c8e34\"}},\"report_path\":\"reports/research/PeriodicCapRightRootSixteen/verification.json\",\"report_blob\":null,\"report_sha256\":\"c3f15fdfcf56f9ce097116e68b424bc4ebff0800fdb842a59e119e774395026f\",\"report_basename\":\"round_0002/verification.json\",\"log_basename\":\"round_0002/verification.log\",\"archive_path\":\"docs/audit/history/right_root_sixteen_2ee6b4d_artifact.zip\",\"source_commit\":\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\",\"source_tree\":\"e38bbf8faa648d8bc8b5733aaa935753b150286c\",\"base\":\"0917dc08877b51075682104beba7dcd12ceeb643\",\"counts\":{\"selected_modules\":31,\"audited_projects\":5,\"endpoint_entries\":28,\"cached_replay_keys\":30,\"fresh_replays\":1},\"required_steps\":[\"Reconcile and verify exact source before publishing\",\"Preserve exact source and verification evidence\"],\"source_parents\":[\"3401519548fe2e2abb4595d4be2dcfd19f2dc5ac\",\"9ff57c54751da220f1d2b1bac9e7774ccca7d0e6\"],\"workflow_blob\":\"6ccd2a828ffdc7b16e9120da4e470f9415975798\",\"workflow_preparation_kind\":\"pinned-main-merge-chain\",\"main_before_gate\":\"9ff57c54751da220f1d2b1bac9e7774ccca7d0e6\",\"workflow_head_to_source_paths\":[\".github/workflows/research-f86-right-exterior-repair3.yml\",\".github/workflows/research-f86-spatial-three-charges-repair.yml\",\".github/workflows/research-f86-spatial-three-right-root-eight-repair.yml\",\"docs/ARCHIVE_CONTENTS.md\",\"docs/ARCHIVE_VERIFICATION.md\",\"docs/CURRENT_STATE.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/REFERENCE_DISPOSITIONS.json\",\"docs/RESEARCH_GUIDE.md\",\"docs/RESEARCH_INDEX.md\",\"docs/VERIFICATION.md\",\"docs/audit/ARCHIVED_LEAN.md\",\"docs/audit/archive_collection_17.json\",\"docs/audit/checkpoint_audit.json\",\"docs/audit/reference_audit.json\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"docs/verification_evidence.json\",\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\",\"lean/P196/NeutralNineCap/Arithmetic.lean\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\",\"lean/P196/NeutralNineCap/Charge.lean\",\"lean/P196/NeutralNineCap/Dynamics.lean\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\",\"lean/P196/NeutralNineCap/SparseRoot.lean\",\"lean/P196/NeutralNineCap/SparseThree.lean\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\",\"lean/registry.d/PeriodicCapRightExterior.json\",\"lean/registry.d/PeriodicCapRightRootEight.json\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\",\"research/checkpoints/f86-right-exterior-20261224/README.md\",\"research/checkpoints/f86-right-exterior-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-20261224/ownership_audit.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/README.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_note.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_registry.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_bootstrap_review.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_intake.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/reference_repair.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/storage_repair.json\",\"research/checkpoints/f86-right-exterior-repair3-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/control.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/FILES.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/INDEPENDENT_INTAKE_REVIEW.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/METADATA_REVISION.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/endpoint_modules.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Charge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Dynamics.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkCuts.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkMass.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRootOne.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRotation.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail914.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.FrontierZeroCycle.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootPenultimate.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootTerminalFour.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparsePrefixCharge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseRoot.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseThree.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_projection.json.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_publication.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.published_manifest.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/provenance/FILES.original_69d38851.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8020076132.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021437070.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021791986.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021825372.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8022182366.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023812003.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023984612.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024163260.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024215159.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025133088.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025677939.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025794718.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026850786.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026966977.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8027106639.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028052811.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028517415.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8030466449.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.independent_source_review.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.original_source_scope_audit.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/pinned_main_absence_evidence.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTenGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTwoGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixObstruction/Bridge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Arithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/CarryFlipArithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Charge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Dynamics.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkCuts.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkMass.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRootOne.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRotation.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail914.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/FrontierZeroCycle.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootPenultimate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootTerminalFour.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparsePrefixCharge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseRoot.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseThree.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/PeriodicCapReturn/RightExterior.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SOURCE_SCOPE.original_dd05088f.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SpatialThreeCharge.draft0001.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/source_manifest.original_dd05088f.json.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/PRIOR_OUTCOMES.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/RIGHT_REPAIR_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/blocked_51599167361/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/actual_artifact.zip\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/SOURCE_SCOPE.original_f7f2af8c.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/source_manifest.original_f7f2af8c.json.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/GLUING_CHECK.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/complete_run.zip\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/full_job.log\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/diagnostic_function_body.js.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/REPAIR.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/failed_51604626425/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/ADDITIVE_IMPORT_CLOSURE.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/FILES.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/SOURCE_SCOPE_AUDIT.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/endpoint_modules.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Finite.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Windows.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.receipt.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/base_metadata_revision_readback.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/original_recovery_blob_88e81cf8.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Finite.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Windows.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/PeriodicCapReturn/RightRoot114.lean.txt\",\"results/PeriodicCapRightExterior.md\",\"results/PeriodicCapRightRootEight.md\",\"results/PeriodicCapSpatialThreeCharge.md\",\"results/PeriodicCapSpatialThreeLeftCharge.md\"],\"workflow_merge_added_inputs\":{\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\":\"7aa0384d1aaba9d40dbfc6be36421694f5177e82\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\":\"6ccd3ba8193b314430f74b14015a1d7478b7d4ec\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\":\"3598bb6dc78313b4b5a23a4ab8521cf87ad91a24\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\":\"2c5a2569a6a2ee2ba15cd5ecc4bbcfd46e94f9c8\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\":\"9fb49821cc1b0c60871e7fcf28afbc17172aa28d\",\"lean/P196/NeutralNineCap/Arithmetic.lean\":\"94ee70a827fda60b24405a7e6e038ce1cdfcc999\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\":\"63a071d62c5a5077516a909e07643be7550fd37e\",\"lean/P196/NeutralNineCap/Charge.lean\":\"e3af1ccad111487e34ed7ca084533cfaea864fa3\",\"lean/P196/NeutralNineCap/Dynamics.lean\":\"0c6a22253c13786f72968795f5b423607bbd7116\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\":\"9a6bbc690d1989b994cef6b0f02b7137690775ae\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\":\"e71087ebafac3d27bc0b860e5ee80aae0ca4043a\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\":\"0e966e41a96b7e203c279cc1a9c5e7671523aeb0\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\":\"0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\":\"83af0d2c866f8df3693ef71051b9da20eb903d06\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\":\"0343ebb35921dcb723a422dd47e8b2591e0e81d6\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\":\"0f285f8108cc0a45bdd678044e4465006744386f\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\":\"2b4fdfb7a0d6437f8db24b16021dcafcfb93d525\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\":\"5005d2916effffe2088b5aac7304f82557a9b3f2\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\":\"1650be9807e1bf7407e981c04ac883f55b860c6c\",\"lean/P196/NeutralNineCap/SparseRoot.lean\":\"3715e1003947943f1d7ec2435ee38fd70adeaf1e\",\"lean/P196/NeutralNineCap/SparseThree.lean\":\"9446126e4923299943ec15450f821643ec2d8b12\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\":\"b11aeca959f5da7cb7ca3a9b1260ee88fd6fadf6\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\":\"17de3db503e61f44fb35b6f622f86c3dc03bc725\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\":\"e9817cdcf9d9ba2e85a99f382acd3f5a24cf12ca\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\":\"5c6fd03e7f570a90509b36cc971d8e5edcbd9dde\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\":\"fbe554774549003f253f187b32743cdc35416033\",\"lean/registry.d/PeriodicCapRightExterior.json\":\"ef13f8f5e690a6a343703ce4ffa6fac5a073be7c\",\"lean/registry.d/PeriodicCapRightRootEight.json\":\"c083ae3545ef63738b3357a454edcfc82c69dd80\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\":\"b2fdb3b147d40b04161faca7a1ef2ac471dbca56\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\":\"75d991de2710b662577e1f2131d87e156c762327\"},\"report_added_to_base\":{\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\":\"7aa0384d1aaba9d40dbfc6be36421694f5177e82\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\":\"6ccd3ba8193b314430f74b14015a1d7478b7d4ec\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\":\"3598bb6dc78313b4b5a23a4ab8521cf87ad91a24\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\":\"2c5a2569a6a2ee2ba15cd5ecc4bbcfd46e94f9c8\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\":\"9fb49821cc1b0c60871e7fcf28afbc17172aa28d\",\"lean/P196/NeutralNineCap/Arithmetic.lean\":\"94ee70a827fda60b24405a7e6e038ce1cdfcc999\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\":\"63a071d62c5a5077516a909e07643be7550fd37e\",\"lean/P196/NeutralNineCap/Charge.lean\":\"e3af1ccad111487e34ed7ca084533cfaea864fa3\",\"lean/P196/NeutralNineCap/Dynamics.lean\":\"0c6a22253c13786f72968795f5b423607bbd7116\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\":\"9a6bbc690d1989b994cef6b0f02b7137690775ae\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\":\"e71087ebafac3d27bc0b860e5ee80aae0ca4043a\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\":\"0e966e41a96b7e203c279cc1a9c5e7671523aeb0\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\":\"0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\":\"83af0d2c866f8df3693ef71051b9da20eb903d06\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\":\"0343ebb35921dcb723a422dd47e8b2591e0e81d6\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\":\"0f285f8108cc0a45bdd678044e4465006744386f\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\":\"2b4fdfb7a0d6437f8db24b16021dcafcfb93d525\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\":\"5005d2916effffe2088b5aac7304f82557a9b3f2\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\":\"1650be9807e1bf7407e981c04ac883f55b860c6c\",\"lean/P196/NeutralNineCap/SparseRoot.lean\":\"3715e1003947943f1d7ec2435ee38fd70adeaf1e\",\"lean/P196/NeutralNineCap/SparseThree.lean\":\"9446126e4923299943ec15450f821643ec2d8b12\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\":\"b11aeca959f5da7cb7ca3a9b1260ee88fd6fadf6\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\":\"17de3db503e61f44fb35b6f622f86c3dc03bc725\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\":\"5c6fd03e7f570a90509b36cc971d8e5edcbd9dde\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\":\"fbe554774549003f253f187b32743cdc35416033\",\"lean/registry.d/PeriodicCapRightExterior.json\":\"ef13f8f5e690a6a343703ce4ffa6fac5a073be7c\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\":\"b2fdb3b147d40b04161faca7a1ef2ac471dbca56\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\":\"75d991de2710b662577e1f2131d87e156c762327\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\":\"e9817cdcf9d9ba2e85a99f382acd3f5a24cf12ca\",\"lean/registry.d/PeriodicCapRightRootEight.json\":\"c083ae3545ef63738b3357a454edcfc82c69dd80\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Core.lean\":\"427ff5e3accc6a3b754cec6b8c2517f842af4bc9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut0.lean\":\"93ef5f0c4d9eec37f3c878dab85e7fcd729d788d\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut1.lean\":\"41a7ba187a9d992ca514a5c388b14ebf3844b7c9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut2.lean\":\"515ffdcd0b93d6ca6f681a559284ffea0dbaaf9c\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Data.lean\":\"9364a7b21bb2adb524622149e9c2d90483601109\",\"lean/registry.d/PeriodicCapRightRootSixteen.json\":\"96214a3c1c365bdcb6991c24ae2604413f029e0f\"},\"common\":\"8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7\",\"round_prefix\":\"round_0002\",\"preparation_chain\":[{\"source_commit\":\"3401519548fe2e2abb4595d4be2dcfd19f2dc5ac\",\"source_parents\":[\"b59d76dc4e513b17d46d46e3a5e78904b60c8e34\",\"8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7\"],\"added_inputs\":{\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\":\"7aa0384d1aaba9d40dbfc6be36421694f5177e82\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\":\"6ccd3ba8193b314430f74b14015a1d7478b7d4ec\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\":\"3598bb6dc78313b4b5a23a4ab8521cf87ad91a24\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\":\"2c5a2569a6a2ee2ba15cd5ecc4bbcfd46e94f9c8\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\":\"9fb49821cc1b0c60871e7fcf28afbc17172aa28d\",\"lean/P196/NeutralNineCap/Arithmetic.lean\":\"94ee70a827fda60b24405a7e6e038ce1cdfcc999\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\":\"63a071d62c5a5077516a909e07643be7550fd37e\",\"lean/P196/NeutralNineCap/Charge.lean\":\"e3af1ccad111487e34ed7ca084533cfaea864fa3\",\"lean/P196/NeutralNineCap/Dynamics.lean\":\"0c6a22253c13786f72968795f5b423607bbd7116\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\":\"9a6bbc690d1989b994cef6b0f02b7137690775ae\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\":\"e71087ebafac3d27bc0b860e5ee80aae0ca4043a\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\":\"0e966e41a96b7e203c279cc1a9c5e7671523aeb0\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\":\"0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\":\"83af0d2c866f8df3693ef71051b9da20eb903d06\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\":\"0343ebb35921dcb723a422dd47e8b2591e0e81d6\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\":\"0f285f8108cc0a45bdd678044e4465006744386f\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\":\"2b4fdfb7a0d6437f8db24b16021dcafcfb93d525\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\":\"5005d2916effffe2088b5aac7304f82557a9b3f2\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\":\"1650be9807e1bf7407e981c04ac883f55b860c6c\",\"lean/P196/NeutralNineCap/SparseRoot.lean\":\"3715e1003947943f1d7ec2435ee38fd70adeaf1e\",\"lean/P196/NeutralNineCap/SparseThree.lean\":\"9446126e4923299943ec15450f821643ec2d8b12\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\":\"b11aeca959f5da7cb7ca3a9b1260ee88fd6fadf6\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\":\"17de3db503e61f44fb35b6f622f86c3dc03bc725\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\":\"5c6fd03e7f570a90509b36cc971d8e5edcbd9dde\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\":\"fbe554774549003f253f187b32743cdc35416033\",\"lean/registry.d/PeriodicCapRightExterior.json\":\"ef13f8f5e690a6a343703ce4ffa6fac5a073be7c\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\":\"b2fdb3b147d40b04161faca7a1ef2ac471dbca56\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\":\"75d991de2710b662577e1f2131d87e156c762327\"},\"changed_paths\":[\".github/workflows/research-f86-right-exterior-repair3.yml\",\".github/workflows/research-f86-spatial-three-charges-repair.yml\",\"docs/ARCHIVE_CONTENTS.md\",\"docs/ARCHIVE_VERIFICATION.md\",\"docs/CURRENT_STATE.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/REFERENCE_DISPOSITIONS.json\",\"docs/RESEARCH_GUIDE.md\",\"docs/RESEARCH_INDEX.md\",\"docs/VERIFICATION.md\",\"docs/audit/ARCHIVED_LEAN.md\",\"docs/audit/archive_collection_17.json\",\"docs/audit/checkpoint_audit.json\",\"docs/audit/reference_audit.json\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"docs/verification_evidence.json\",\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\",\"lean/P196/NeutralNineCap/Arithmetic.lean\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\",\"lean/P196/NeutralNineCap/Charge.lean\",\"lean/P196/NeutralNineCap/Dynamics.lean\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\",\"lean/P196/NeutralNineCap/SparseRoot.lean\",\"lean/P196/NeutralNineCap/SparseThree.lean\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\",\"lean/registry.d/PeriodicCapRightExterior.json\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\",\"research/checkpoints/f86-right-exterior-20261224/README.md\",\"research/checkpoints/f86-right-exterior-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-20261224/ownership_audit.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/README.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_note.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_registry.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_bootstrap_review.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_intake.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/reference_repair.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/storage_repair.json\",\"research/checkpoints/f86-right-exterior-repair3-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/control.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/FILES.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/INDEPENDENT_INTAKE_REVIEW.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/METADATA_REVISION.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/endpoint_modules.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Charge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Dynamics.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkCuts.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkMass.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRootOne.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRotation.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail914.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.FrontierZeroCycle.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootPenultimate.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootTerminalFour.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparsePrefixCharge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseRoot.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseThree.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_projection.json.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_publication.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.published_manifest.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/provenance/FILES.original_69d38851.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8020076132.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021437070.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021791986.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021825372.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8022182366.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023812003.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023984612.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024163260.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024215159.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025133088.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025677939.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025794718.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026850786.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026966977.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8027106639.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028052811.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028517415.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8030466449.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.independent_source_review.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.original_source_scope_audit.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/pinned_main_absence_evidence.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTenGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTwoGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixObstruction/Bridge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Arithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/CarryFlipArithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Charge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Dynamics.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkCuts.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkMass.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRootOne.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRotation.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail914.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/FrontierZeroCycle.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootPenultimate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootTerminalFour.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparsePrefixCharge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseRoot.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseThree.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/PeriodicCapReturn/RightExterior.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SOURCE_SCOPE.original_dd05088f.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SpatialThreeCharge.draft0001.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/source_manifest.original_dd05088f.json.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/PRIOR_OUTCOMES.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/RIGHT_REPAIR_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/blocked_51599167361/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/actual_artifact.zip\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/SOURCE_SCOPE.original_f7f2af8c.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/source_manifest.original_f7f2af8c.json.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/ADDITIVE_IMPORT_CLOSURE.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/FILES.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/SOURCE_SCOPE_AUDIT.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/endpoint_modules.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Finite.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Windows.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.receipt.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/base_metadata_revision_readback.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/original_recovery_blob_88e81cf8.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Finite.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Windows.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/PeriodicCapReturn/RightRoot114.lean.txt\",\"results/PeriodicCapRightExterior.md\",\"results/PeriodicCapSpatialThreeCharge.md\",\"results/PeriodicCapSpatialThreeLeftCharge.md\"]},{\"source_commit\":\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\",\"source_parents\":[\"3401519548fe2e2abb4595d4be2dcfd19f2dc5ac\",\"9ff57c54751da220f1d2b1bac9e7774ccca7d0e6\"],\"added_inputs\":{\"lean/P196/PeriodicCapReturn/RightRootEight.lean\":\"e9817cdcf9d9ba2e85a99f382acd3f5a24cf12ca\",\"lean/registry.d/PeriodicCapRightRootEight.json\":\"c083ae3545ef63738b3357a454edcfc82c69dd80\"},\"changed_paths\":[\".github/workflows/research-f86-spatial-three-right-root-eight-repair.yml\",\"docs/ARCHIVE_CONTENTS.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\",\"lean/registry.d/PeriodicCapRightRootEight.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/GLUING_CHECK.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/complete_run.zip\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/full_job.log\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/diagnostic_function_body.js.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/REPAIR.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/failed_51604626425/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/intake.json\",\"results/PeriodicCapRightRootEight.md\"]}]},{\"id\":\"padding\",\"run\":{\"id\":51607884724,\"name\":\"research-41ada-actual196-dfa-state-padding\",\"node_id\":\"WFR_kwLOVHvrqM8AAAAMBBHTtA\",\"head_branch\":\"research/41ada-actual196-dfa-state-padding\",\"head_sha\":\"4b360679b5a4cfc870460edbc39c72459e67ca2d\",\"path\":\".github/workflows/research-41ada-actual196-dfa-state-padding.yml\",\"display_title\":\"Bind independent UTF-8 metadata repair review for unchanged padding s…\",\"run_number\":2,\"event\":\"push\",\"status\":\"completed\",\"conclusion\":\"success\",\"workflow_id\":466961956,\"check_suite_id\":139458253079,\"check_suite_node_id\":\"CS_kwDOVHvrqM8AAAAgeFwRFw\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51607884724\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51607884724\",\"pull_requests\":[],\"created_at\":\"2026-12-24T14:47:02Z\",\"updated_at\":\"2026-12-24T14:51:10Z\",\"actor\":{\"login\":\"sodium-qed\",\"id\":128518157,\"node_id\":\"U_kgDOB6kIDQ\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/128518157?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/sodium-qed\",\"html_url\":\"https://github.com/sodium-qed\",\"followers_url\":\"https://api.github.com/users/sodium-qed/followers\",\"following_url\":\"https://api.github.com/users/sodium-qed/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/sodium-qed/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/sodium-qed/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/sodium-qed/subscriptions\",\"organizations_url\":\"https://api.github.com/users/sodium-qed/orgs\",\"repos_url\":\"https://api.github.com/users/sodium-qed/repos\",\"events_url\":\"https://api.github.com/users/sodium-qed/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/sodium-qed/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"run_attempt\":1,\"referenced_workflows\":[],\"run_started_at\":\"2026-12-24T14:47:02Z\",\"triggering_actor\":{\"login\":\"sodium-qed\",\"id\":128518157,\"node_id\":\"U_kgDOB6kIDQ\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/128518157?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/sodium-qed\",\"html_url\":\"https://github.com/sodium-qed\",\"followers_url\":\"https://api.github.com/users/sodium-qed/followers\",\"following_url\":\"https://api.github.com/users/sodium-qed/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/sodium-qed/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/sodium-qed/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/sodium-qed/subscriptions\",\"organizations_url\":\"https://api.github.com/users/sodium-qed/orgs\",\"repos_url\":\"https://api.github.com/users/sodium-qed/repos\",\"events_url\":\"https://api.github.com/users/sodium-qed/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/sodium-qed/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"jobs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51607884724/jobs\",\"logs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51607884724/logs\",\"check_suite_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/check-suites/139458253079\",\"artifacts_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51607884724/artifacts\",\"cancel_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51607884724/cancel\",\"rerun_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51607884724/rerun\",\"previous_attempt_url\":null,\"workflow_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/workflows/466961956\",\"head_commit\":{\"id\":\"4b360679b5a4cfc870460edbc39c72459e67ca2d\",\"tree_id\":\"0f03580daa443c586f2315a2aa96d29f8022e546\",\"message\":\"Bind independent UTF-8 metadata repair review for unchanged padding source\",\"timestamp\":\"2026-12-24T14:46:59Z\",\"author\":{\"name\":\"sodium-qed\",\"email\":\"128518157+sodium-qed@users.noreply.github.com\"},\"committer\":{\"name\":\"sodium-qed\",\"email\":\"128518157+sodium-qed@users.noreply.github.com\"}},\"repository\":{\"id\":1417407400,\"node_id\":\"R_kgDOVHvrqA\",\"name\":\"p196-algorithm\",\"full_name\":\"taco-jpg/p196-algorithm\",\"private\":false,\"owner\":{\"login\":\"taco-jpg\",\"id\":173271134,\"node_id\":\"U_kgDOClPoXg\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/173271134?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/taco-jpg\",\"html_url\":\"https://github.com/taco-jpg\",\"followers_url\":\"https://api.github.com/users/taco-jpg/followers\",\"following_url\":\"https://api.github.com/users/taco-jpg/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/taco-jpg/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/taco-jpg/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/taco-jpg/subscriptions\",\"organizations_url\":\"https://api.github.com/users/taco-jpg/orgs\",\"repos_url\":\"https://api.github.com/users/taco-jpg/repos\",\"events_url\":\"https://api.github.com/users/taco-jpg/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/taco-jpg/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"html_url\":\"https://github.com/taco-jpg/p196-algorithm\",\"description\":null,\"fork\":false,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm\",\"forks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/forks\",\"keys_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/keys{/key_id}\",\"collaborators_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/collaborators{/collaborator}\",\"teams_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/teams\",\"hooks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/hooks\",\"issue_events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/events{/number}\",\"events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/events\",\"assignees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/assignees{/user}\",\"branches_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/branches{/branch}\",\"tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/tags\",\"blobs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs{/sha}\",\"git_tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/tags{/sha}\",\"git_refs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/refs{/sha}\",\"trees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees{/sha}\",\"statuses_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/statuses/{sha}\",\"languages_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/languages\",\"stargazers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/stargazers\",\"contributors_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contributors\",\"subscribers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscribers\",\"subscription_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscription\",\"commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/commits{/sha}\",\"git_commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits{/sha}\",\"comments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/comments{/number}\",\"issue_comment_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/comments{/number}\",\"contents_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contents/{+path}\",\"compare_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/{base}...{head}\",\"merges_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/merges\",\"archive_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/{archive_format}{/ref}\",\"downloads_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/downloads\",\"issues_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues{/number}\",\"pulls_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/pulls{/number}\",\"milestones_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/milestones{/number}\",\"notifications_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/notifications{?since,all,participating}\",\"labels_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/labels{/name}\",\"releases_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/releases{/id}\",\"deployments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/deployments\"},\"head_repository\":{\"id\":1417407400,\"node_id\":\"R_kgDOVHvrqA\",\"name\":\"p196-algorithm\",\"full_name\":\"taco-jpg/p196-algorithm\",\"private\":false,\"owner\":{\"login\":\"taco-jpg\",\"id\":173271134,\"node_id\":\"U_kgDOClPoXg\",\"avatar_url\":\"https://avatars.githubusercontent.com/u/173271134?v=4\",\"gravatar_id\":\"\",\"url\":\"https://api.github.com/users/taco-jpg\",\"html_url\":\"https://github.com/taco-jpg\",\"followers_url\":\"https://api.github.com/users/taco-jpg/followers\",\"following_url\":\"https://api.github.com/users/taco-jpg/following{/other_user}\",\"gists_url\":\"https://api.github.com/users/taco-jpg/gists{/gist_id}\",\"starred_url\":\"https://api.github.com/users/taco-jpg/starred{/owner}{/repo}\",\"subscriptions_url\":\"https://api.github.com/users/taco-jpg/subscriptions\",\"organizations_url\":\"https://api.github.com/users/taco-jpg/orgs\",\"repos_url\":\"https://api.github.com/users/taco-jpg/repos\",\"events_url\":\"https://api.github.com/users/taco-jpg/events{/privacy}\",\"received_events_url\":\"https://api.github.com/users/taco-jpg/received_events\",\"type\":\"User\",\"user_view_type\":\"public\",\"site_admin\":false},\"html_url\":\"https://github.com/taco-jpg/p196-algorithm\",\"description\":null,\"fork\":false,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm\",\"forks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/forks\",\"keys_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/keys{/key_id}\",\"collaborators_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/collaborators{/collaborator}\",\"teams_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/teams\",\"hooks_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/hooks\",\"issue_events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/events{/number}\",\"events_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/events\",\"assignees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/assignees{/user}\",\"branches_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/branches{/branch}\",\"tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/tags\",\"blobs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs{/sha}\",\"git_tags_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/tags{/sha}\",\"git_refs_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/refs{/sha}\",\"trees_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees{/sha}\",\"statuses_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/statuses/{sha}\",\"languages_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/languages\",\"stargazers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/stargazers\",\"contributors_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contributors\",\"subscribers_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscribers\",\"subscription_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/subscription\",\"commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/commits{/sha}\",\"git_commits_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits{/sha}\",\"comments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/comments{/number}\",\"issue_comment_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/comments{/number}\",\"contents_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/contents/{+path}\",\"compare_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/{base}...{head}\",\"merges_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/merges\",\"archive_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/{archive_format}{/ref}\",\"downloads_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/downloads\",\"issues_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/issues{/number}\",\"pulls_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/pulls{/number}\",\"milestones_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/milestones{/number}\",\"notifications_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/notifications{?since,all,participating}\",\"labels_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/labels{/name}\",\"releases_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/releases{/id}\",\"deployments_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/deployments\"}},\"job\":{\"id\":159512490261,\"name\":\"verify\",\"status\":\"completed\",\"conclusion\":\"success\",\"run_id\":51607884724,\"logs_url\":null,\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":26},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":27}]},\"artifact\":{\"id\":17777965245,\"name\":\"actual196-dfa-state-padding-51607884724-1\",\"size_in_bytes\":350242,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17777965245\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17777965245/zip\",\"expired\":false,\"created_at\":\"2026-12-24T14:50:50Z\",\"expires_at\":\"2027-01-23T14:50:49Z\",\"updated_at\":\"2026-12-24T14:50:50Z\",\"digest\":\"sha256:45642f9b678af0e6a0d3752a2cb4a625563b86a811a83cc4fceed08b9ffd34dc\",\"workflow_run\":{\"id\":51607884724,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-actual196-dfa-state-padding\",\"head_sha\":\"4b360679b5a4cfc870460edbc39c72459e67ca2d\"}},\"report_path\":\"reports/research/Actual196DFAStatePadding/verification.json\",\"report_blob\":\"f81d180c3f0c523c41f6d318ac03ea961e27a831\",\"report_sha256\":\"6b22459d44ca710e226218823c89e209e04431bebb00b16cfeb98e954ee1b082\",\"report_basename\":\"actual196-dfa-state-padding-verification.json\",\"log_basename\":\"actual196-dfa-state-padding-verification.log\",\"archive_path\":\"docs/audit/history/dfa_padding_5edea03_artifact.zip\",\"source_commit\":\"5edea033ad98afa524aae8eb06ec28d995153e7c\",\"source_tree\":\"92dd4a43ff4b8447e864b9b6a2524c01f7dbbc3a\",\"base\":\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\",\"counts\":{\"selected_modules\":1,\"audited_projects\":1,\"endpoint_entries\":10,\"cached_replay_keys\":0,\"fresh_replays\":1},\"required_steps\":[\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\",\"Retain exact verification evidence\"],\"source_parents\":[\"4b360679b5a4cfc870460edbc39c72459e67ca2d\",\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\"],\"workflow_blob\":\"61c2fc5b08ef206bc1286a0620dfefcb0305fe89\",\"workflow_preparation_kind\":\"pinned-main-merge-chain\",\"main_before_gate\":\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\",\"workflow_head_to_source_paths\":[\".github/workflows/research-f86-right-exterior-repair3.yml\",\".github/workflows/research-f86-spatial-three-charges-repair.yml\",\".github/workflows/research-f86-spatial-three-right-root-eight-repair.yml\",\".github/workflows/research-f86-spatial-three-right-root-sixteen.yml\",\"docs/ARCHIVE_CONTENTS.md\",\"docs/ARCHIVE_VERIFICATION.md\",\"docs/CURRENT_STATE.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/REFERENCE_DISPOSITIONS.json\",\"docs/RESEARCH_GUIDE.md\",\"docs/RESEARCH_INDEX.md\",\"docs/VERIFICATION.md\",\"docs/audit/ARCHIVED_LEAN.md\",\"docs/audit/archive_collection_17.json\",\"docs/audit/checkpoint_audit.json\",\"docs/audit/reference_audit.json\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"docs/verification_evidence.json\",\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\",\"lean/P196/NeutralNineCap/Arithmetic.lean\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\",\"lean/P196/NeutralNineCap/Charge.lean\",\"lean/P196/NeutralNineCap/Dynamics.lean\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\",\"lean/P196/NeutralNineCap/SparseRoot.lean\",\"lean/P196/NeutralNineCap/SparseThree.lean\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Core.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut0.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut1.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut2.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Data.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\",\"lean/registry.d/PeriodicCapRightExterior.json\",\"lean/registry.d/PeriodicCapRightRootEight.json\",\"lean/registry.d/PeriodicCapRightRootSixteen.json\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\",\"research/checkpoints/f86-right-exterior-20261224/README.md\",\"research/checkpoints/f86-right-exterior-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-20261224/ownership_audit.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/README.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_note.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_registry.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_bootstrap_review.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_intake.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/reference_repair.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/storage_repair.json\",\"research/checkpoints/f86-right-exterior-repair3-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/control.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/FILES.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/INDEPENDENT_INTAKE_REVIEW.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/METADATA_REVISION.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/endpoint_modules.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Charge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Dynamics.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkCuts.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkMass.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRootOne.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRotation.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail914.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.FrontierZeroCycle.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootPenultimate.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootTerminalFour.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparsePrefixCharge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseRoot.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseThree.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_projection.json.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_publication.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.published_manifest.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/provenance/FILES.original_69d38851.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8020076132.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021437070.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021791986.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021825372.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8022182366.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023812003.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023984612.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024163260.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024215159.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025133088.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025677939.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025794718.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026850786.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026966977.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8027106639.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028052811.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028517415.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8030466449.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.independent_source_review.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.original_source_scope_audit.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/pinned_main_absence_evidence.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTenGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTwoGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixObstruction/Bridge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Arithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/CarryFlipArithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Charge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Dynamics.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkCuts.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkMass.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRootOne.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRotation.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail914.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/FrontierZeroCycle.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootPenultimate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootTerminalFour.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparsePrefixCharge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseRoot.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseThree.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/PeriodicCapReturn/RightExterior.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SOURCE_SCOPE.original_dd05088f.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SpatialThreeCharge.draft0001.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/source_manifest.original_dd05088f.json.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/PRIOR_OUTCOMES.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/RIGHT_REPAIR_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/blocked_51599167361/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/actual_artifact.zip\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/SOURCE_SCOPE.original_f7f2af8c.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/source_manifest.original_f7f2af8c.json.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/GLUING_CHECK.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/complete_run.zip\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/full_job.log\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/diagnostic_function_body.js.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/REPAIR.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/failed_51604626425/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Core.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Cut0.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Cut1.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Cut2.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Data.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/MANIFEST.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/control.py\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/diagnostic.js\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/diagnostic.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/ADDITIVE_IMPORT_CLOSURE.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/FILES.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/SOURCE_SCOPE_AUDIT.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/endpoint_modules.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Finite.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Windows.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.receipt.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/base_metadata_revision_readback.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/original_recovery_blob_88e81cf8.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Finite.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Windows.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/PeriodicCapReturn/RightRoot114.lean.txt\",\"results/PeriodicCapRightExterior.md\",\"results/PeriodicCapRightRootEight.md\",\"results/PeriodicCapRightRootSixteen.md\",\"results/PeriodicCapSpatialThreeCharge.md\",\"results/PeriodicCapSpatialThreeLeftCharge.md\"],\"workflow_merge_added_inputs\":{\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\":\"7aa0384d1aaba9d40dbfc6be36421694f5177e82\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\":\"6ccd3ba8193b314430f74b14015a1d7478b7d4ec\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\":\"3598bb6dc78313b4b5a23a4ab8521cf87ad91a24\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\":\"2c5a2569a6a2ee2ba15cd5ecc4bbcfd46e94f9c8\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\":\"9fb49821cc1b0c60871e7fcf28afbc17172aa28d\",\"lean/P196/NeutralNineCap/Arithmetic.lean\":\"94ee70a827fda60b24405a7e6e038ce1cdfcc999\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\":\"63a071d62c5a5077516a909e07643be7550fd37e\",\"lean/P196/NeutralNineCap/Charge.lean\":\"e3af1ccad111487e34ed7ca084533cfaea864fa3\",\"lean/P196/NeutralNineCap/Dynamics.lean\":\"0c6a22253c13786f72968795f5b423607bbd7116\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\":\"9a6bbc690d1989b994cef6b0f02b7137690775ae\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\":\"e71087ebafac3d27bc0b860e5ee80aae0ca4043a\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\":\"0e966e41a96b7e203c279cc1a9c5e7671523aeb0\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\":\"0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\":\"83af0d2c866f8df3693ef71051b9da20eb903d06\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\":\"0343ebb35921dcb723a422dd47e8b2591e0e81d6\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\":\"0f285f8108cc0a45bdd678044e4465006744386f\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\":\"2b4fdfb7a0d6437f8db24b16021dcafcfb93d525\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\":\"5005d2916effffe2088b5aac7304f82557a9b3f2\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\":\"1650be9807e1bf7407e981c04ac883f55b860c6c\",\"lean/P196/NeutralNineCap/SparseRoot.lean\":\"3715e1003947943f1d7ec2435ee38fd70adeaf1e\",\"lean/P196/NeutralNineCap/SparseThree.lean\":\"9446126e4923299943ec15450f821643ec2d8b12\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\":\"b11aeca959f5da7cb7ca3a9b1260ee88fd6fadf6\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\":\"17de3db503e61f44fb35b6f622f86c3dc03bc725\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\":\"e9817cdcf9d9ba2e85a99f382acd3f5a24cf12ca\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Core.lean\":\"427ff5e3accc6a3b754cec6b8c2517f842af4bc9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut0.lean\":\"93ef5f0c4d9eec37f3c878dab85e7fcd729d788d\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut1.lean\":\"41a7ba187a9d992ca514a5c388b14ebf3844b7c9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut2.lean\":\"515ffdcd0b93d6ca6f681a559284ffea0dbaaf9c\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Data.lean\":\"9364a7b21bb2adb524622149e9c2d90483601109\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\":\"5c6fd03e7f570a90509b36cc971d8e5edcbd9dde\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\":\"fbe554774549003f253f187b32743cdc35416033\",\"lean/registry.d/PeriodicCapRightExterior.json\":\"ef13f8f5e690a6a343703ce4ffa6fac5a073be7c\",\"lean/registry.d/PeriodicCapRightRootEight.json\":\"c083ae3545ef63738b3357a454edcfc82c69dd80\",\"lean/registry.d/PeriodicCapRightRootSixteen.json\":\"96214a3c1c365bdcb6991c24ae2604413f029e0f\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\":\"b2fdb3b147d40b04161faca7a1ef2ac471dbca56\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\":\"75d991de2710b662577e1f2131d87e156c762327\"},\"report_added_to_base\":{\"lean/P196/FoldedDFAMonitor/DFAStatePadding.lean\":\"d1dd5452e451ac045e6b7842899a2e30971aa1f2\",\"lean/registry.d/Actual196DFAStatePadding.json\":\"6f21c9714466f6601e69c4a5397b989f60b2d790\"},\"preparation_chain\":[{\"source_commit\":\"5edea033ad98afa524aae8eb06ec28d995153e7c\",\"source_parents\":[\"4b360679b5a4cfc870460edbc39c72459e67ca2d\",\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\"],\"added_inputs\":{\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\":\"7aa0384d1aaba9d40dbfc6be36421694f5177e82\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\":\"6ccd3ba8193b314430f74b14015a1d7478b7d4ec\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\":\"3598bb6dc78313b4b5a23a4ab8521cf87ad91a24\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\":\"2c5a2569a6a2ee2ba15cd5ecc4bbcfd46e94f9c8\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\":\"9fb49821cc1b0c60871e7fcf28afbc17172aa28d\",\"lean/P196/NeutralNineCap/Arithmetic.lean\":\"94ee70a827fda60b24405a7e6e038ce1cdfcc999\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\":\"63a071d62c5a5077516a909e07643be7550fd37e\",\"lean/P196/NeutralNineCap/Charge.lean\":\"e3af1ccad111487e34ed7ca084533cfaea864fa3\",\"lean/P196/NeutralNineCap/Dynamics.lean\":\"0c6a22253c13786f72968795f5b423607bbd7116\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\":\"9a6bbc690d1989b994cef6b0f02b7137690775ae\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\":\"e71087ebafac3d27bc0b860e5ee80aae0ca4043a\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\":\"0e966e41a96b7e203c279cc1a9c5e7671523aeb0\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\":\"0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\":\"83af0d2c866f8df3693ef71051b9da20eb903d06\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\":\"0343ebb35921dcb723a422dd47e8b2591e0e81d6\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\":\"0f285f8108cc0a45bdd678044e4465006744386f\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\":\"2b4fdfb7a0d6437f8db24b16021dcafcfb93d525\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\":\"5005d2916effffe2088b5aac7304f82557a9b3f2\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\":\"1650be9807e1bf7407e981c04ac883f55b860c6c\",\"lean/P196/NeutralNineCap/SparseRoot.lean\":\"3715e1003947943f1d7ec2435ee38fd70adeaf1e\",\"lean/P196/NeutralNineCap/SparseThree.lean\":\"9446126e4923299943ec15450f821643ec2d8b12\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\":\"b11aeca959f5da7cb7ca3a9b1260ee88fd6fadf6\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\":\"17de3db503e61f44fb35b6f622f86c3dc03bc725\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\":\"e9817cdcf9d9ba2e85a99f382acd3f5a24cf12ca\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Core.lean\":\"427ff5e3accc6a3b754cec6b8c2517f842af4bc9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut0.lean\":\"93ef5f0c4d9eec37f3c878dab85e7fcd729d788d\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut1.lean\":\"41a7ba187a9d992ca514a5c388b14ebf3844b7c9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut2.lean\":\"515ffdcd0b93d6ca6f681a559284ffea0dbaaf9c\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Data.lean\":\"9364a7b21bb2adb524622149e9c2d90483601109\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\":\"5c6fd03e7f570a90509b36cc971d8e5edcbd9dde\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\":\"fbe554774549003f253f187b32743cdc35416033\",\"lean/registry.d/PeriodicCapRightExterior.json\":\"ef13f8f5e690a6a343703ce4ffa6fac5a073be7c\",\"lean/registry.d/PeriodicCapRightRootEight.json\":\"c083ae3545ef63738b3357a454edcfc82c69dd80\",\"lean/registry.d/PeriodicCapRightRootSixteen.json\":\"96214a3c1c365bdcb6991c24ae2604413f029e0f\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\":\"b2fdb3b147d40b04161faca7a1ef2ac471dbca56\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\":\"75d991de2710b662577e1f2131d87e156c762327\"},\"changed_paths\":[\".github/workflows/research-f86-right-exterior-repair3.yml\",\".github/workflows/research-f86-spatial-three-charges-repair.yml\",\".github/workflows/research-f86-spatial-three-right-root-eight-repair.yml\",\".github/workflows/research-f86-spatial-three-right-root-sixteen.yml\",\"docs/ARCHIVE_CONTENTS.md\",\"docs/ARCHIVE_VERIFICATION.md\",\"docs/CURRENT_STATE.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/REFERENCE_DISPOSITIONS.json\",\"docs/RESEARCH_GUIDE.md\",\"docs/RESEARCH_INDEX.md\",\"docs/VERIFICATION.md\",\"docs/audit/ARCHIVED_LEAN.md\",\"docs/audit/archive_collection_17.json\",\"docs/audit/checkpoint_audit.json\",\"docs/audit/reference_audit.json\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"docs/verification_evidence.json\",\"lean/P196/N228RootSuffixCarry/Root114Finite.lean\",\"lean/P196/N228RootSuffixCarry/Root114Windows.lean\",\"lean/P196/N228RootSuffixCarry/RootTenGate.lean\",\"lean/P196/N228RootSuffixCarry/RootTwoGate.lean\",\"lean/P196/N228RootSuffixObstruction/Bridge.lean\",\"lean/P196/NeutralNineCap/Arithmetic.lean\",\"lean/P196/NeutralNineCap/CarryFlipArithmetic.lean\",\"lean/P196/NeutralNineCap/Charge.lean\",\"lean/P196/NeutralNineCap/Dynamics.lean\",\"lean/P196/NeutralNineCap/EightBulkCuts.lean\",\"lean/P196/NeutralNineCap/EightBulkMass.lean\",\"lean/P196/NeutralNineCap/EightBulkRootOne.lean\",\"lean/P196/NeutralNineCap/EightBulkRotation.lean\",\"lean/P196/NeutralNineCap/EightBulkTail.lean\",\"lean/P196/NeutralNineCap/EightBulkTail914.lean\",\"lean/P196/NeutralNineCap/FrontierZeroCycle.lean\",\"lean/P196/NeutralNineCap/RootPenultimate.lean\",\"lean/P196/NeutralNineCap/RootTerminalFour.lean\",\"lean/P196/NeutralNineCap/SparsePrefixCharge.lean\",\"lean/P196/NeutralNineCap/SparseRoot.lean\",\"lean/P196/NeutralNineCap/SparseThree.lean\",\"lean/P196/PeriodicCapReturn/RightExterior.lean\",\"lean/P196/PeriodicCapReturn/RightRoot114.lean\",\"lean/P196/PeriodicCapReturn/RightRootEight.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Core.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut0.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut1.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut2.lean\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Data.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean\",\"lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean\",\"lean/registry.d/PeriodicCapRightExterior.json\",\"lean/registry.d/PeriodicCapRightRootEight.json\",\"lean/registry.d/PeriodicCapRightRootSixteen.json\",\"lean/registry.d/PeriodicCapSpatialThreeCharge.json\",\"lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json\",\"research/checkpoints/f86-right-exterior-20261224/README.md\",\"research/checkpoints/f86-right-exterior-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-20261224/ownership_audit.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/README.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51596552226/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/failure_receipt.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/failed_51598355068/runner_job.log\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_note.md\",\"research/checkpoints/f86-right-exterior-repair2-20261224/historical_publication/RootTwoGate.original_registry.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_bootstrap_review.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/original_intake.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/reference_repair.json\",\"research/checkpoints/f86-right-exterior-repair2-20261224/storage_repair.json\",\"research/checkpoints/f86-right-exterior-repair3-20261224/build_capture.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/control.py\",\"research/checkpoints/f86-right-exterior-repair3-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/FILES.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/INDEPENDENT_INTAKE_REVIEW.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/METADATA_REVISION.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/endpoint_modules.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Charge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.Dynamics.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkCuts.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkMass.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRootOne.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkRotation.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.EightBulkTail914.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.FrontierZeroCycle.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootPenultimate.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.RootTerminalFour.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparsePrefixCharge.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseRoot.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/P196.NeutralNineCap.SparseThree.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_projection.json.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.original_publication.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/existing_verification/RootTenGate.published_manifest.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/intake.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/provenance/FILES.original_69d38851.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8020076132.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021437070.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021791986.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8021825372.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8022182366.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023812003.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8023984612.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024163260.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8024215159.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025133088.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025677939.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8025794718.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026850786.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8026966977.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8027106639.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028052811.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8028517415.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/publications/comment_8030466449.md\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.independent_source_review.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/RightExterior.original_source_scope_audit.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/review/pinned_main_absence_evidence.json\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTenGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixCarry/RootTwoGate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/N228RootSuffixObstruction/Bridge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Arithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/CarryFlipArithmetic.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Charge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/Dynamics.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkCuts.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkMass.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRootOne.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkRotation.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/EightBulkTail914.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/FrontierZeroCycle.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootPenultimate.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/RootTerminalFour.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparsePrefixCharge.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseRoot.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/NeutralNineCap/SparseThree.lean.txt\",\"research/checkpoints/f86-right-exterior-source-closure-20261224/sources/P196/PeriodicCapReturn/RightExterior.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SOURCE_SCOPE.original_dd05088f.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/SpatialThreeCharge.draft0001.lean.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/prior/source_manifest.original_dd05088f.json.txt\",\"research/checkpoints/f86-spatial-three-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/PRIOR_OUTCOMES.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/RIGHT_REPAIR_REVIEW.json\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/blocked_51599167361/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/actual_artifact.zip\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/failed_51598557704/full_job.log\",\"research/checkpoints/f86-spatial-three-charges-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/DERIVATION.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/README.md\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/SpatialThreeLeftCharge.lean.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/mechanical_controller_delta.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/ownership_audit.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/SOURCE_SCOPE.original_f7f2af8c.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/prior/source_manifest.original_f7f2af8c.json.txt\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-left-charge-20261224/storage_projection.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEDUP.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/GLUING_CHECK.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SCALAR_DIAGNOSTIC.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/complete_run.zip\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/full_job.log\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/diagnostic_function_body.js.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/source_manifest.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/REPAIR.json\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/control.py\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/failed_51604626425/RightRootEight.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Core.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Cut0.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Cut1.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Cut2.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/DEPENDENCY_PINS.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/Data.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/ENDPOINTS.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/MANIFEST.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/SOURCE_SCOPE.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/build_capture.py\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/control.py\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/diagnostic.js\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/diagnostic.json\",\"research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/intake.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/ADDITIVE_IMPORT_CLOSURE.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/EXACT_READBACK.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/FILES.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/INDEPENDENT_SOURCE_REVIEW.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/README.md\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/SOURCE_SCOPE_AUDIT.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/endpoint_modules.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Finite.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/existing_verification/P196.N228RootSuffixCarry.Root114Windows.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/Root114Gate.receipt.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/base_metadata_revision_readback.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/provenance_only/original_recovery_blob_88e81cf8.json\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Finite.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/N228RootSuffixCarry/Root114Windows.lean.txt\",\"research/checkpoints/f86-spatial-three-right-root114-draft-20261224/sources/P196/PeriodicCapReturn/RightRoot114.lean.txt\",\"results/PeriodicCapRightExterior.md\",\"results/PeriodicCapRightRootEight.md\",\"results/PeriodicCapRightRootSixteen.md\",\"results/PeriodicCapSpatialThreeCharge.md\",\"results/PeriodicCapSpatialThreeLeftCharge.md\"]}],\"publication_commit\":\"f53d96cfc8711d27bf2c3088667bcd0af26a66ed\",\"source_to_publication_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196DFAStatePadding/README.md\",\"reports/research/Actual196DFAStatePadding/canonical_publication_summary.json\",\"reports/research/Actual196DFAStatePadding/verification.json\"]}],\"context_comparisons\":[{\"source_commit\":\"ce36d081720e92d389cb1f49121bef011ff8c33f\",\"base_commit\":\"0917dc08877b51075682104beba7dcd12ceeb643\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...0917dc08877b51075682104beba7dcd12ceeb643\",\"status\":\"ahead\",\"ahead_by\":11,\"behind_by\":0,\"total_commits\":11,\"merge_base\":\"ce36d081720e92d389cb1f49121bef011ff8c33f\",\"complete_changed_paths\":[\".github/actions/verify-archive/action.yml\",\".github/workflows/research-41ada-actual196-anchor-normal-form-n.yml\",\".github/workflows/research-41ada-actual196-anchor-normal-form.yml\",\".github/workflows/research-41ada-actual196-boolean-certificate.yml\",\".github/workflows/research-41ada-actual196-minimum-states.yml\",\".github/workflows/research-41ada-actual196-minimum-twenty-one.yml\",\".github/workflows/research-41ada-actual196-native-samples.yml\",\".github/workflows/research-41ada-actual196-native-suffix-core.yml\",\".github/workflows/research-41ada-actual196-observations.yml\",\".github/workflows/research-41ada-actual196-positive-samples.yml\",\".github/workflows/research-41ada-actual196-query-assignments.yml\",\".github/workflows/research-41ada-actual196-universal-constraint.yml\",\".github/workflows/research-41ada-canonical-certificate-completeness.yml\",\".github/workflows/research-41ada-native-cnf-clause-completeness.yml\",\".github/workflows/research-41ada-native-encoding-closure-completeness.yml\",\".github/workflows/research-41ada-native-encoding-safety-completeness.yml\",\".github/workflows/research-41ada-native-vendor-closure-completeness.yml\",\".github/workflows/research-4363-outer-joint53-61.yml\",\".github/workflows/research-4363-outer-second53-57.yml\",\".github/workflows/research-4363-outer-third49.yml\",\".github/workflows/research-4363-outer-third51.yml\",\".github/workflows/research-4363-t240-acceptance.yml\",\".github/workflows/research-4363-t240-charge-quotient.yml\",\".github/workflows/research-4363-t240-fifth-domains.yml\",\".github/workflows/research-4363-t240-fifth-physical.yml\",\".github/workflows/research-4363-t240-fifth-rank.yml\",\".github/workflows/research-4363-t240-fourth-column.yml\",\".github/workflows/research-4363-t240-inner-publication.yml\",\".github/workflows/research-4363-t240-paired-domains.yml\",\".github/workflows/research-4363-t240-scalar-suffix.yml\",\".github/workflows/research-4363-t72-publication.yml\",\".github/workflows/research-4363-w20-gauge-publication.yml\",\".github/workflows/research-4363-w20-mass-publication.yml\",\".github/workflows/research-4363-w20-phase-mass.yml\",\".github/workflows/verify-archives.yml\",\".github/workflows/verify.yml\",\"AGENTS.md\",\"README.md\",\"docs/ARCHIVE_VERIFICATION.md\",\"docs/CURRENT_STATE.md\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/GITHUB_REFERENCE_AUDIT.json\",\"docs/MAINTENANCE.md\",\"docs/PRESERVATION.md\",\"docs/RESEARCH_GUIDE.md\",\"docs/VERIFICATION.md\",\"docs/audit/active_full_92af_verification.json\",\"docs/audit/checkpoint_audit.json\",\"docs/audit/checkpoint_inventory.tsv\",\"docs/audit/concurrent_publication_binding.json\",\"docs/audit/concurrent_publication_sources.json\",\"docs/audit/current_head_extension_binding.json\",\"docs/audit/current_head_extension_sources.json\",\"docs/audit/end_head_intake_binding.json\",\"docs/audit/end_head_intake_sources.json\",\"docs/audit/external_links.tsv\",\"docs/audit/final_concurrent_intake_binding.json\",\"docs/audit/final_concurrent_intake_sources.json\",\"docs/audit/final_intake_binding.json\",\"docs/audit/final_intake_sources.json\",\"docs/audit/frozen_source_map.tsv\",\"docs/audit/head_reconciliation_binding.json\",\"docs/audit/head_reconciliation_sources.json\",\"docs/audit/latest_publication_binding.json\",\"docs/audit/latest_publication_sources.json\",\"docs/audit/maintenance_intake_binding.json\",\"docs/audit/maintenance_intake_sources.json\",\"docs/audit/post_review_intake.json\",\"docs/audit/post_review_proof_binding.json\",\"docs/audit/preservation_changes.json\",\"docs/audit/publication_current_binding.json\",\"docs/audit/publication_current_sources.json\",\"docs/audit/publication_tail_binding.json\",\"docs/audit/publication_tail_sources.json\",\"docs/audit/reference_audit.json\",\"docs/catalog/coverage_annotations.json\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"docs/verification_evidence.json\",\"reports/W20ScalarT240OuterJoint53To61.md\",\"reports/W20ScalarT240OuterThird49.md\",\"reports/research/Actual196PositiveSampleProvenance/README.md\",\"reports/research/Actual196TwentyOneQueryAssignments/README.md\",\"reports/research/F86CapStructuralRepair2/verification.json\",\"reports/research/NativeCNFClauseCompleteness/README.md\",\"reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json\",\"reports/research/NativeCNFClauseCompleteness/verification.json\",\"reports/research/PeriodicCapReturn/verification.json\",\"reports/research/PeriodicCapReturn/verification_round_0001.json\",\"reports/research/PeriodicCapReturn/verification_round_0002.json\",\"research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md\",\"research/checkpoints/4363-outer-third49/CHECKPOINT.md\",\"research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md\",\"research/checkpoints/f86-cap-structural-repair2-20261224/control.py\",\"research/checkpoints/f86-periodic-return-20261224/README.md\",\"research/checkpoints/f86-root-pair-two-20261224/README.md\",\"results/PeriodicCapReturn.md\",\"results/UniformLeftRootPairTwo.md\",\"tools/archive_k7c003_diagnostic.py\",\"tools/archive_serial_profile.py\",\"tools/audit_checkpoints.py\",\"tools/test_archive_serial_action.py\",\"tools/test_archive_serial_profile.py\",\"tools/test_audit_checkpoints.py\"]}],\"added_input_git_blob_sha1\":{\"lean/P196/FoldedDFAMonitor/DFAStatePadding.lean\":\"d1dd5452e451ac045e6b7842899a2e30971aa1f2\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Core.lean\":\"427ff5e3accc6a3b754cec6b8c2517f842af4bc9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut0.lean\":\"93ef5f0c4d9eec37f3c878dab85e7fcd729d788d\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut1.lean\":\"41a7ba187a9d992ca514a5c388b14ebf3844b7c9\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Cut2.lean\":\"515ffdcd0b93d6ca6f681a559284ffea0dbaaf9c\",\"lean/P196/PeriodicCapReturn/RightRootSixteen/Data.lean\":\"9364a7b21bb2adb524622149e9c2d90483601109\",\"lean/registry.d/Actual196DFAStatePadding.json\":\"6f21c9714466f6601e69c4a5397b989f60b2d790\",\"lean/registry.d/PeriodicCapRightRootSixteen.json\":\"96214a3c1c365bdcb6991c24ae2604413f029e0f\"},\"exact_upstream_adapters\":{\"reports/research/Actual196PositiveSampleProvenance/publication_manifest.json\":\"7b2154f7d847320b440546fe8dd63d4aeb84c32e\",\"reports/research/Actual196PositiveSampleProvenance/schema-binding.json\":\"c649e7eda2ff7d3997535d425001ccc47fb6f8b2\",\"reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json\":\"eef76f55a467695bb171c72c833521e5bd44ba5b\",\"reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json\":\"f7a806414d8fd2790be313ce855c11d1fbe140f6\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json\":\"0edf07fedb109e64283782ba330472757a65f780\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json\":\"664d9463ebfa4063876989f49dc66daab61e62f9\",\"reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json\":\"5e3fe78cd0c678fb9bd4081b01e9081a0ee0169c\",\"research/checkpoints/4363-t240-fifth/verify-labelled21-manifest-bindings.py\":\"3accbdbc2d826ef73ed58b9cf619be029b70cb75\",\"research/checkpoints/4363-t240-fifth/verify-positive-manifest-binding.py\":\"a6c6747a9d0aedb94459aaa9cdff397f01b62cca\",\"reports/research/Actual196NativeSuffixCore/publication_manifest.json\":\"16f0ad70c731a032ef3e8cacca54b50dd5aa7c48\",\"reports/research/Actual196NativeSuffixCore/source_history/publication_manifest.json.before.txt\":\"f2f20642418742bb2484e40fe517cfc67236e886\",\"reports/research/Actual196NativeSuffixCore/source_history/source_manifest.json.before.txt\":\"970e8b87b713fe431d650fe709b81528d8c3a4c0\",\"reports/research/Actual196NativeSuffixCore/source_manifest.json\":\"06be8e23ef4bdaaba756c2f299bad48752d388a5\",\"reports/research/Actual196AnchorNormalForm/source_manifest.json\":\"cbf2310671e5d1a334d738931756f90445341122\",\"reports/research/Actual196AnchorNormalForm/publication_manifest.json\":\"722f73f2a6752f39fc441b6646dc0561c26a3dae\",\"reports/research/Actual196AnchorNormalFormN/source_manifest.json\":\"d1414612398950b531dbb910c9d6c50032dcc792\",\"reports/research/Actual196AnchorNormalFormN/publication_manifest.json\":\"37ab7c6756657583c790b81da9f0d6a831dca82a\",\"reports/research/NativeEncodingClosureCompleteness/source_manifest.json\":\"16ac091b57f0b90c6654915d5c4391f8bfa5f77d\",\"reports/research/NativeEncodingClosureCompleteness/publication_manifest.json\":\"cb637fcd9a1c70cbf6534c251c48076fb0de8950\",\"reports/research/NativeEncodingSafetyCompleteness/source_manifest.json\":\"73fa6a8b645226683350ba1affe72bbc39aef746\",\"reports/research/NativeEncodingSafetyCompleteness/publication_manifest.json\":\"1df7594ab3a0af5e9245e213e9b2ad4a361969b5\",\"reports/research/CanonicalBooleanCertificateCompleteness/source_manifest.json\":\"a33625e592141e92900c37e8cdf8d6b6ac316f6d\",\"reports/research/CanonicalBooleanCertificateCompleteness/publication_manifest.json\":\"22230bd86b0d3bb8c3ef4142e1bd4fb208911840\",\"reports/research/NativeVendorClosureCompleteness/source_manifest.json\":\"93831fcac55fc0ad385f569d3d0e169ef3e2959b\",\"reports/research/NativeVendorClosureCompleteness/publication_manifest.json\":\"a9e0009f846dbd80fd923ee3069c3d8f5696d43d\",\"reports/research/NativeCNFClauseCompleteness/source_manifest.json\":\"7e566f6c06a4903ecaad533a8b3b5730e9d095f6\",\"reports/research/NativeCNFClauseCompleteness/publication_manifest.json\":\"d1cf9475b9322b66ecc886d90a26a35bcb062f08\",\"reports/research/Actual196DFAStatePadding/publication_manifest.json\":\"9f6f8cdecfa4d05006da723bd8e512dc5846c60e\",\"reports/research/Actual196DFAStatePadding/source_manifest.json\":\"7dc47a7c69be0ad66c6076ae3c54c42af4db6aae\"},\"historical_original_reports\":[{\"id\":\"right_eight\",\"path\":\"reports/research/PeriodicCapRightRootEight/verification.json\",\"git_blob_sha1\":\"88dd21984588446c593d488a5c226730f7e49755\",\"sha256\":\"674c8e03ae0a3ede6a00875e81141b6c23baeb92614e62768f4f9e9092f00549\"},{\"id\":\"padding\",\"path\":\"reports/research/Actual196DFAStatePadding/verification.json\",\"git_blob_sha1\":\"f81d180c3f0c523c41f6d318ac03ea961e27a831\",\"sha256\":\"6b22459d44ca710e226218823c89e209e04431bebb00b16cfeb98e954ee1b082\"}],\"no_new_lean_execution\":true,\"organization_integration_base\":\"7d065a56f6981071d3ab5eb68a46da8ff37d3c42\",\"historical_executions\":[],\"prior_failure_files\":{\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/complete_run.zip\":\"0f3f5429e5f133761d44d5a130263ca7b619524b\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/full_job.log\":\"e074f39388a77c54827d54bbc31719683873ec83\",\"research/checkpoints/f86-spatial-three-right-root-eight-20261224/actual51604626425_1/manifest.json\":\"3b06d09547dc2f4ea1c00194a62520f1d5161192\",\"research/checkpoints/f86-spatial-three-right-root-eight-repair-20261224/failed_51604626425/RightRootEight.lean.txt\":\"26e8b39b8858f93259a88b7186e37fa0178af17f\",\"reports/research/Actual196DFAStatePadding/failed_preflight_0001/incident.json\":\"3a86fe35a9a0f7592a5d1bdd022a889beac87e84\",\"reports/research/Actual196DFAStatePadding/failed_preflight_0001/independent_review.json\":\"2c629779fbeeeed6e7d35fe1ca274f943e42287a\",\"reports/research/Actual196DFAStatePadding/failed_preflight_0001/job.log\":\"7725a26aec96d19f9245719dcf8cf48d9dca424f\",\"reports/research/Actual196DFAStatePadding/failed_preflight_0001/publication_manifest.json.txt\":\"2d5e04f1bb597ab42b253c9c5a45643833a2a425\",\"reports/research/Actual196DFAStatePadding/failed_preflight_0001/source_manifest.json.txt\":\"afdf81a59f3f61d2eb492a389b43fc74b6755eae\"}}")
CONFIG_TESTS = "\nclass PinnedF53ConfigurationTests(unittest.TestCase):\n    def test_exact_previous_union_is_retained_before_two_original_scopes(self):\n        retained=checker.RETAINED_9FF_DEFAULT_EXTENSIONS\n        self.assertEqual(len(retained),13)\n        self.assertEqual(retained[-1],\"reports/research/PeriodicCapRightRootEight/verification.json\")\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[:12],retained[:12])\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[12:],(\n            \"reports/research/PeriodicCapRightRootSixteen/verification.json\",\n            \"reports/research/Actual196DFAStatePadding/verification.json\"))\n\n    def test_sixteen_retains_its_actual_changed0917_scope(self):\n        pin=checker.PINNED_METADATA_REPORTS[\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\"]\n        self.assertEqual(pin[\"report_base\"],\"0917dc08877b51075682104beba7dcd12ceeb643\")\n        self.assertEqual(pin[\"report_sha256\"],\"c3f15fdfcf56f9ce097116e68b424bc4ebff0800fdb842a59e119e774395026f\")\n        self.assertEqual(pin[\"patches\"],[\"PeriodicCapGluing\"])\n\n    def test_padding_extends_the_exact_final_sixteen_source(self):\n        pin=checker.PINNED_METADATA_REPORTS[\"5edea033ad98afa524aae8eb06ec28d995153e7c\"]\n        self.assertEqual(pin[\"report_base\"],\"2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df\")\n        self.assertEqual(pin[\"report_sha256\"],\"6b22459d44ca710e226218823c89e209e04431bebb00b16cfeb98e954ee1b082\")\n        self.assertEqual(pin[\"patches\"],[\"PeriodicCapGluing\"])\n        self.assertEqual(pin[\"current_scoped_inputs_fingerprint_sha256\"],\n                         \"e150e2026cef485069ba723bbcaca9e3ed049c8fbd4af62b353a834af6c46a3f\")\n\n    def test_prior_successful_9ff_scope_pin_is_not_discarded(self):\n        pin=checker.PINNED_METADATA_REPORTS[\"9ff57c54751da220f1d2b1bac9e7774ccca7d0e6\"]\n        self.assertEqual(pin[\"report_base\"],\"0917dc08877b51075682104beba7dcd12ceeb643\")\n        self.assertEqual(pin[\"report_sha256\"],\"674c8e03ae0a3ede6a00875e81141b6c23baeb92614e62768f4f9e9092f00549\")\n"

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
    if "/" in basename:
        require(basename in members,"Exact artifact member is absent: "+basename)
        return basename,members[basename]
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
            "61d53a25c498301a90fae0fdddae1e5d2157861bff05af1f296bea2d8039ad42"),
        "lean_input_manifest.json": (
            "docs/audit/lean_input_manifest.json",
            "c7ba1ab82821ae49ae2a838c5ab35aa4aef89c305ed0073f5a199d05af0df2ca"),
        "composition_validation.json": (
            "docs/audit/current_composition_validation.json",
            "d42f73faafc3e6e2cc35daf8fdbb216b2758366233ce41a37f5b3232919a1d8e"),
    }
    result = {}
    for name, (path, digest) in expected.items():
        body = path_at(ROOT, path).read_bytes()
        require(sha256(body) == digest, "Accepted 9ff metadata changed: " + path)
        result[name] = body
    return result


def validate_consumed_context(source_inputs,base_inputs,source_tools,base_tools):
    require(source_inputs == base_inputs, "Organization context changed a mathematical input")
    require(source_tools == base_tools and set(source_tools) == {"verify.py","lean_source.py"},
            "Organization context changed a canonical verification tool")

def validate_merge_envelope(record,members,report=None):
    if record["id"]=="padding":
        require(report is not None,"Padding artifact requires its exact report")
        result=validate_exported_objects(record,members,report)
        require(parents(record["source_commit"])==record["source_parents"]
                and git("rev-parse",record["source_commit"]+"^{tree}").decode().strip()==record["source_tree"],
                "Padding reconciled source tree/parents differ")
        documentation_paths(record["source_to_publication_paths"])
        require(sorted(git("diff","--name-only",record["source_commit"],
                           record["publication_commit"]).decode().splitlines())
                ==sorted(record["source_to_publication_paths"])
                and mapping(record["source_commit"])==mapping(record["publication_commit"]),
                "Padding publication changed mathematical inputs or unrecorded paths")
        result["publication_commit"]=record["publication_commit"]
        result["publication_is_original_successful_workflow_step"]=True
        return result
    require(record["id"]=="right_sixteen" and record["round_prefix"]=="round_0002",
            "Unsupported original merge envelope")
    prefix=record["round_prefix"]+"/"
    source=json.loads(members[prefix+"source_receipt.json"])
    publication=json.loads(members[prefix+"publication_receipt.json"])
    require(json.loads(members["publication_receipt.json"])==publication,
            "Round and final publication receipts disagree")
    require(source["status"]=="SOURCE_PREPARED_GATE_NOT_YET_RUN"
            and source["commit"]==record["source_commit"]
            and source["tree"]==record["source_tree"]
            and source["base"]==record["base"] and source["common"]==record["common"]
            and source["round"]==2 and source["bootstrap"]==record["run"]["head_sha"]
            and source["main_before_gate"]==record["main_before_gate"]
            and source["parents"]==record["source_parents"],
            "Exact original pre-gate checkout receipt differs")
    require(parents(record["source_commit"])==record["source_parents"]
            and git("rev-parse",record["source_commit"]+"^{tree}").decode().strip()==record["source_tree"],
            "Original source tree/parents differ from its receipt")
    require(publication["status"]=="PUSH_SUCCEEDED_READBACK_MATCH"
            and publication["commit"]==publication["readback"]==record["source_commit"]
            and publication["expected_previous"]==record["main_before_gate"]
            and publication["report_sha256"]==record["report_sha256"]
            and publication["force"] is False,
            "Original successful source publication receipt differs")
    workflow=record["run"]["path"]
    expected=git("show",record["source_commit"]+":"+workflow)
    require(git_blob(expected)==record["workflow_blob"]
            and git("show",record["run"]["head_sha"]+":"+workflow)==expected,
            "Original workflow/source preparation differs")
    bundle=json.loads(members[prefix+"bundle_receipt.json"])
    bundle_raw=members[prefix+"checked_source.bundle"]
    require(bundle["sha256"]==sha256(bundle_raw) and bundle["bytes"]==len(bundle_raw)
            and bundle["head"]==record["source_commit"] and bundle["prerequisite"]==record["base"],
            "Original source bundle hash differs")
    import check_composed_evidence as checker
    prior=json.loads(members["round_0001/verification.json"])
    checker.validate_phases(prior,"historical-sixteen-round-one")
    require(prior["source_commit"]==record["preparation_chain"][0]["source_commit"]
            and prior["base"]==record["base"] and prior["mode"]=="changed"
            and len(prior["requested_build_modules"])==30
            and len(prior["requested_audit_projects"])==4
            and prior["phases"]["axioms"]["endpoint_entries_checked"]==24
            and prior["phases"]["kernel_replay"]["requested_replay_count"]==30
            and prior["phases"]["kernel_replay"]["accepted_unchanged_count"]==0,
            "Historical successful first-round scope differs")
    marker="ALL CHECKS PASSED (changed files only, against "+record["base"]+")"
    require(marker in members["round_0001/verification.log"].decode().splitlines(),
            "Historical successful first-round marker absent")
    firstpub=json.loads(members["round_0001/publication_receipt.json"])
    require(firstpub["status"]=="NOT_PUSHED_MAIN_ADVANCED"
            and firstpub["commit"]==prior["source_commit"]
            and firstpub["observed_main"]==record["main_before_gate"],
            "Historical first-round publication outcome differs")
    require(all(report["source_modules_sha256"].get(k)==v for k,v in prior["source_modules_sha256"].items())
            and set(prior["phases"]["kernel_replay"]["accepted_module_keys"])
                <=set(report["phases"]["kernel_replay"]["accepted_module_keys"]),
            "Final original round changed a prior source or omitted an accepted module")
    return {"source_receipt":source,"publication_receipt":publication,
            "source_bundle_sha256":sha256(bundle_raw),
            "prebuild":json.loads(members[prefix+"full_build_receipt.json"]),
            "prebuild_is_not_canonical_acceptance":True,
            "preceding_round":{"source_commit":prior["source_commit"],"report_member":"round_0001/verification.json",
                "report_sha256":sha256(members["round_0001/verification.json"]),
                "counts":{"selected_modules":30,"audited_projects":4,"endpoint_entries":24,
                          "fresh_replays":30,"cached_replay_keys":0},
                "publication_receipt":firstpub,"counted_as_separate_current_execution":False}}

def metadata_base_context(context,report,snap,e,old_manifest):
    source,base=context["source_commit"],context["base_commit"]
    require(report["source_commit"]==source and context["status"]=="ahead"
            and context["merge_base"]==source and context["behind_by"]==0
            and context["ahead_by"]==context["total_commits"]==11,
            "Organization context has an unexpected exact topology")
    require(len(context["complete_changed_paths"])==107
            and sorted(git("diff","--name-only",source,base).decode().splitlines())
            == sorted(context["complete_changed_paths"]),
            "Organization context complete path comparison differs")
    tools=("verify.py","lean_source.py")
    validate_consumed_context(mapping(source),mapping(base),
        {p:git("show",source+":tools/"+p) for p in tools},
        {p:git("show",base+":tools/"+p) for p in tools})
    for p in tools:
        require(git("show",source+":tools/"+p)==(ROOT/"tools"/p).read_bytes(),
                "Original canonical tool differs from current source")
    scoped=old_manifest["input_git_blob_sha1"]
    raw=mapping(source)
    edit=e.PINNED_REGISTRY_SCOPE_EDITS["PeriodicCapGluing"]
    require({p:raw.get(p) for p in set(raw)|set(scoped) if raw.get(p)!=scoped.get(p)}
            == {edit["path"]:edit["original_blob"]}
            and scoped[edit["path"]]==edit["current_blob"],
            "Earlier scoped/raw input maps differ outside the approved scope")
    result={
        "kind":"pinned-complete-input-map-prose-only",
        "source_commit":source,"base_commit":base,
        **{k:report[k] for k in ("source_tree_sha256","registry_sha256",
            "verification_script_sha256","verification_support_sha256")},
        "source_input_scope":"validated-current-scoped-metadata",
        "source_input_count":len(scoped),"source_inputs_fingerprint_sha256":e.fingerprint(scoped),
        "reported_source_input_count":len(raw),"reported_source_inputs_fingerprint_sha256":e.fingerprint(raw),
        "base_input_count":len(raw),"base_inputs_fingerprint_sha256":e.fingerprint(raw),
        "changed_inputs":{edit["path"]:{"source_blob":edit["current_blob"],"base_blob":edit["original_blob"]}},
        "reported_source_to_base_changes":{},
        "source_lean_tree":git("rev-parse",source+":lean").decode().strip(),
        "base_lean_tree":git("rev-parse",base+":lean").decode().strip(),
        "git_comparison":context,
        "note":"The raw previous report and original changed-mode base have identical complete mathematical input maps and canonical verifier/helper bytes. Organization tools differ and remain listed; no documentation-only shortcut is claimed. The separately validated current scope differs only by the exact approved PeriodicCapGluing prose string.",
    }
    require(result["source_input_count"]==result["base_input_count"]==7126,
            "Earlier complete input universe differs")
    return result


def consolidated_extension_paths(paths,expected_last,replacement):
    require(paths and paths[-1]==expected_last,"Wrong preceding cohort for consolidation")
    require(replacement not in paths,"Consolidated gate duplicates an earlier cohort")
    return tuple(paths[:-1])+(replacement,)


def check_chain_topology(head,source,stages):
    require(isinstance(stages,list) and 1<=len(stages)<=2,"Unexpected preparation chain length")
    prior=head
    seen=set()
    for stage in stages:
        ps=stage["source_parents"]
        require(len(ps)==2 and ps[0]==prior and stage["source_commit"] not in seen,
                "Preparation chain is not the exact ordered main reconciliation")
        require(stage["source_commit"] not in ps and len(set(ps))==2,
                "Preparation chain has a self-parent or duplicate parent")
        seen.add(stage["source_commit"]);prior=stage["source_commit"]
    require(prior==source,"Preparation chain does not end at the verified source")

def validate_preparation_chain(record):
    stages=record["preparation_chain"]
    check_chain_topology(record["run"]["head_sha"],record["source_commit"],stages)
    for stage in stages:
        current=stage["source_commit"]
        previous,main=stage["source_parents"]
        require(parents(current)==stage["source_parents"],"Recorded reconciliation parents differ")
        additive_inputs(mapping(previous),mapping(current),stage["added_inputs"])
        require(sorted(git("diff","--name-only",previous,current).decode().splitlines())
                ==sorted(stage["changed_paths"]),"Reconciliation stage has an unrecorded path")
        for tool in ("verify.py","lean_source.py"):
            require(git("show",previous+":tools/"+tool)==git("show",current+":tools/"+tool)
                    ==(ROOT/"tools"/tool).read_bytes(),"Reconciliation altered a canonical tool")
    additive_inputs(mapping(record["run"]["head_sha"]),mapping(record["source_commit"]),
                    record["workflow_merge_added_inputs"])
    additive_inputs(mapping(record["base"]),mapping(record["source_commit"]),
                    record["report_added_to_base"])

def validate_exported_objects(record,members,report):
    name,body=artifact_member(members,"accepted_objects.json")
    prefix=PurePosixPath(name).parent
    exported=json.loads(body)
    require(exported["schema"]=="p196-dfa-padding-accepted-objects-v1"
            and exported["source_commit"]==report["source_commit"]
            and exported["report_sha256"]==record["report_sha256"],
            "Accepted object source/report binding differs")
    toolchain=members[(prefix/"lean-toolchain").as_posix()]
    require(sha256(toolchain)==exported["toolchain_sha256"]
            and toolchain.decode().strip()==report["toolchain"],
            "Accepted object toolchain differs")
    keys=report["phases"]["kernel_replay"]["accepted_module_keys"]
    rows=exported["modules"]
    require(isinstance(rows,list) and len(rows)==len(keys)==1
            and [row["module"] for row in rows]==sorted(keys),
            "Accepted object module universe differs")
    for row in rows:
        module=row["module"]
        labels=set(row["files"])
        require(labels in ({"source.lean","module.olean"},
                           {"source.lean","module.olean","module.trace"}),
                "Accepted object file labels differ")
        contents={}
        for label,identity in row["files"].items():
            raw=members[(prefix/Path(module.replace(".","/"))/label).as_posix()]
            require(sha256(raw)==identity["sha256"] and len(raw)==identity["bytes"],
                    "Accepted object file identity differs")
            contents[label]=raw
        require(sha256(contents["source.lean"])==report["source_modules_sha256"][module],
                "Accepted object source hash differs")
        key=hashlib.sha256(toolchain.decode().strip().encode())
        key.update(contents["module.olean"])
        if "module.trace" in contents:key.update(contents["module.trace"])
        require(key.hexdigest()==row["accepted_key"]==keys[module],
                "Accepted object replay key differs")
    return {"accepted_object_manifest":exported,"member":name,
            "sha256":sha256(body),"payload_hashes_and_replay_keys_checked":True,
            "no_new_compilation_or_replay":True}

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

    def test_organization_context_accepts_identical_consumed_inputs(self):
        tools={"verify.py":b"v","lean_source.py":b"l"}
        validate_consumed_context({"lean/P196/A.lean":"a"},{"lean/P196/A.lean":"a"},tools,tools)
    def test_organization_context_rejects_changed_old_proof(self):
        tools={"verify.py":b"v","lean_source.py":b"l"}
        with self.assertRaisesRegex(ValueError,"mathematical input"):
            validate_consumed_context({"lean/P196/A.lean":"a"},{"lean/P196/A.lean":"b"},tools,tools)
    def test_organization_context_rejects_added_global_input(self):
        tools={"verify.py":b"v","lean_source.py":b"l"}
        with self.assertRaisesRegex(ValueError,"mathematical input"):
            validate_consumed_context({}, {"lean/extra.json":"x"},tools,tools)
    def test_organization_context_rejects_changed_helper(self):
        tools={"verify.py":b"v","lean_source.py":b"l"}
        with self.assertRaisesRegex(ValueError,"canonical verification tool"):
            validate_consumed_context({}, {},tools,dict(tools,**{"lean_source.py":b"changed"}))


    def test_consolidation_preserves_every_prefix_scope(self):
        self.assertEqual(consolidated_extension_paths(("a","b","old"),"old","new"),("a","b","new"))
    def test_consolidation_rejects_wrong_preceding_scope(self):
        with self.assertRaisesRegex(ValueError,"Wrong preceding cohort"):
            consolidated_extension_paths(("a","other"),"old","new")
    def test_consolidation_rejects_repeated_earlier_scope(self):
        with self.assertRaisesRegex(ValueError,"duplicates an earlier cohort"):
            consolidated_extension_paths(("a","old"),"old","a")



    def test_exact_round_selector_does_not_choose_earlier_round(self):
        members={"round_0001/verification.json":b"old","round_0002/verification.json":b"new"}
        self.assertEqual(artifact_member(members,"round_0002/verification.json"),
                         ("round_0002/verification.json",b"new"))
    def test_exact_round_selector_rejects_missing_round(self):
        with self.assertRaisesRegex(ValueError,"absent"):
            artifact_member({"round_0001/verification.json":b"old"},"round_0002/verification.json")
    def test_two_stage_preparation_chain(self):
        check_chain_topology("head","final",[
            {"source_commit":"first","source_parents":["head","main1"]},
            {"source_commit":"final","source_parents":["first","main2"]}])
    def test_broken_preparation_chain_is_rejected(self):
        with self.assertRaisesRegex(ValueError,"ordered"):
            check_chain_topology("head","final",[
                {"source_commit":"first","source_parents":["head","main1"]},
                {"source_commit":"final","source_parents":["other","main2"]}])
    def test_wrong_final_preparation_source_is_rejected(self):
        with self.assertRaisesRegex(ValueError,"verified source"):
            check_chain_topology("head","wrong",[
                {"source_commit":"final","source_parents":["head","main"]}])
    def exported_fixture(self):
        module="P196.Fixture";source=b"source";olean=b"olean";trace=b"trace";toolchain=b"lean-test\n"
        key=hashlib.sha256(b"lean-test"+olean+trace).hexdigest()
        contents={"source.lean":source,"module.olean":olean,"module.trace":trace}
        manifest={"schema":"p196-dfa-padding-accepted-objects-v1","source_commit":"source",
            "report_sha256":"f"*64,"toolchain_sha256":sha256(toolchain),
            "modules":[{"module":module,"accepted_key":key,"files":
                {name:{"sha256":sha256(raw),"bytes":len(raw)} for name,raw in contents.items()}}]}
        members={"export/accepted_objects.json":encode(manifest),"export/lean-toolchain":toolchain}
        members.update({"export/P196/Fixture/"+name:raw for name,raw in contents.items()})
        report={"source_commit":"source","toolchain":"lean-test",
            "source_modules_sha256":{module:sha256(source)},
            "phases":{"kernel_replay":{"accepted_module_keys":{module:key}}}}
        return {"report_sha256":"f"*64},members,report
    def test_exact_exported_objects_bind_to_accepted_key(self):
        args=self.exported_fixture()
        self.assertTrue(validate_exported_objects(*args)["payload_hashes_and_replay_keys_checked"])
    def test_tampered_exported_object_is_rejected(self):
        record,members,report=self.exported_fixture()
        members["export/P196/Fixture/module.olean"]=b"changed"
        with self.assertRaisesRegex(ValueError,"file identity"):
            validate_exported_objects(record,members,report)
    def test_wrong_exported_replay_key_is_rejected(self):
        record,members,report=self.exported_fixture()
        report["phases"]["kernel_replay"]["accepted_module_keys"]["P196.Fixture"]="e"*64
        with self.assertRaisesRegex(ValueError,"replay key"):
            validate_exported_objects(record,members,report)
    def test_extra_exported_module_is_rejected(self):
        record,members,report=self.exported_fixture()
        data=json.loads(members["export/accepted_objects.json"])
        data["modules"].append(copy.deepcopy(data["modules"][0]))
        members["export/accepted_objects.json"]=encode(data)
        with self.assertRaisesRegex(ValueError,"module universe"):
            validate_exported_objects(record,members,report)

def main():
    guardlog = io.StringIO()
    guard = unittest.TextTestRunner(stream=guardlog, verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(InstallerGuardTests))
    require(guard.wasSuccessful() and guard.testsRun == 24, "Installer rejection guards failed")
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
    require(sha256(old_code) == "0ac66e514a4f11f1619c61174f21b904c6c8ede43c6477b8cebc1a3114dff26f",
            "Accepted 9ff checker differs")
    require(sha256(old_tests) == "d506061fb9222f017bd2035b37a639640ca4f25047da718aabd4a007827aca45",
            "Accepted 9ff regression source differs")
    sys.path.insert(0, str(ROOT / "tools"))
    import check_composed_evidence as e
    commits = {SEED["target"], SEED["previous"]}
    for record in SEED["original_executions"] + SEED["historical_executions"]:
        commits.update((record["source_commit"], record["base"], record["run"]["head_sha"], record["main_before_gate"]))
    for record in SEED["original_executions"]:
        for stage in record["preparation_chain"]:
            commits.add(stage["source_commit"])
            commits.update(stage["source_parents"])
        if record.get("publication_commit"):commits.add(record["publication_commit"])
    for context in SEED["context_comparisons"]:
        commits.update((context["source_commit"], context["base_commit"]))
    for commit in sorted(commits):
        ensure_commit(commit)
    snap = e.snapshot(ROOT)
    current, upstream = snap["input_git_blob_sha1"], mapping(SEED["target"])
    require(len(current) == SEED["expected"]["mathematical_inputs"] and set(current) == set(upstream),
            "Current input universe is not exact f53")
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
    prior_failure_preservation={}
    for path,oid in SEED["prior_failure_files"].items():
        raw=path_at(ROOT,path).read_bytes()
        require(git_blob(raw)==oid,"Original failed preflight/repair evidence was altered: "+path)
        prior_failure_preservation[path]={"git_blob_sha1":oid,"sha256":sha256(raw),"bytes":len(raw)}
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
        require(sha256(raw)==record["report_sha256"],"Exact original report SHA-256 differs")
        if record["report_blob"] is not None:
            require(git_blob(raw)==record["report_blob"],"Exact original report Git identity differs")
        else:
            require(record["id"]=="right_sixteen" and record["report_basename"]=="round_0002/verification.json"
                    and record["artifact"]["digest"]=="sha256:7bc7f3e19cf28f613b1174b9bd457641da53546650604710afef822a8cfcd738",
                    "Unpinned missing canonical report")
        target=path_at(ROOT,record["report_path"])
        if target.exists():
            require(target.read_bytes()==raw,"Canonical report path differs from original artifact")
        else:
            require(record["id"]=="right_sixteen","An already published report is missing")
            target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw)
            pending[record["report_path"]]=raw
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
                require(record["id"] == "cnf"
                        and record["source_parents"] == [ci["workflow_head_sha"]],
                        "Workflow source is not the exact one-parent preparation")
                documentation_paths(record["workflow_head_to_source_paths"])
                require(mapping(ci["workflow_head_sha"]) == mapping(report["source_commit"]),
                        "Documentation-only preparation changed mathematical inputs")
            elif kind == "pinned-main-merge-chain":
                require(record["id"] in {"right_sixteen","padding"},"Unreviewed exact main reconciliation")
                validate_preparation_chain(record)
            else:
                raise ValueError("Unsupported workflow source preparation")
            changed = git("diff", "--name-only", ci["workflow_head_sha"],
                          report["source_commit"]).decode().splitlines()
            require(sorted(changed) == sorted(record["workflow_head_to_source_paths"]),
                    "Workflow preparation changed unrecorded paths")
        merge_envelope=validate_merge_envelope(record,members,report)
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
        if record["id"] in original_reports:
            original_report=original_reports[record["id"]]
            require(replay["accepted_module_keys"]==original_report["phases"]["kernel_replay"]["accepted_module_keys"]
                    and report["source_modules_sha256"]==original_report["source_modules_sha256"],
                    "Published original report source/key identities differ")
        else:
            require(record["id"]=="right_sixteen" and sha256(raw)==
                    "c3f15fdfcf56f9ce097116e68b424bc4ebff0800fdb842a59e119e774395026f",
                    "Newly retained original report is not the pinned successful final round")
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
            "source_preparation_and_publication": merge_envelope,
            "identity": {key: report[key] for key in (
                "source_tree_sha256", "registry_sha256",
                "verification_script_sha256", "verification_support_sha256")},
        })
        observations.append(record | {
            "API_status_refreshed_by_installer": True, "original_artifact_SHA256_checked": True,
            "actual_report_member": report_member, "actual_log_member": log_member,
            "actual_report_git_blob_sha1":git_blob(raw),
        })
        reports.append(report)

    historical_observations=[]
    for record in SEED["historical_executions"]:
        ci=successful_ci(record,record["required_steps"])
        artifact=record["artifact"]
        now=api("/actions/artifacts/"+str(artifact["id"]))
        require(all(now[k]==artifact[k] for k in ("id","name","size_in_bytes","digest"))
                and now["expired"] is False
                and now["workflow_run"]["id"] == record["run"]["id"]
                and now["workflow_run"]["head_sha"] == record["run"]["head_sha"],
                "Historical original artifact identity differs")
        members=bound_archive(ROOT,artifact,record["archive_path"],pending)
        report_member,raw=artifact_member(members,"verification.json")
        log_member,log=artifact_member(members,"verification.log")
        require(sha256(raw)==record["report_sha256"] and git_blob(raw)==record["report_blob"]
                and path_at(ROOT,record["report_path"]).read_bytes()==raw,
                "Historical charge report differs from its original artifact")
        report=json.loads(raw)
        e.validate_phases(report,"historical-spatial-three-charges")
        require(report["mode"]=="changed" and report["source_commit"]==record["source_commit"]
                and report["base"]==record["base"],"Historical report source/base differs")
        envelope=validate_merge_envelope(record,members)
        replay=report["phases"]["kernel_replay"]
        counts=record["counts"]
        require(len(report["requested_build_modules"])==counts["selected_modules"]==2
                and len(report["requested_audit_projects"])==counts["audited_projects"]==2
                and report["phases"]["axioms"]["endpoint_entries_checked"]==counts["endpoint_entries"]==8
                and replay["accepted_unchanged_count"]==0 and replay["requested_replay_count"]==2,
                "Historical charge scope differs")
        marker="ALL CHECKS PASSED (changed files only, against "+report["base"]+")"
        require(marker in log.decode().splitlines(),"Historical canonical marker absent")
        final=reports[-1]
        require(all(final["source_modules_sha256"].get(k)==v
                    for k,v in report["source_modules_sha256"].items())
                and all(final["phases"]["kernel_replay"]["accepted_module_keys"].get(k)==v
                    for k,v in replay["accepted_module_keys"].items()),
                "Historical charge sources/replay keys are not the exact final-gate subset")
        for field in ("verification_script_sha256","verification_support_sha256","toolchain","compiler_version","allowed_axioms"):
            require(report[field]==final[field],"Historical canonical toolchain/policy differs")
        historical_observations.append(record|{
            "ci_revalidated":ci,"source_preparation_and_publication":envelope,
            "actual_report_member":report_member,"actual_log_member":log_member,
            "log_sha256":sha256(log),"completion_marker":marker,
            "member_sha256":{k:sha256(v) for k,v in sorted(members.items())},
            "counts_as_additional_current_cohort":False,
            "reason":"The later RIGHT canonical gate rechecked the same two sources/keys within its full25-module changed scope.",
        })

    require(mapping(reports[-1]["source_commit"]) == upstream,
            "Final report does not bind every f53 mathematical input")
    previous_current_raw=path_at(ROOT,e.DEFAULT_EXTENSIONS[-1]).read_bytes()
    require(sha256(previous_current_raw)==old_receipt["extensions"][-1]["report"]["sha256"]
            ==e.PINNED_METADATA_REPORTS[SEED["previous"]]["report_sha256"],
            "Superseded original RIGHT report bytes were altered")
    previous_current_report=json.loads(previous_current_raw)
    require(previous_current_report["source_commit"]==SEED["previous"]
            and old_receipt["extensions"][-1]["ci"]["source_commit"]==SEED["previous"]
            and old_receipt["extensions"][-1]["report"]["path"]==e.DEFAULT_EXTENSIONS[-1]
            and len(old_receipt["extensions"])==13
            and len(old_summary["extensions"])==13,
            "Preceding accepted current cohort was not exact9ff")
    require(all(reports[-1]["source_modules_sha256"].get(k)==v
                for k,v in previous_current_report["source_modules_sha256"].items()),
            "Combined replacement changed an earlier accepted source")
    sixteen_modules={e.module_name(p) for p in SEED["added_input_git_blob_sha1"]
                     if p.startswith("lean/P196/PeriodicCapReturn/RightRootSixteen/")}
    require(len(sixteen_modules)==5
            and set(previous_current_report["requested_build_modules"])<set(reports[0]["requested_build_modules"])
            and set(reports[0]["requested_build_modules"])-set(previous_current_report["requested_build_modules"])==sixteen_modules
            and set(reports[1]["requested_build_modules"])=={"P196.FoldedDFAMonitor.DFAStatePadding"}
            and reports[1]["base"]==reports[0]["source_commit"],
            "Original scopes are not exact prior26 plus five Sixteen modules, followed by Padding")
    prior_report=json.loads(path_at(ROOT,e.DEFAULT_EXTENSIONS[-2]).read_bytes())
    context=SEED["context_comparisons"][0]
    prefix_manifest={"input_git_blob_sha1":{p:old_manifest["input_git_blob_sha1"][p]
                       for p in mapping(prior_report["source_commit"])}}
    contexts={(context["source_commit"],context["base_commit"]):
              metadata_base_context(context,prior_report,snap,e,prefix_manifest)}
    require(contexts[next(iter(contexts))]==e.PINNED_METADATA_BASE_CONTEXTS[next(iter(contexts))],
            "Previously accepted raw-source/base context unexpectedly changed")
    code = old_code.decode()
    parsed = ast.parse(code)
    defaults = [node for node in parsed.body if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "DEFAULT_EXTENSIONS" for t in node.targets)]
    require(len(defaults) == 1, "Ambiguous checker defaults declaration")
    node = defaults[0]
    old_paths = ast.literal_eval(node.value)
    require(len(old_paths) == 13 and tuple(old_paths) == e.DEFAULT_EXTENSIONS,
            "Accepted 9ff ordered scopes differ")
    require(len(SEED["original_executions"])==2,"Expected the combined RIGHT gate and exact padding extension")
    new_paths=consolidated_extension_paths(old_paths,
        "reports/research/PeriodicCapRightRootEight/verification.json",
        SEED["original_executions"][0]["report_path"])
    require(SEED["original_executions"][1]["report_path"] not in new_paths,"Duplicate padding scope")
    new_paths=tuple(new_paths)+(SEED["original_executions"][1]["report_path"],)
    lines = code.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno] = [
        "DEFAULT_EXTENSIONS = " + pprint.pformat(new_paths, width=100) + "\n"]
    code = "".join(lines)
    insert = "\n# Exact f53 retained gates; no verifier or acceptance-rule change.\n"
    require("RETAINED_9FF_DEFAULT_EXTENSIONS" not in code,"Unexpected prior consolidation constant")
    insert += "RETAINED_9FF_DEFAULT_EXTENSIONS = " + pprint.pformat(tuple(old_paths),width=100) + "\n"
    insert += "PINNED_METADATA_REPORTS.update(" + pprint.pformat(pins, sort_dicts=True, width=100) + ")\n"
    for pair, binding in contexts.items():
        insert += "PINNED_METADATA_BASE_CONTEXTS[" + repr(pair) + "] = " + pprint.pformat(binding, sort_dicts=True, width=100) + "\n"
    require(code.count("\ndef main(argv=None):") == 1, "Ambiguous checker insertion point")
    code = code.replace("\ndef main(argv=None):", insert + "\ndef main(argv=None):", 1)
    before_functions = [ast.dump(n) for n in parsed.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    after_functions = [ast.dump(n) for n in ast.parse(code).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    require(before_functions == after_functions, "Checker acceptance logic was changed")
    checker.write_text(code)
    tests = old_tests.decode()
    old_assert="checker.DEFAULT_EXTENSIONS[12]"
    require(tests.count(old_assert)==1,"Exact preceding current-default regression differs")
    tests=tests.replace(old_assert,"checker.RETAINED_9FF_DEFAULT_EXTENSIONS[12]",1)
    require(tests.count('\nif __name__ == "__main__":') == 1, "Ambiguous focused-test insertion point")
    tests = tests.replace('\nif __name__ == "__main__":',
                          "\n" + CONFIG_TESTS + '\nif __name__ == "__main__":', 1)
    compile(tests, str(testfile), "exec")
    testfile.write_text(tests)
    regression = BASE / "f53-regression.log"
    with regression.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover",
                               "-s", "tools", "-p", "test_check_composed_evidence.py"],
                              cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    expected_tests = 100
    require(done.returncode == 0 and ("Ran " + str(expected_tests) + " tests").encode() in regression.read_bytes()
            and re.search(rb"(?:^|\n)OK\s*$", regression.read_bytes()), "Focused f53 regression gate failed")
    summary_path = BASE / "f53-composition.json"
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
    require(summary["input_git_blob_sha1"] == current and len(summary["extensions"]) == 14,
            "Strict composition input/ordered-cohort universe differs")
    for result, execution in zip(summary["extensions"][-2:], executions):
        execution["composition_context"] = result

    history_path = "docs/audit/history/composed_active_9ff57c5.tar.gz"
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
            "Existing 9ff history has different original bytes")
    pending[history_path] = history_raw
    index = BASE / "proof-index-f53"
    require(not index.exists(), "Unexpected proof-only temporary index")
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree", SEED["target"], env=env)
    oid = git("hash-object", "-w", periodic["path"]).decode().strip()
    require(oid == periodic["current_blob"], "Current corrected registry Git identity differs")
    git("update-index", "--cacheinfo", "100644," + oid + "," + periodic["path"], env=env)
    tree = git("write-tree", env=env).decode().strip()
    lean_tree = git("rev-parse", tree + ":lean").decode().strip()
    context_path = "docs/audit/registry_metadata_context_f53d96c.json"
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
    records_path = "docs/audit/history/retained_f53_workflow_records.json"
    pending[records_path] = encode({
        "schema": 1, "executions": observations, "context": context,
        "historical_nonparticipating_executions":historical_observations,
        "preceding_current_cohort_retained_in_history":old_receipt["extensions"][-1],
        "original_failed_repair_files_preserved":prior_failure_preservation,
        "no_new_lean_execution": True,
        "original_research_reports_preserved": SEED["historical_original_reports"],
    })
    summary_repo = "docs/audit/current_composition_validation.json"
    pending[summary_repo] = summary_raw
    tests_repo = "docs/audit/history/f53_composition_regression.log"
    guards_repo = "docs/audit/history/f53_installer_guard_tests.log"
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
        verified_source_commits=old_manifest["verified_source_commits"][:-1] + [r["source_commit"] for r in reports],
        verified_ci_runs=old_manifest["verified_ci_runs"][:-1] + [r["run"]["id"] for r in SEED["original_executions"]],
        identity_and_composition_validation=validation)
    manifest_raw = encode(manifest)
    cov = summary["coverage"]
    receipt = copy.deepcopy(old_receipt)
    receipt.update(
        audited_commit=SEED["target"], upstream_main_commit=SEED["target"], claim=summary["claim"],
        extensions=old_receipt["extensions"][:-1] + executions, coverage=cov,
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
        "Fifteen original successful canonical executions cover one full baseline and fourteen exact changed-mode "
        "scopes. The entire accepted9ff union is preserved in exact history. Its final26-module changed0917 RIGHT "
        "cohort is replaced by the original31-module, five-group,28-entry changed0917 sixteen-edge gate, followed "
        "by the original one-module, one-group,10-entry padding gate against that exact verified2ee source. "
        "The new research adds six modules and17 entries. This retained-evidence validation performed no Lean "
        "build or kernel replay.")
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
    receipt["history"]["previous_9ff_composition"] = {
        "path": history_path, "sha256": sha256(history_raw), "members": sorted(old_raw),
        "counts": old_receipt["counts"], "receipt_sha256": sha256(old_raw["lean_ci_verification.json"]),
        "manifest_sha256": sha256(old_raw["lean_input_manifest.json"]),
        "source_commit": SEED["previous"], "original_member_bytes_exact": True,
    }
    receipt["coverage_consolidation"]["retained_superseded_right_scope"]={
        "source_commit":SEED["previous"],"path":history_path,"sha256":sha256(history_raw),
        "original_execution":old_receipt["extensions"][-1],"all_previous_executions_preserved":True,
        "reason":"The replacement original gate uses changed0917 and verifies the preceding26 modules together with five sixteen-edge modules; current ordering retains the prior12 changed scopes, substitutes that31-module gate and appends the original one-module padding gate against its exact2ee source."}
    receipt["coverage_consolidation"]["additional_later_scopes"] = [
        {"source_commit": report["source_commit"], "base": report["base"]} for report in reports]
    receipt["retained_f53_workflow_records"] = {
        "path": records_path, "sha256": sha256(pending[records_path])}
    receipt["limits"] = summary["limits"] + [
        "Current6,894-module coverage is the union of a6,578-module full baseline and fourteen original changed-mode scopes; no single full6,894-module execution is asserted.",
        "The original final RIGHT sixteen-edge gate selected31 modules with30 cached accepted replay keys, one fresh replay and28 endpoint audits against exact0917. Its compile-only preparation and earlier passed30-module round are preserved separately and are not additional current executions.",
        "The original padding gate selected one module with one fresh replay and10 endpoint audits against exact2ee; the exact exported source, compiled object, optional trace and accepted replay key are independently hash-bound without replaying them.",
        "All14 preceding accepted9ff executions remain preserved in exact history. The current ordered composition substitutes the actual combined31-module changed0917 gate for the former26-module changed0917 gate, then appends the one-module padding execution.",
        "The newest reports already contain corrected ScalarPairing prose. Their only approved old/current metadata difference is the exact PeriodicCapGluing scope string; raw reports and both input fingerprints remain separately bound.",
        "All preceding accepted receipts and original successful, failed, source-reconstruction and publication attempts remain preserved, including the padding UTF-8 metadata preflight failure before Lean started; metadata validation does not rerun those proofs.",
        "Upstream current and historical source-manifest schema adapters remain exact and intact.",
        "Final organization audit and main publication remain separate gates; neither is claimed by this proof-evidence receipt.",
    ]
    intake_path = "docs/audit/f53_proof_intake.json"
    pending[intake_path] = encode({
        "schema": 1, "status": "passed", "previous_accepted_snapshot": SEED["previous"],
        "current_snapshot": SEED["target"], "counts": receipt["counts"],
        "all_previous_mathematical_inputs_unchanged": True, "added_inputs": added,
        "new_modules": sorted(set(reports[-1]["source_modules_sha256"])
                              - set(previous_current_report["source_modules_sha256"])),
        "source_base_contexts": context["publication_contexts"],
        "current_cohort_consolidation":receipt["coverage_consolidation"]["retained_superseded_right_scope"],
        "original_failed_repair_files_preserved":prior_failure_preservation,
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
    print("CURRENT_F53_EVIDENCE_READY " + json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
