#!/usr/bin/env python3
"""Bind the retained structural-cap and NativeVendor gates to exact 8de inputs; no Lean invocation."""
import argparse,ast,copy,gzip,hashlib,io,json,os,pprint,re,stat,subprocess,sys,tarfile,unittest,urllib.request,urllib.parse,zipfile
from pathlib import Path,PurePosixPath
REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
MAX_ARCHIVE_BYTES=12*1024*1024
MAX_MEMBER_BYTES=24*1024*1024
ROOT=Path(os.environ.get("P196_EVIDENCE_ROOT",os.environ.get("GITHUB_WORKSPACE",Path.cwd()))).resolve()
BASE=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"p196-active-8de-finalize"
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






SEED = json.loads("{\"schema\":1,\"target\":\"8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"previous\":\"1f25df2be667bbc9b971016fb356514ea62d5dd8\",\"previous_accepted_integration_commit\":\"98c0d75213c929e0918086e9a4872b7058f43bd3\",\"expected\":{\"active_modules\":6860,\"registered_projects\":561,\"endpoint_entries\":12222,\"mathematical_inputs\":7123},\"expected_unique_endpoint_names\":11625,\"expected_input_fingerprint_sha256\":\"effa55edb33909902279edc404f95da3a1904a29e65583740d061653e99eb898\",\"retained_prefix\":{\"counts\":{\"active_lean_modules\":6815,\"added_modules\":237,\"baseline_modules\":6578,\"baseline_only_endpoint_entries\":11471,\"baseline_only_projects\":516,\"changed_or_new_endpoint_entries\":667,\"changed_or_new_projects\":33,\"endpoint_entries\":12138,\"extension_selected_module_union\":238,\"mathematical_inputs\":7066,\"registered_projects\":549,\"unique_endpoint_names\":11541},\"manifest_sha256\":\"42104d1a0b104d334e889c77380c3cbbd6c4b5a74fea864402190c8b7b58db4b\",\"members\":[\"composition_validation.json\",\"lean_ci_verification.json\",\"lean_input_manifest.json\"],\"original_member_bytes_exact\":true,\"path\":\"docs/audit/history/composed_active_1ee8e0c.tar.gz\",\"receipt_sha256\":\"5693983bfb90cc8fa6bc268bc1b8736fe607b2f9ef42e9c28dde24a66fd3059c\",\"sha256\":\"0f366f17b218c8ed339563e2d4c0531dba479f8a407071d528dc91676269533d\",\"source_commit\":\"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"extensions\":9,\"composition_sha256\":\"42ddcec59046ccaedbd4fa5d8ef0fe76c15c9c773a6c0534a96e28c4630325cb\"},\"original_executions\":[{\"id\":\"structural_cap\",\"run\":{\"id\":51594031307,\"head_sha\":\"9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-f86-cap-structural-repair2.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51594031307\",\"run_attempt\":1,\"created_at\":\"2026-12-24T13:23:37Z\",\"updated_at\":\"2026-12-24T13:30:07Z\"},\"job\":{\"id\":159466137004,\"run_id\":51594031307,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51594031307/job/159466137004\",\"head_sha\":\"9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8\",\"started_at\":\"2026-12-24T13:23:45Z\",\"completed_at\":\"2026-12-24T13:30:07Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T13:23:46Z\",\"completed_at\":\"2026-12-24T13:23:47Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T13:23:47Z\",\"completed_at\":\"2026-12-24T13:24:25Z\"},{\"name\":\"Install the pinned Lean toolchain\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T13:24:25Z\",\"completed_at\":\"2026-12-24T13:24:25Z\"},{\"name\":\"Restore authentic build and replay caches\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T13:24:25Z\",\"completed_at\":\"2026-12-24T13:25:21Z\"},{\"name\":\"Check existing repository tooling\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T13:25:21Z\",\"completed_at\":\"2026-12-24T13:25:34Z\"},{\"name\":\"Reconcile and verify exact source before publishing\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T13:25:34Z\",\"completed_at\":\"2026-12-24T13:29:47Z\"},{\"name\":\"Preserve exact source and verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T13:29:47Z\",\"completed_at\":\"2026-12-24T13:29:48Z\"},{\"name\":\"Preserve authentic build and replay progress\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":8,\"started_at\":\"2026-12-24T13:29:48Z\",\"completed_at\":\"2026-12-24T13:30:05Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":16,\"started_at\":\"2026-12-24T13:30:05Z\",\"completed_at\":\"2026-12-24T13:30:05Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":17,\"started_at\":\"2026-12-24T13:30:05Z\",\"completed_at\":\"2026-12-24T13:30:05Z\"}]},\"artifact\":{\"id\":17771502676,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc3MTUwMjY3Ng==\",\"name\":\"f86-cap-structural-repair2-51594031307-1\",\"size_in_bytes\":3625862,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17771502676\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17771502676/zip\",\"expired\":false,\"digest\":\"sha256:09aed9bd492e1a63d8d79276434eb798bc2cc3195089b9c5a88971b6b56fb11e\",\"created_at\":\"2026-12-24T13:29:48Z\",\"updated_at\":\"2026-12-24T13:29:48Z\",\"expires_at\":\"2027-01-23T13:29:47Z\",\"workflow_run\":{\"id\":51594031307,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/f86-cap-structural-repair2-20261224\",\"head_sha\":\"9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8\"}},\"report_path\":\"docs/audit/history/structural_cap_696a4dd_report.json\",\"report_blob\":\"1e55f4f832bf0f108925eec74482f35d3bcdcad9\",\"report_sha256\":\"3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b\",\"report_basename\":\"verification.json\",\"log_basename\":\"verification.log\",\"archive_path\":\"docs/audit/history/structural_cap_696a4dd_artifact.zip\",\"source_commit\":\"696a4dd23f2105cf35316b542ea4966293a0efa6\",\"base\":\"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\",\"counts\":{\"selected_modules\":43,\"audited_projects\":11,\"endpoint_entries\":75,\"cached_replay_keys\":0,\"fresh_replays\":43},\"required_steps\":[\"Reconcile and verify exact source before publishing\",\"Preserve exact source and verification evidence\"],\"source_parents\":[\"9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8\",\"e4b55a89c9b44d6113286f0e20449848e0c7d1a0\"],\"workflow_blob\":\"f94701922c630c853a7461c1910e9c94c906b64b\",\"workflow_preparation_kind\":\"merge-current-main\",\"workflow_merge_parent\":\"e4b55a89c9b44d6113286f0e20449848e0c7d1a0\",\"workflow_head_to_source_paths\":[\".github/workflows/research-41ada-actual196-anchor-normal-form-n.yml\",\".github/workflows/research-41ada-actual196-anchor-normal-form.yml\",\".github/workflows/research-41ada-canonical-certificate-completeness.yml\",\".github/workflows/research-41ada-native-encoding-closure-completeness.yml\",\".github/workflows/research-41ada-native-encoding-safety-completeness.yml\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/BooleanAssignment.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClosedPaths.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/FoldCompletion.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/SafetyWitness.lean\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalForm.lean\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Relabeling.lean\",\"lean/registry.d/Actual196AnchorNormalForm.json\",\"lean/registry.d/Actual196AnchorNormalFormN.json\",\"lean/registry.d/CanonicalBooleanCertificateCompleteness.json\",\"lean/registry.d/NativeEncodingClosureCompleteness.json\",\"lean/registry.d/NativeEncodingSafetyCompleteness.json\",\"reports/research/Actual196AnchorNormalForm/README.md\",\"reports/research/Actual196AnchorNormalForm/attempt_0001/incident.json\",\"reports/research/Actual196AnchorNormalForm/attempt_0001/job.log\",\"reports/research/Actual196AnchorNormalForm/canonical_publication_summary.json\",\"reports/research/Actual196AnchorNormalForm/four_case_composition.json\",\"reports/research/Actual196AnchorNormalForm/independent_source_review.json\",\"reports/research/Actual196AnchorNormalForm/packet_review.json\",\"reports/research/Actual196AnchorNormalForm/preparation_controls.json\",\"reports/research/Actual196AnchorNormalForm/prior_work_audit.json\",\"reports/research/Actual196AnchorNormalForm/publication_manifest.json\",\"reports/research/Actual196AnchorNormalForm/source_history/NativeAnchorNormalForm_before_four_case.lean.txt\",\"reports/research/Actual196AnchorNormalForm/source_manifest.json\",\"reports/research/Actual196AnchorNormalForm/verification.json\",\"reports/research/Actual196AnchorNormalFormN/README.md\",\"reports/research/Actual196AnchorNormalFormN/canonical_publication_summary.json\",\"reports/research/Actual196AnchorNormalFormN/independent_source_review.json\",\"reports/research/Actual196AnchorNormalFormN/preparation_controls.json\",\"reports/research/Actual196AnchorNormalFormN/prior_bridge_readback.json\",\"reports/research/Actual196AnchorNormalFormN/prior_work_audit.json\",\"reports/research/Actual196AnchorNormalFormN/publication_manifest.json\",\"reports/research/Actual196AnchorNormalFormN/source_manifest.json\",\"reports/research/Actual196AnchorNormalFormN/verification.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/README.md\",\"reports/research/CanonicalBooleanCertificateCompleteness/canonical_publication_summary.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/independent_source_review.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/publication_manifest.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/source_manifest.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/verification.json\",\"reports/research/NativeEncodingClosureCompleteness/README.md\",\"reports/research/NativeEncodingClosureCompleteness/canonical_publication_summary.json\",\"reports/research/NativeEncodingClosureCompleteness/failed_attempt_0001/ProductWitness.source.txt\",\"reports/research/NativeEncodingClosureCompleteness/failed_attempt_0001/record.json\",\"reports/research/NativeEncodingClosureCompleteness/failed_attempt_0001/verification.log\",\"reports/research/NativeEncodingClosureCompleteness/publication_manifest.json\",\"reports/research/NativeEncodingClosureCompleteness/source_manifest.json\",\"reports/research/NativeEncodingClosureCompleteness/verification.json\",\"reports/research/NativeEncodingSafetyCompleteness/README.md\",\"reports/research/NativeEncodingSafetyCompleteness/canonical_publication_summary.json\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/BooleanAssignment.source.txt\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/SafetyWitness.source.txt\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/record.json\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/verification.log\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0002/SafetyWitness.source.txt\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0002/record.json\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0002/verification.log\",\"reports/research/NativeEncodingSafetyCompleteness/independent_source_review.json\",\"reports/research/NativeEncodingSafetyCompleteness/publication_manifest.json\",\"reports/research/NativeEncodingSafetyCompleteness/source_manifest.json\",\"reports/research/NativeEncodingSafetyCompleteness/verification.json\"],\"workflow_merge_added_inputs\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/BooleanAssignment.lean\":\"a30dc9e1fb58f9a92b7213fb7b0a8aeea59d24ad\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean\":\"f287ac4b17b7e0756b324373cd90e13e3f29a4be\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClosedPaths.lean\":\"aba6fe97f74cb407ae843800c45d2f216d4bce30\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/FoldCompletion.lean\":\"7304d28702245e3688f343404a581e30063e3786\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean\":\"36cad908a8f5b6ee299f81a8c52c4f7a2d1b574d\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/SafetyWitness.lean\":\"d1a911a663a14b607e2f59467a7c56e44c133ad1\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean\":\"362566339201e751f6bab8c7be3d31d617d49462\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalForm.lean\":\"0125a49076f1e1df65cafed0822e6c1c659daab7\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean\":\"4cb7e94ef5415b1111e3b83c04c03beabe4c0262\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Relabeling.lean\":\"465caf3f6603165692061322f2dd55882bbb2899\",\"lean/registry.d/Actual196AnchorNormalForm.json\":\"86910bfea4ab3b0eb80a2cb7922329066dd5b234\",\"lean/registry.d/Actual196AnchorNormalFormN.json\":\"eeea2741a9c36372deb3f2e231a8216c63316177\",\"lean/registry.d/CanonicalBooleanCertificateCompleteness.json\":\"12f8d3cd15a38e33635d69a6b9f3a7dd47c056d3\",\"lean/registry.d/NativeEncodingClosureCompleteness.json\":\"cec5e28cf8510ee20db0b826eccc8c154d6e3979\",\"lean/registry.d/NativeEncodingSafetyCompleteness.json\":\"858f407d3278c902d4d174c457edfc71d4e7b3ec\"},\"report_added_to_base\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/BooleanAssignment.lean\":\"a30dc9e1fb58f9a92b7213fb7b0a8aeea59d24ad\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClosedPaths.lean\":\"aba6fe97f74cb407ae843800c45d2f216d4bce30\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/FoldCompletion.lean\":\"7304d28702245e3688f343404a581e30063e3786\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean\":\"36cad908a8f5b6ee299f81a8c52c4f7a2d1b574d\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/SafetyWitness.lean\":\"d1a911a663a14b607e2f59467a7c56e44c133ad1\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean\":\"362566339201e751f6bab8c7be3d31d617d49462\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalForm.lean\":\"0125a49076f1e1df65cafed0822e6c1c659daab7\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean\":\"4cb7e94ef5415b1111e3b83c04c03beabe4c0262\",\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Relabeling.lean\":\"465caf3f6603165692061322f2dd55882bbb2899\",\"lean/registry.d/Actual196AnchorNormalForm.json\":\"86910bfea4ab3b0eb80a2cb7922329066dd5b234\",\"lean/registry.d/Actual196AnchorNormalFormN.json\":\"eeea2741a9c36372deb3f2e231a8216c63316177\",\"lean/registry.d/NativeEncodingClosureCompleteness.json\":\"cec5e28cf8510ee20db0b826eccc8c154d6e3979\",\"lean/registry.d/NativeEncodingSafetyCompleteness.json\":\"858f407d3278c902d4d174c457edfc71d4e7b3ec\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean\":\"f287ac4b17b7e0756b324373cd90e13e3f29a4be\",\"lean/P196/PeriodicCapReturn/Dynamics.lean\":\"e10b4f1f7c1ab0c0c06c18714596e1750c296b2a\",\"lean/P196/PeriodicCapReturn/LeftFiveCheck.lean\":\"3c972108100045b1d081abb4538f8f4a75bc7445\",\"lean/P196/PeriodicCapReturn/LeftFiveEval.lean\":\"df7b18cd62da719eb8420e6f3aceb20c771f5d6d\",\"lean/P196/PeriodicCapReturn/LeftFiveHead.lean\":\"e6fdbdd42b2ba6950745a459677ee4c1578f7a75\",\"lean/P196/PeriodicCapReturn/LeftFiveHeadArithmetic.lean\":\"bf685b97f2448329ac2156b816c77364a8966860\",\"lean/P196/PeriodicCapReturn/RightRootDomain.lean\":\"2edc0c722640bb8fd39c9ba5439362aab1091e97\",\"lean/P196/PeriodicCapReturn/RootDomain.lean\":\"0251ab55df1de8aa334c3424d819bfc4e1e497d2\",\"lean/P196/PeriodicCapReturn/Width.lean\":\"c4ca5893cbc512a8cf068f7dcab5cdf3cd207f11\",\"lean/P196/UniformCapLeftTailDynamics/Adapter.lean\":\"9f7c90e01fb9fd552d878afbd43821402a29477f\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackward.lean\":\"347f9ce52d2aa63af4173382b547820ee9dfd211\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB00.lean\":\"ac3d93142b2da68e7a2ff9b440b79710308b09e5\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB01.lean\":\"738beb8938f16b6b87dd1402a8c182dc8aa8c726\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB02.lean\":\"e62171885e7c2aef22d28972b6797d5d1e923051\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB03.lean\":\"b43b49817d7842f8bc5cd77e1172bf1a6ada9850\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB04.lean\":\"653df1bbc11a223c4fb1a9b7f8d5255e3f41f1c0\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB05.lean\":\"2f503144f412493886e47af5f330d3a9afde4406\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB06.lean\":\"727bb11f83601cf557de7a00b355a0235966c2cb\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB07.lean\":\"d52f8ee9a60c5b1fc1b81738857244dec2635bda\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB08.lean\":\"bf7e2c9b0dc295f240ab9846b5e092dde26cfeb3\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB09.lean\":\"7f93634b424f848b58f14485f857676a6d1c2ffa\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB10.lean\":\"3a4035b706ca9c6c9ee3215f8902f61d715b1e43\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB11.lean\":\"42ef111129809fd3f36efcfe1854c0cab8d6cfb0\",\"lean/P196/UniformCapLeftTailDynamics/DomainCertificate.lean\":\"d76162aae7eaef9370d778bab49046aad63ae8c4\",\"lean/P196/UniformCapLeftTailDynamics/DomainData.lean\":\"27820f1ced00580cc8522a9e97f0d62a8e3261db\",\"lean/P196/UniformCapLeftTailDynamics/DomainForward.lean\":\"310dc35313fe486f7502552e824be16c1440092b\",\"lean/P196/UniformCapLeftTailDynamics/DomainGraph.lean\":\"40b3342765e2c5fd52fcbb6b09af17ea4d5d2a55\",\"lean/P196/UniformCapLeftTailDynamics/DomainPhases.lean\":\"ced4c81e57201511362dc9b225dcc6586b00d9ab\",\"lean/P196/UniformCapLeftTailDynamics/DomainRelation.lean\":\"06da7ca135c10e1e64bc5f24c397453e716e9b4b\",\"lean/P196/UniformCapLeftTailDynamics/Empty.lean\":\"0374767fffc3716c8a59df8d74951e7376d745f0\",\"lean/P196/UniformCapLeftTailDynamics/Pins.lean\":\"70c34eab83b7fd9b7d7323fd626a56025fe0464d\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThree.lean\":\"7af961ee855824a02d48edebbdbed994cd9b2a7b\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThreeCounterexample.lean\":\"c8f076cb36a1184c6cd524bfa5a277751aef9ada\",\"lean/P196/UniformLeftRootThird/RootPairTwoPhaseThree.lean\":\"8e9bc619ab466f2ae4ded8ebc277552f2d435b37\",\"lean/registry.d/CanonicalBooleanCertificateCompleteness.json\":\"12f8d3cd15a38e33635d69a6b9f3a7dd47c056d3\",\"lean/registry.d/PeriodicCapDynamics.json\":\"ea477e9fc1a95d18e0aecd47dc6ad55bd13d3ce0\",\"lean/registry.d/PeriodicCapLeftFiveHeadArithmetic.json\":\"f779922ab0c5b717e9363ea3005d836936841631\",\"lean/registry.d/PeriodicCapRootRestrictions.json\":\"e968a7afb42da4823d27e0267319e515bd210e73\",\"lean/registry.d/PeriodicCapWidth.json\":\"f282ecff425dbd85185b436bbead7316e47c3bf4\",\"lean/registry.d/UniformLeftRootPairElevenPhaseThree.json\":\"17cf414bbe5a56ba09c3e2aae5927a214145078f\",\"lean/registry.d/UniformLeftRootPairPhaseThree.json\":\"21025df69dfba89c0caef5790251d5af1cd8d9f2\"},\"extra_controller_blobs\":{\"research/checkpoints/f86-cap-structural-repair2-20261224/control.py\":\"c51fa4dbc4c1fae554342e082e7af4066f229d98\",\"research/checkpoints/f86-cap-structural-repair2-20261224/build_capture.py\":\"329ba0baf8ba23303c5bb899e78ac8b5046d4d27\"},\"publication_receipt_member\":\"publication_receipt.json\",\"source_receipt_member\":\"round_0001/source_receipt.json\",\"bundle_receipt_member\":\"round_0001/bundle_receipt.json\",\"source_bundle_member\":\"round_0001/checked_source.bundle\"},{\"id\":\"vendor\",\"run\":{\"id\":51595437661,\"head_sha\":\"d927b79ff37526945c1d06fd898e617fa891467c\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-41ada-native-vendor-closure-completeness.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51595437661\",\"run_attempt\":1,\"created_at\":\"2026-12-24T13:32:14Z\",\"updated_at\":\"2026-12-24T13:35:24Z\"},\"job\":{\"id\":159470871961,\"run_id\":51595437661,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51595437661/job/159470871961\",\"head_sha\":\"d927b79ff37526945c1d06fd898e617fa891467c\",\"started_at\":\"2026-12-24T13:32:21Z\",\"completed_at\":\"2026-12-24T13:35:24Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T13:32:22Z\",\"completed_at\":\"2026-12-24T13:32:22Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T13:32:22Z\",\"completed_at\":\"2026-12-24T13:33:00Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T13:33:00Z\",\"completed_at\":\"2026-12-24T13:33:00Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T13:33:00Z\",\"completed_at\":\"2026-12-24T13:33:51Z\"},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T13:33:51Z\",\"completed_at\":\"2026-12-24T13:34:13Z\"},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T13:34:13Z\",\"completed_at\":\"2026-12-24T13:34:15Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T13:34:15Z\",\"completed_at\":\"2026-12-24T13:34:29Z\"},{\"name\":\"Retain full diagnostics for failed owned modules\",\"status\":\"completed\",\"conclusion\":\"skipped\",\"number\":8,\"started_at\":\"2026-12-24T13:34:29Z\",\"completed_at\":\"2026-12-24T13:34:29Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T13:34:29Z\",\"completed_at\":\"2026-12-24T13:34:29Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T13:34:29Z\",\"completed_at\":\"2026-12-24T13:34:50Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T13:34:50Z\",\"completed_at\":\"2026-12-24T13:35:06Z\"},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T13:35:06Z\",\"completed_at\":\"2026-12-24T13:35:07Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T13:35:07Z\",\"completed_at\":\"2026-12-24T13:35:09Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":14,\"started_at\":\"2026-12-24T13:35:09Z\",\"completed_at\":\"2026-12-24T13:35:22Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":28,\"started_at\":\"2026-12-24T13:35:22Z\",\"completed_at\":\"2026-12-24T13:35:22Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":29,\"started_at\":\"2026-12-24T13:35:22Z\",\"completed_at\":\"2026-12-24T13:35:22Z\"}]},\"artifact\":{\"id\":17771219174,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc3MTIxOTE3NA==\",\"name\":\"native-vendor-closure-completeness-51595437661-1\",\"size_in_bytes\":439226,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17771219174\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17771219174/zip\",\"expired\":false,\"digest\":\"sha256:026ef28cffd0b48a8585cad6983b8ef7b8ecca1cc1fda245b614ace6d2ed6cd9\",\"created_at\":\"2026-12-24T13:35:09Z\",\"updated_at\":\"2026-12-24T13:35:09Z\",\"expires_at\":\"2027-01-23T13:35:08Z\",\"workflow_run\":{\"id\":51595437661,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-native-vendor-closure-completeness\",\"head_sha\":\"d927b79ff37526945c1d06fd898e617fa891467c\"}},\"report_path\":\"reports/research/NativeVendorClosureCompleteness/verification.json\",\"report_blob\":\"b21e59063bbae37970afbadd0336053260771ca7\",\"report_sha256\":\"5e9aaf18e6d1148c7f32c719988944a44d21e82f7e3ac9e1afdfc482097e1408\",\"report_basename\":\"native-vendor-closure-completeness-verification.json\",\"log_basename\":\"native-vendor-closure-completeness-verification.log\",\"archive_path\":\"docs/audit/history/vendor_94fdb0b_artifact.zip\",\"source_commit\":\"94fdb0bb7d964404f78698f1a36d32187fbef5c6\",\"base\":\"696a4dd23f2105cf35316b542ea4966293a0efa6\",\"counts\":{\"selected_modules\":2,\"audited_projects\":1,\"endpoint_entries\":9,\"cached_replay_keys\":0,\"fresh_replays\":2},\"required_steps\":[\"Reconcile current main without changing verified source bytes\",\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\"],\"source_parents\":[\"d927b79ff37526945c1d06fd898e617fa891467c\",\"696a4dd23f2105cf35316b542ea4966293a0efa6\"],\"workflow_blob\":\"5cddafd0e2b70704b9658b43448a2566ab415385\",\"workflow_preparation_kind\":\"merge-current-main\",\"workflow_merge_parent\":\"696a4dd23f2105cf35316b542ea4966293a0efa6\",\"workflow_head_to_source_paths\":[\".github/workflows/research-41ada-canonical-certificate-completeness.yml\",\".github/workflows/research-41ada-native-encoding-safety-completeness.yml\",\".github/workflows/research-f86-cap-structural-repair2.yml\",\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/archives.csv.gz\",\"docs/catalog/duplicates.json\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/BooleanAssignment.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/FoldCompletion.lean\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/SafetyWitness.lean\",\"lean/P196/PeriodicCapReturn/Dynamics.lean\",\"lean/P196/PeriodicCapReturn/LeftFiveCheck.lean\",\"lean/P196/PeriodicCapReturn/LeftFiveEval.lean\",\"lean/P196/PeriodicCapReturn/LeftFiveHead.lean\",\"lean/P196/PeriodicCapReturn/LeftFiveHeadArithmetic.lean\",\"lean/P196/PeriodicCapReturn/RightRootDomain.lean\",\"lean/P196/PeriodicCapReturn/RootDomain.lean\",\"lean/P196/PeriodicCapReturn/Width.lean\",\"lean/P196/UniformCapLeftTailDynamics/Adapter.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackward.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB00.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB01.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB02.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB03.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB04.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB05.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB06.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB07.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB08.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB09.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB10.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB11.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainCertificate.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainData.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainForward.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainGraph.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainPhases.lean\",\"lean/P196/UniformCapLeftTailDynamics/DomainRelation.lean\",\"lean/P196/UniformCapLeftTailDynamics/Empty.lean\",\"lean/P196/UniformCapLeftTailDynamics/Pins.lean\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThree.lean\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThreeCounterexample.lean\",\"lean/P196/UniformLeftRootThird/RootPairTwoPhaseThree.lean\",\"lean/registry.d/CanonicalBooleanCertificateCompleteness.json\",\"lean/registry.d/NativeEncodingSafetyCompleteness.json\",\"lean/registry.d/PeriodicCapDynamics.json\",\"lean/registry.d/PeriodicCapLeftFiveHeadArithmetic.json\",\"lean/registry.d/PeriodicCapRootRestrictions.json\",\"lean/registry.d/PeriodicCapWidth.json\",\"lean/registry.d/UniformLeftRootPairElevenPhaseThree.json\",\"lean/registry.d/UniformLeftRootPairPhaseThree.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/README.md\",\"reports/research/CanonicalBooleanCertificateCompleteness/canonical_publication_summary.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/independent_source_review.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/publication_manifest.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/source_manifest.json\",\"reports/research/CanonicalBooleanCertificateCompleteness/verification.json\",\"reports/research/NativeEncodingSafetyCompleteness/README.md\",\"reports/research/NativeEncodingSafetyCompleteness/canonical_publication_summary.json\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/BooleanAssignment.source.txt\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/SafetyWitness.source.txt\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/record.json\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0001/verification.log\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0002/SafetyWitness.source.txt\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0002/record.json\",\"reports/research/NativeEncodingSafetyCompleteness/failed_attempt_0002/verification.log\",\"reports/research/NativeEncodingSafetyCompleteness/independent_source_review.json\",\"reports/research/NativeEncodingSafetyCompleteness/publication_manifest.json\",\"reports/research/NativeEncodingSafetyCompleteness/source_manifest.json\",\"reports/research/NativeEncodingSafetyCompleteness/verification.json\",\"research/checkpoints/f86-cap-construction-20261224/left5_source_review.json\",\"research/checkpoints/f86-cap-construction-20261224/prior_attempt.json\",\"research/checkpoints/f86-cap-construction-20261224/root_pair_eleven_review.json\",\"research/checkpoints/f86-cap-construction-20261224/upstream_policy_review.json\",\"research/checkpoints/f86-cap-dynamics-width-20261224/README.md\",\"research/checkpoints/f86-cap-structural-repair2-20261224/README.md\",\"research/checkpoints/f86-cap-structural-repair2-20261224/build_capture.py\",\"research/checkpoints/f86-cap-structural-repair2-20261224/control.py\",\"research/checkpoints/f86-cap-structural-repair2-20261224/current_base_review.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/failed_51590834083/RightRootDomain.lean.txt\",\"research/checkpoints/f86-cap-structural-repair2-20261224/failed_51590834083/full_build.log\",\"research/checkpoints/f86-cap-structural-repair2-20261224/failed_51590834083/observed_build_receipt.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/failed_51590834083/observed_source_receipt.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/failed_51590834083/recovery_receipt.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/failed_51590834083/workflow_job.log\",\"research/checkpoints/f86-cap-structural-repair2-20261224/intake.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/prior_attempts.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/prior_base_review_c326.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/prior_root_domain_eval_review.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/repair2_context.json\",\"research/checkpoints/f86-cap-structural-repair2-20261224/right_root_domain_review.json\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHead/attempt_001.compile.log\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHead/attempt_001.json\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHead/attempt_002.compile.log\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHead/attempt_002.json\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHead/attempt_002.official_kernel_replay.log\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHeadArithmetic/attempt_001.compile.log\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHeadArithmetic/attempt_001.json\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHeadArithmetic/attempt_002.compile.log\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHeadArithmetic/attempt_002.json\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/checked_heads/LeftFiveHeadArithmetic/attempt_002.official_kernel_replay.log\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/intake.json\",\"research/checkpoints/f86-left-five-exclusion-draft-20261224/verified_heads.json\",\"research/checkpoints/f86-root-pair-phase-three-20261224/README.md\",\"research/checkpoints/f86-root-pair-phase-three-20261224/dependency_intake.json\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootDomain.errors.txt\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootDomain.full.log\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootDomain.minimal_fix_review.json\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootPairElevenPhaseThree.errors.txt\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootPairElevenPhaseThree.full.log\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootPairTwoPhaseThree.errors.txt\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/RootPairTwoPhaseThree.full.log\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/recovery_receipt.json\",\"research/checkpoints/f86-structural-diagnostics-20261224/completed_51585953543/workflow_job.log\",\"results/PeriodicCapDynamics.md\",\"results/PeriodicCapLeftFiveHeadArithmetic.md\",\"results/PeriodicCapWidth.md\",\"results/PeriodicLeftFiveExclusion.md\",\"results/UniformLeftRootPairElevenPhaseThree.md\",\"results/UniformLeftRootPairPhaseThree.md\"],\"workflow_merge_added_inputs\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/BooleanAssignment.lean\":\"a30dc9e1fb58f9a92b7213fb7b0a8aeea59d24ad\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean\":\"f287ac4b17b7e0756b324373cd90e13e3f29a4be\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/FoldCompletion.lean\":\"7304d28702245e3688f343404a581e30063e3786\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/SafetyWitness.lean\":\"d1a911a663a14b607e2f59467a7c56e44c133ad1\",\"lean/P196/PeriodicCapReturn/Dynamics.lean\":\"e10b4f1f7c1ab0c0c06c18714596e1750c296b2a\",\"lean/P196/PeriodicCapReturn/LeftFiveCheck.lean\":\"3c972108100045b1d081abb4538f8f4a75bc7445\",\"lean/P196/PeriodicCapReturn/LeftFiveEval.lean\":\"df7b18cd62da719eb8420e6f3aceb20c771f5d6d\",\"lean/P196/PeriodicCapReturn/LeftFiveHead.lean\":\"e6fdbdd42b2ba6950745a459677ee4c1578f7a75\",\"lean/P196/PeriodicCapReturn/LeftFiveHeadArithmetic.lean\":\"bf685b97f2448329ac2156b816c77364a8966860\",\"lean/P196/PeriodicCapReturn/RightRootDomain.lean\":\"2edc0c722640bb8fd39c9ba5439362aab1091e97\",\"lean/P196/PeriodicCapReturn/RootDomain.lean\":\"0251ab55df1de8aa334c3424d819bfc4e1e497d2\",\"lean/P196/PeriodicCapReturn/Width.lean\":\"c4ca5893cbc512a8cf068f7dcab5cdf3cd207f11\",\"lean/P196/UniformCapLeftTailDynamics/Adapter.lean\":\"9f7c90e01fb9fd552d878afbd43821402a29477f\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackward.lean\":\"347f9ce52d2aa63af4173382b547820ee9dfd211\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB00.lean\":\"ac3d93142b2da68e7a2ff9b440b79710308b09e5\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB01.lean\":\"738beb8938f16b6b87dd1402a8c182dc8aa8c726\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB02.lean\":\"e62171885e7c2aef22d28972b6797d5d1e923051\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB03.lean\":\"b43b49817d7842f8bc5cd77e1172bf1a6ada9850\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB04.lean\":\"653df1bbc11a223c4fb1a9b7f8d5255e3f41f1c0\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB05.lean\":\"2f503144f412493886e47af5f330d3a9afde4406\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB06.lean\":\"727bb11f83601cf557de7a00b355a0235966c2cb\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB07.lean\":\"d52f8ee9a60c5b1fc1b81738857244dec2635bda\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB08.lean\":\"bf7e2c9b0dc295f240ab9846b5e092dde26cfeb3\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB09.lean\":\"7f93634b424f848b58f14485f857676a6d1c2ffa\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB10.lean\":\"3a4035b706ca9c6c9ee3215f8902f61d715b1e43\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB11.lean\":\"42ef111129809fd3f36efcfe1854c0cab8d6cfb0\",\"lean/P196/UniformCapLeftTailDynamics/DomainCertificate.lean\":\"d76162aae7eaef9370d778bab49046aad63ae8c4\",\"lean/P196/UniformCapLeftTailDynamics/DomainData.lean\":\"27820f1ced00580cc8522a9e97f0d62a8e3261db\",\"lean/P196/UniformCapLeftTailDynamics/DomainForward.lean\":\"310dc35313fe486f7502552e824be16c1440092b\",\"lean/P196/UniformCapLeftTailDynamics/DomainGraph.lean\":\"40b3342765e2c5fd52fcbb6b09af17ea4d5d2a55\",\"lean/P196/UniformCapLeftTailDynamics/DomainPhases.lean\":\"ced4c81e57201511362dc9b225dcc6586b00d9ab\",\"lean/P196/UniformCapLeftTailDynamics/DomainRelation.lean\":\"06da7ca135c10e1e64bc5f24c397453e716e9b4b\",\"lean/P196/UniformCapLeftTailDynamics/Empty.lean\":\"0374767fffc3716c8a59df8d74951e7376d745f0\",\"lean/P196/UniformCapLeftTailDynamics/Pins.lean\":\"70c34eab83b7fd9b7d7323fd626a56025fe0464d\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThree.lean\":\"7af961ee855824a02d48edebbdbed994cd9b2a7b\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThreeCounterexample.lean\":\"c8f076cb36a1184c6cd524bfa5a277751aef9ada\",\"lean/P196/UniformLeftRootThird/RootPairTwoPhaseThree.lean\":\"8e9bc619ab466f2ae4ded8ebc277552f2d435b37\",\"lean/registry.d/CanonicalBooleanCertificateCompleteness.json\":\"12f8d3cd15a38e33635d69a6b9f3a7dd47c056d3\",\"lean/registry.d/NativeEncodingSafetyCompleteness.json\":\"858f407d3278c902d4d174c457edfc71d4e7b3ec\",\"lean/registry.d/PeriodicCapDynamics.json\":\"ea477e9fc1a95d18e0aecd47dc6ad55bd13d3ce0\",\"lean/registry.d/PeriodicCapLeftFiveHeadArithmetic.json\":\"f779922ab0c5b717e9363ea3005d836936841631\",\"lean/registry.d/PeriodicCapRootRestrictions.json\":\"e968a7afb42da4823d27e0267319e515bd210e73\",\"lean/registry.d/PeriodicCapWidth.json\":\"f282ecff425dbd85185b436bbead7316e47c3bf4\",\"lean/registry.d/UniformLeftRootPairElevenPhaseThree.json\":\"17cf414bbe5a56ba09c3e2aae5927a214145078f\",\"lean/registry.d/UniformLeftRootPairPhaseThree.json\":\"21025df69dfba89c0caef5790251d5af1cd8d9f2\"},\"report_added_to_base\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeVendorRows.lean\":\"1192689d84962e7de4a549481c73f4ac1a542860\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeVendorWitness.lean\":\"bc3decc6adae2b502d8595373599c4b05b155271\",\"lean/registry.d/NativeVendorClosureCompleteness.json\":\"787a13ab33ca4e3bf8942230ef0d2198c8bdd722\"}}],\"context_comparisons\":[{\"source_commit\":\"94fdb0bb7d964404f78698f1a36d32187fbef5c6\",\"base_commit\":\"8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/94fdb0bb7d964404f78698f1a36d32187fbef5c6...8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"94fdb0bb7d964404f78698f1a36d32187fbef5c6\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/NativeVendorClosureCompleteness/README.md\",\"reports/research/NativeVendorClosureCompleteness/canonical_publication_summary.json\",\"reports/research/NativeVendorClosureCompleteness/verification.json\"]}],\"added_input_git_blob_sha1\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean\":\"f287ac4b17b7e0756b324373cd90e13e3f29a4be\",\"lean/P196/PeriodicCapReturn/Dynamics.lean\":\"e10b4f1f7c1ab0c0c06c18714596e1750c296b2a\",\"lean/P196/PeriodicCapReturn/LeftFiveCheck.lean\":\"3c972108100045b1d081abb4538f8f4a75bc7445\",\"lean/P196/PeriodicCapReturn/LeftFiveEval.lean\":\"df7b18cd62da719eb8420e6f3aceb20c771f5d6d\",\"lean/P196/PeriodicCapReturn/LeftFiveHead.lean\":\"e6fdbdd42b2ba6950745a459677ee4c1578f7a75\",\"lean/P196/PeriodicCapReturn/LeftFiveHeadArithmetic.lean\":\"bf685b97f2448329ac2156b816c77364a8966860\",\"lean/P196/PeriodicCapReturn/RightRootDomain.lean\":\"2edc0c722640bb8fd39c9ba5439362aab1091e97\",\"lean/P196/PeriodicCapReturn/RootDomain.lean\":\"0251ab55df1de8aa334c3424d819bfc4e1e497d2\",\"lean/P196/PeriodicCapReturn/Width.lean\":\"c4ca5893cbc512a8cf068f7dcab5cdf3cd207f11\",\"lean/P196/UniformCapLeftTailDynamics/Adapter.lean\":\"9f7c90e01fb9fd552d878afbd43821402a29477f\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackward.lean\":\"347f9ce52d2aa63af4173382b547820ee9dfd211\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB00.lean\":\"ac3d93142b2da68e7a2ff9b440b79710308b09e5\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB01.lean\":\"738beb8938f16b6b87dd1402a8c182dc8aa8c726\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB02.lean\":\"e62171885e7c2aef22d28972b6797d5d1e923051\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB03.lean\":\"b43b49817d7842f8bc5cd77e1172bf1a6ada9850\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB04.lean\":\"653df1bbc11a223c4fb1a9b7f8d5255e3f41f1c0\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB05.lean\":\"2f503144f412493886e47af5f330d3a9afde4406\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB06.lean\":\"727bb11f83601cf557de7a00b355a0235966c2cb\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB07.lean\":\"d52f8ee9a60c5b1fc1b81738857244dec2635bda\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB08.lean\":\"bf7e2c9b0dc295f240ab9846b5e092dde26cfeb3\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB09.lean\":\"7f93634b424f848b58f14485f857676a6d1c2ffa\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB10.lean\":\"3a4035b706ca9c6c9ee3215f8902f61d715b1e43\",\"lean/P196/UniformCapLeftTailDynamics/DomainBackwardB11.lean\":\"42ef111129809fd3f36efcfe1854c0cab8d6cfb0\",\"lean/P196/UniformCapLeftTailDynamics/DomainCertificate.lean\":\"d76162aae7eaef9370d778bab49046aad63ae8c4\",\"lean/P196/UniformCapLeftTailDynamics/DomainData.lean\":\"27820f1ced00580cc8522a9e97f0d62a8e3261db\",\"lean/P196/UniformCapLeftTailDynamics/DomainForward.lean\":\"310dc35313fe486f7502552e824be16c1440092b\",\"lean/P196/UniformCapLeftTailDynamics/DomainGraph.lean\":\"40b3342765e2c5fd52fcbb6b09af17ea4d5d2a55\",\"lean/P196/UniformCapLeftTailDynamics/DomainPhases.lean\":\"ced4c81e57201511362dc9b225dcc6586b00d9ab\",\"lean/P196/UniformCapLeftTailDynamics/DomainRelation.lean\":\"06da7ca135c10e1e64bc5f24c397453e716e9b4b\",\"lean/P196/UniformCapLeftTailDynamics/Empty.lean\":\"0374767fffc3716c8a59df8d74951e7376d745f0\",\"lean/P196/UniformCapLeftTailDynamics/Pins.lean\":\"70c34eab83b7fd9b7d7323fd626a56025fe0464d\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThree.lean\":\"7af961ee855824a02d48edebbdbed994cd9b2a7b\",\"lean/P196/UniformLeftRootThird/RootPairElevenPhaseThreeCounterexample.lean\":\"c8f076cb36a1184c6cd524bfa5a277751aef9ada\",\"lean/P196/UniformLeftRootThird/RootPairTwoPhaseThree.lean\":\"8e9bc619ab466f2ae4ded8ebc277552f2d435b37\",\"lean/registry.d/CanonicalBooleanCertificateCompleteness.json\":\"12f8d3cd15a38e33635d69a6b9f3a7dd47c056d3\",\"lean/registry.d/PeriodicCapDynamics.json\":\"ea477e9fc1a95d18e0aecd47dc6ad55bd13d3ce0\",\"lean/registry.d/PeriodicCapLeftFiveHeadArithmetic.json\":\"f779922ab0c5b717e9363ea3005d836936841631\",\"lean/registry.d/PeriodicCapRootRestrictions.json\":\"e968a7afb42da4823d27e0267319e515bd210e73\",\"lean/registry.d/PeriodicCapWidth.json\":\"f282ecff425dbd85185b436bbead7316e47c3bf4\",\"lean/registry.d/UniformLeftRootPairElevenPhaseThree.json\":\"17cf414bbe5a56ba09c3e2aae5927a214145078f\",\"lean/registry.d/UniformLeftRootPairPhaseThree.json\":\"21025df69dfba89c0caef5790251d5af1cd8d9f2\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeVendorRows.lean\":\"1192689d84962e7de4a549481c73f4ac1a542860\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeVendorWitness.lean\":\"bc3decc6adae2b502d8595373599c4b05b155271\",\"lean/registry.d/NativeVendorClosureCompleteness.json\":\"787a13ab33ca4e3bf8942230ef0d2198c8bdd722\"},\"exact_upstream_adapters\":{\"reports/research/Actual196PositiveSampleProvenance/publication_manifest.json\":\"7b2154f7d847320b440546fe8dd63d4aeb84c32e\",\"reports/research/Actual196PositiveSampleProvenance/schema-binding.json\":\"c649e7eda2ff7d3997535d425001ccc47fb6f8b2\",\"reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json\":\"eef76f55a467695bb171c72c833521e5bd44ba5b\",\"reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json\":\"f7a806414d8fd2790be313ce855c11d1fbe140f6\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json\":\"0edf07fedb109e64283782ba330472757a65f780\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json\":\"664d9463ebfa4063876989f49dc66daab61e62f9\",\"reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json\":\"5e3fe78cd0c678fb9bd4081b01e9081a0ee0169c\",\"research/checkpoints/4363-t240-fifth/verify-labelled21-manifest-bindings.py\":\"3accbdbc2d826ef73ed58b9cf619be029b70cb75\",\"research/checkpoints/4363-t240-fifth/verify-positive-manifest-binding.py\":\"a6c6747a9d0aedb94459aaa9cdff397f01b62cca\",\"reports/research/Actual196NativeSuffixCore/publication_manifest.json\":\"16f0ad70c731a032ef3e8cacca54b50dd5aa7c48\",\"reports/research/Actual196NativeSuffixCore/source_history/publication_manifest.json.before.txt\":\"f2f20642418742bb2484e40fe517cfc67236e886\",\"reports/research/Actual196NativeSuffixCore/source_history/source_manifest.json.before.txt\":\"970e8b87b713fe431d650fe709b81528d8c3a4c0\",\"reports/research/Actual196NativeSuffixCore/source_manifest.json\":\"06be8e23ef4bdaaba756c2f299bad48752d388a5\",\"reports/research/Actual196AnchorNormalForm/source_manifest.json\":\"cbf2310671e5d1a334d738931756f90445341122\",\"reports/research/Actual196AnchorNormalForm/publication_manifest.json\":\"722f73f2a6752f39fc441b6646dc0561c26a3dae\",\"reports/research/Actual196AnchorNormalFormN/source_manifest.json\":\"d1414612398950b531dbb910c9d6c50032dcc792\",\"reports/research/Actual196AnchorNormalFormN/publication_manifest.json\":\"37ab7c6756657583c790b81da9f0d6a831dca82a\",\"reports/research/NativeEncodingClosureCompleteness/source_manifest.json\":\"16ac091b57f0b90c6654915d5c4391f8bfa5f77d\",\"reports/research/NativeEncodingClosureCompleteness/publication_manifest.json\":\"cb637fcd9a1c70cbf6534c251c48076fb0de8950\",\"reports/research/NativeEncodingSafetyCompleteness/source_manifest.json\":\"73fa6a8b645226683350ba1affe72bbc39aef746\",\"reports/research/NativeEncodingSafetyCompleteness/publication_manifest.json\":\"1df7594ab3a0af5e9245e213e9b2ad4a361969b5\",\"reports/research/CanonicalBooleanCertificateCompleteness/source_manifest.json\":\"a33625e592141e92900c37e8cdf8d6b6ac316f6d\",\"reports/research/CanonicalBooleanCertificateCompleteness/publication_manifest.json\":\"22230bd86b0d3bb8c3ef4142e1bd4fb208911840\",\"reports/research/NativeVendorClosureCompleteness/source_manifest.json\":\"93831fcac55fc0ad385f569d3d0e169ef3e2959b\",\"reports/research/NativeVendorClosureCompleteness/publication_manifest.json\":\"a9e0009f846dbd80fd923ee3069c3d8f5696d43d\"},\"historical_original_reports\":[{\"id\":\"anchor\",\"path\":\"reports/research/Actual196AnchorNormalForm/verification.json\",\"git_blob_sha1\":\"12e4c9b7c38c63bfce3ca32b1b81dd5e11d1ba84\",\"sha256\":\"3ac0b8de5038f3e05bc0657a194b53b2aacb78eacfecd7b4fc2aa1848d5a7dce\"},{\"id\":\"anchor_n\",\"path\":\"reports/research/Actual196AnchorNormalFormN/verification.json\",\"git_blob_sha1\":\"23ae9f7bc21285418af8c5beba377ba3ddc9f7e1\",\"sha256\":\"a95ee74614a68744b46dc43a1376fd4dce5ea1ca771c7bb5f76c16d931900585\"},{\"id\":\"closure\",\"path\":\"reports/research/NativeEncodingClosureCompleteness/verification.json\",\"git_blob_sha1\":\"532e182c31180f07c7e41be8be1c2a51de27d7cb\",\"sha256\":\"7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608\"},{\"id\":\"safety\",\"path\":\"reports/research/NativeEncodingSafetyCompleteness/verification.json\",\"git_blob_sha1\":\"5a54f41e315df74440bf92bf7f600448ea0569de\",\"sha256\":\"e4d746ae84e068b65e2a94f3b1fde92d27b3e21de4db120083ee5af8afa1bdd0\"},{\"id\":\"boolean\",\"path\":\"reports/research/CanonicalBooleanCertificateCompleteness/verification.json\",\"git_blob_sha1\":\"d792ecac7b09d10de88b2ff5775e75a852d4a9c5\",\"sha256\":\"4e7050d1afe20417de66232af0ae59f4d508f62a5f563d581dc76a7c440eecbc\"},{\"id\":\"vendor\",\"path\":\"reports/research/NativeVendorClosureCompleteness/verification.json\",\"git_blob_sha1\":\"b21e59063bbae37970afbadd0336053260771ca7\",\"sha256\":\"5e9aaf18e6d1148c7f32c719988944a44d21e82f7e3ac9e1afdfc482097e1408\"}],\"no_new_lean_execution\":true}")
CONFIG_TESTS = "\nclass Pinned8deConfigurationTests(unittest.TestCase):\n    def test_combined_scope_keeps_the_exact_1ee_prefix_and_prior_defaults(self):\n        old = checker.HISTORICAL_EXTENSION_DEFAULTS[\"1f25df2be667bbc9b971016fb356514ea62d5dd8\"]\n        self.assertEqual(len(old), 13)\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[:9], old[:9])\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[9:], (\n            \"docs/audit/history/structural_cap_696a4dd_report.json\",\n            \"reports/research/NativeVendorClosureCompleteness/verification.json\"))\n\n    def test_combined_gate_keeps_its_actual_older_base(self):\n        pin = checker.PINNED_METADATA_REPORTS[\"696a4dd23f2105cf35316b542ea4966293a0efa6\"]\n        self.assertEqual(pin[\"report_base\"], \"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\")\n        self.assertEqual(pin[\"report_sha256\"],\n                         \"3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b\")\n        self.assertEqual(pin[\"patches\"], [\"PeriodicCapGluing\"])\n\n    def test_combined_gate_cannot_be_appended_after_the_1f25_source(self):\n        with self.assertRaisesRegex(checker.EvidenceError, \"exact checked-source context\"):\n            checker.context_binding({\"source_commit\": \"538962eb6e23b6047853d3ecf7e68890fbbbc71a\"},\n                                    \"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86\")\n\n    def vendor_context(self):\n        source = \"94fdb0bb7d964404f78698f1a36d32187fbef5c6\"\n        base = \"8de09b79c55f3ea0921f434b46855cb6280c5e1d\"\n        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])\n        previous = {\"source_commit\": source} | {key: binding[key] for key in (\n            \"source_tree_sha256\", \"registry_sha256\", \"verification_script_sha256\",\n            \"verification_support_sha256\")}\n        return source, base, binding, previous\n\n    def test_vendor_publication_retains_exact_source_identity(self):\n        source, base, binding, previous = self.vendor_context()\n        result = checker.context_binding(previous, base)\n        self.assertEqual(result[\"kind\"], \"pinned-git-comparison\")\n        self.assertEqual(checker.PINNED_METADATA_REPORTS[source][\"report_base\"],\n                         \"696a4dd23f2105cf35316b542ea4966293a0efa6\")\n\n    def test_vendor_publication_cannot_hide_a_source_change(self):\n        source, base, binding, previous = self.vendor_context()\n        binding[\"complete_changed_paths\"].append(\"lean/P196/Old.lean\")\n        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):\n            with self.assertRaisesRegex(checker.EvidenceError, \"mathematical or verification input\"):\n                checker.context_binding(previous, base)\n\n    def test_vendor_publication_rejects_wrong_report_fingerprint(self):\n        source, base, binding, previous = self.vendor_context()\n        previous[\"registry_sha256\"] = \"0\" * 64\n        with self.assertRaisesRegex(checker.EvidenceError, \"context fingerprint mismatch\"):\n            checker.context_binding(previous, base)\n"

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
            "92fe37ae450cc0793fab8b2812ca0af6f72998cac84995e291c4e722cf14ba9c"),
        "lean_input_manifest.json": (
            "docs/audit/lean_input_manifest.json",
            "339153385c0e0386b85f17a2ddeb7697d8003b7188a2807510d5d3b7914b5c7c"),
        "composition_validation.json": (
            "docs/audit/current_composition_validation.json",
            "2ca2e6ea6151b48e7f657297c1044360af73f40b3438a079601fb274a67e0d8b"),
    }
    result = {}
    for name, (path, digest) in expected.items():
        body = path_at(ROOT, path).read_bytes()
        require(sha256(body) == digest, "Accepted 1f25 metadata changed: " + path)
        result[name] = body
    return result

def validate_retained_prefix(old_receipt, old_manifest, prefix_receipt, prefix_manifest, count):
    require(prefix_receipt["status"] == prefix_manifest["status"] == "passed",
            "Retained prefix was not accepted")
    require(old_receipt["baseline"] == prefix_receipt["baseline"]
            and old_receipt["extensions"][:count] == prefix_receipt["extensions"]
            and len(prefix_receipt["extensions"]) == count,
            "Retained prefix differs from exact earlier accepted execution records")
    require(old_manifest["verified_source_commits"][:count+1] == prefix_manifest["verified_source_commits"]
            and old_manifest["verified_ci_runs"][:count+1] == prefix_manifest["verified_ci_runs"],
            "Retained prefix source/run ordering differs")
    require(all(old_manifest["input_git_blob_sha1"].get(p) == oid
                for p, oid in prefix_manifest["input_git_blob_sha1"].items()),
            "Retained prefix contains a changed or missing mathematical input")

def retained_prefix(root, old_receipt, old_manifest):
    pin = SEED["retained_prefix"]
    body = path_at(root, pin["path"]).read_bytes()
    require(sha256(body) == pin["sha256"], "Exact retained 1ee history archive changed")
    with tarfile.open(fileobj=io.BytesIO(body), mode="r:gz") as archive:
        members = archive.getmembers()
        require(len(members) == len(pin["members"]) and
                sorted(m.name for m in members) == sorted(pin["members"])
                and all(m.isfile() and m.size < 2*1024*1024 for m in members),
                "Retained prefix archive has unexpected members or types")
        raw = {m.name: archive.extractfile(m).read() for m in members}
    expected = {"lean_ci_verification.json": pin["receipt_sha256"],
                "lean_input_manifest.json": pin["manifest_sha256"],
                "composition_validation.json": pin["composition_sha256"]}
    require(set(raw) == set(expected) and all(sha256(raw[n]) == digest for n, digest in expected.items()),
            "Retained prefix member identity differs")
    receipt = json.loads(raw["lean_ci_verification.json"])
    manifest = json.loads(raw["lean_input_manifest.json"])
    summary = json.loads(raw["composition_validation.json"])
    require(receipt["audited_commit"] == manifest["baseline_commit"] == pin["source_commit"]
            and summary["status"] == "passed" and not summary["errors"],
            "Retained prefix source/summary differs")
    validate_retained_prefix(old_receipt, old_manifest, receipt, manifest, pin["extensions"])
    return receipt, manifest, summary

def validate_structural_receipts(record, members, raw):
    source = json.loads(members[record["source_receipt_member"]])
    publication = json.loads(members[record["publication_receipt_member"]])
    bundle = json.loads(members[record["bundle_receipt_member"]])
    require(source["commit"] == record["source_commit"] and source["base"] == record["base"]
            and source["bootstrap"] == record["run"]["head_sha"]
            and source["main_before_gate"] == record["workflow_merge_parent"]
            and source["parents"] == record["source_parents"],
            "Structural source preparation receipt differs")
    require(source["tree"] == git("rev-parse", record["source_commit"] + "^{tree}").decode().strip(),
            "Structural source tree differs")
    require(publication["status"] == "PUSH_SUCCEEDED_READBACK_MATCH"
            and publication["force"] is False and
            publication["commit"] == publication["readback"] == record["source_commit"]
            and publication["expected_previous"] == record["workflow_merge_parent"]
            and publication["report_sha256"] == sha256(raw),
            "Structural publication readback does not bind the exact successful report")
    payload = members[record["source_bundle_member"]]
    require(bundle["head"] == record["source_commit"] and bundle["prerequisite"] == record["base"]
            and bundle["bytes"] == len(payload) and bundle["sha256"] == sha256(payload),
            "Retained structural source bundle identity differs")
    target = BASE / "retained-structural-source.bundle"
    target.write_bytes(payload)
    heads = git("bundle", "list-heads", str(target)).decode().splitlines()
    require(heads and all(line.split()[0] == record["source_commit"] for line in heads),
            "Retained structural source bundle has an unexpected head")
    require(subprocess.run(["git", "bundle", "verify", str(target)], cwd=ROOT,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0,
            "Retained structural source bundle does not verify against its original prerequisite")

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

    def prefix_fixture(self):
        r = {"status": "passed", "baseline": {"source": "a"}, "extensions": [{"id": "first"}]}
        m = {"status": "passed", "verified_source_commits": ["a", "b"], "verified_ci_runs": [1, 2],
             "input_git_blob_sha1": {"lean/P196/Old.lean": "old"}}
        old_r = copy.deepcopy(r); old_r["extensions"].append({"id": "later"})
        old_m = copy.deepcopy(m); old_m["verified_source_commits"].append("c")
        old_m["verified_ci_runs"].append(3); old_m["input_git_blob_sha1"]["lean/P196/Later.lean"] = "later"
        return old_r, old_m, r, m
    def test_accept_exact_retained_execution_prefix(self):
        validate_retained_prefix(*self.prefix_fixture(), 1)
    def test_reject_changed_retained_prefix_execution(self):
        old_r, old_m, r, m = self.prefix_fixture(); r["extensions"][0]["id"] = "different"
        with self.assertRaisesRegex(ValueError, "execution records"):
            validate_retained_prefix(old_r, old_m, r, m, 1)
    def test_reject_changed_retained_prefix_input(self):
        old_r, old_m, r, m = self.prefix_fixture(); m["input_git_blob_sha1"]["lean/P196/Old.lean"] = "changed"
        with self.assertRaisesRegex(ValueError, "mathematical input"):
            validate_retained_prefix(old_r, old_m, r, m, 1)
    def test_reject_reordered_retained_prefix_runs(self):
        old_r, old_m, r, m = self.prefix_fixture(); m["verified_ci_runs"].reverse()
        with self.assertRaisesRegex(ValueError, "ordering"):
            validate_retained_prefix(old_r, old_m, r, m, 1)

def main():
    guardlog = io.StringIO()
    guard = unittest.TextTestRunner(stream=guardlog, verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(InstallerGuardTests))
    require(guard.wasSuccessful() and guard.testsRun == 12, "Installer rejection guards failed")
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
    prefix_receipt, prefix_manifest, prefix_summary = retained_prefix(ROOT, old_receipt, old_manifest)
    keep_count = SEED["retained_prefix"]["extensions"]
    checker = ROOT / "tools/check_composed_evidence.py"
    testfile = ROOT / "tools/test_check_composed_evidence.py"
    old_code, old_tests = checker.read_bytes(), testfile.read_bytes()
    require(sha256(old_code) == "97927e94c593c5b26e3cc6370cc8d7e81b4b22714a816291de728264064d70ee",
            "Accepted 1f25 checker differs")
    require(sha256(old_tests) == "29d24803ad90046da66ef4eb350fa842e7f1fdf9c63bae0f4c96171de5c1c4bb",
            "Accepted 1f25 regression source differs")
    sys.path.insert(0, str(ROOT / "tools"))
    import check_composed_evidence as e
    commits = {SEED["target"], SEED["previous"], SEED["retained_prefix"]["source_commit"]}
    for record in SEED["original_executions"]:
        commits.update((record["source_commit"], record["base"], record["run"]["head_sha"]))
    for context in SEED["context_comparisons"]:
        commits.update((context["source_commit"], context["base_commit"]))
    for commit in sorted(commits):
        ensure_commit(commit)
    snap = e.snapshot(ROOT)
    current, upstream = snap["input_git_blob_sha1"], mapping(SEED["target"])
    require(len(current) == SEED["expected"]["mathematical_inputs"] and set(current) == set(upstream),
            "Current input universe is not exact 8de")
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
        report_target = path_at(ROOT, record["report_path"])
        if report_target.exists():
            require(report_target.read_bytes() == raw, "Canonical report path differs from original artifact")
        else:
            require(record["id"] == "structural_cap", "Existing original research report is missing")
            pending[record["report_path"]] = raw
            report_target.parent.mkdir(parents=True, exist_ok=True)
            report_target.write_bytes(raw)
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
        for path, oid in record.get("extra_controller_blobs", {}).items():
            require(git_blob(git("show", report["source_commit"] + ":" + path)) == oid
                    and git("show", report["source_commit"] + ":" + path)
                        == git("show", ci["workflow_head_sha"] + ":" + path),
                    "Original supplementary controller identity differs")
        if ci["workflow_head_sha"] != report["source_commit"]:
            require(record["workflow_preparation_kind"] == "merge-current-main"
                    and record["source_parents"] ==
                        [ci["workflow_head_sha"], record["workflow_merge_parent"]],
                    "Workflow source is not the exact recorded main reconciliation")
            additive_inputs(mapping(ci["workflow_head_sha"]), mapping(report["source_commit"]),
                            record["workflow_merge_added_inputs"])
            additive_inputs(mapping(report["base"]), mapping(report["source_commit"]),
                            record["report_added_to_base"])
            changed = git("diff", "--name-only", ci["workflow_head_sha"],
                          report["source_commit"]).decode().splitlines()
            require(sorted(changed) == sorted(record["workflow_head_to_source_paths"]),
                    "Workflow preparation changed unrecorded paths")
        if record["id"] == "structural_cap":
            validate_structural_receipts(record, members, raw)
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
            "Final report does not bind every 8de mathematical input")
    prior_report = json.loads(path_at(ROOT, e.DEFAULT_EXTENSIONS[keep_count-1]).read_bytes())
    require(prior_report["source_commit"] == prefix_manifest["verified_source_commits"][-1],
            "Retained prefix report is not the recorded last checked source")
    contexts = {}
    for context in SEED["context_comparisons"]:
        matching = [report for report in reports if report["source_commit"] == context["source_commit"]]
        require(len(matching) == 1, "Publication context lacks its unique original report")
        contexts[(context["source_commit"], context["base_commit"])] = validate_context(context, matching[0])
    code = old_code.decode()
    parsed = ast.parse(code)
    defaults = [node for node in parsed.body if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "DEFAULT_EXTENSIONS" for t in node.targets)]
    require(len(defaults) == 1, "Ambiguous checker defaults declaration")
    node = defaults[0]
    old_paths = ast.literal_eval(node.value)
    require(len(old_paths) == 13 and tuple(old_paths) == e.DEFAULT_EXTENSIONS,
            "Accepted 1f25 ordered scopes differ")
    new_paths = tuple(old_paths[:keep_count]) + tuple(record["report_path"] for record in SEED["original_executions"])
    lines = code.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno] = [
        "DEFAULT_EXTENSIONS = " + pprint.pformat(new_paths, width=100) + "\n"]
    code = "".join(lines)
    insert = "\n# Exact 8de retained gate; no verifier or acceptance-rule change.\n"
    insert += "HISTORICAL_EXTENSION_DEFAULTS = {" + repr(SEED["previous"]) + ": " + pprint.pformat(tuple(old_paths), width=100) + "}\n"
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
    for class_name in ("Pinned865ConfigurationTests", "Pinned1f25ConfigurationTests"):
        start = tests.index("class " + class_name + "(")
        stop = tests.find("\nclass ", start + 1)
        if stop < 0:
            stop = tests.index('\nif __name__ == "__main__":', start)
        block = tests[start:stop]
        require(block.count("checker.DEFAULT_EXTENSIONS") == 2,
                "Historical default configuration tests differ")
        block = block.replace("checker.DEFAULT_EXTENSIONS",
                              "checker.HISTORICAL_EXTENSION_DEFAULTS[" + repr(SEED["previous"]) + "]")
        tests = tests[:start] + block + tests[stop:]
    require(tests.count('\nif __name__ == "__main__":') == 1, "Ambiguous focused-test insertion point")
    tests = tests.replace('\nif __name__ == "__main__":',
                          "\n" + CONFIG_TESTS + '\nif __name__ == "__main__":', 1)
    compile(tests, str(testfile), "exec")
    testfile.write_text(tests)
    regression = BASE / "8de-regression.log"
    with regression.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover",
                               "-s", "tools", "-p", "test_check_composed_evidence.py"],
                              cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    expected_tests = 88
    require(done.returncode == 0 and ("Ran " + str(expected_tests) + " tests").encode() in regression.read_bytes()
            and re.search(rb"(?:^|\n)OK\s*$", regression.read_bytes()), "Focused 8de regression gate failed")
    summary_path = BASE / "8de-composition.json"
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
    require(summary["input_git_blob_sha1"] == current and len(summary["extensions"]) == 11,
            "Strict composition input/ordered-cohort universe differs")
    for result, execution in zip(summary["extensions"][-2:], executions):
        execution["composition_context"] = result

    history_path = "docs/audit/history/composed_active_1f25df2.tar.gz"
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
            "Existing 1f25 history has different original bytes")
    pending[history_path] = history_raw
    index = BASE / "proof-index-8de"
    require(not index.exists(), "Unexpected proof-only temporary index")
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree", SEED["target"], env=env)
    oid = git("hash-object", "-w", periodic["path"]).decode().strip()
    require(oid == periodic["current_blob"], "Current corrected registry Git identity differs")
    git("update-index", "--cacheinfo", "100644," + oid + "," + periodic["path"], env=env)
    tree = git("write-tree", env=env).decode().strip()
    lean_tree = git("rev-parse", tree + ":lean").decode().strip()
    context_path = "docs/audit/registry_metadata_context_8de09b7.json"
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
    records_path = "docs/audit/history/retained_8de_workflow_records.json"
    pending[records_path] = encode({
        "schema": 1, "executions": observations, "context": context,
        "no_new_lean_execution": True,
        "original_research_reports_preserved": SEED["historical_original_reports"],
    })
    summary_repo = "docs/audit/current_composition_validation.json"
    pending[summary_repo] = summary_raw
    tests_repo = "docs/audit/history/8de_composition_regression.log"
    guards_repo = "docs/audit/history/8de_installer_guard_tests.log"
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
        verified_source_commits=prefix_manifest["verified_source_commits"] + [r["source_commit"] for r in reports],
        verified_ci_runs=prefix_manifest["verified_ci_runs"] + [r["run"]["id"] for r in SEED["original_executions"]],
        identity_and_composition_validation=validation)
    manifest_raw = encode(manifest)
    cov = summary["coverage"]
    receipt = copy.deepcopy(old_receipt)
    receipt.update(
        audited_commit=SEED["target"], upstream_main_commit=SEED["target"], claim=summary["claim"],
        extensions=prefix_receipt["extensions"] + executions, coverage=cov,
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
        "Twelve original successful canonical executions cover one full baseline and eleven exact changed-mode "
        "scopes. The changed-1ee structural gate rechecks the exact 43-module delta through 696; the NativeVendor "
        "gate adds its exact two-module changed-696 scope. Earlier 865 and 1f25 compositions remain immutable "
        "history. This retained-evidence validation performed no Lean build or kernel replay.")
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
    receipt["history"]["previous_1f25_composition"] = {
        "path": history_path, "sha256": sha256(history_raw), "members": sorted(old_raw),
        "counts": old_receipt["counts"], "receipt_sha256": sha256(old_raw["lean_ci_verification.json"]),
        "manifest_sha256": sha256(old_raw["lean_input_manifest.json"]),
        "source_commit": SEED["previous"], "original_member_bytes_exact": True,
    }
    receipt["coverage_consolidation"] = {
        "retained_prefix": SEED["retained_prefix"],
        "retained_prefix_extensions": keep_count,
        "previous_current_receipt_preserved": history_path,
        "superseded_current_extension_paths": list(e.DEFAULT_EXTENSIONS[keep_count:]),
        "reason": "The actual successful 43-module structural gate uses --changed 1ee, so it follows the exact accepted 1ee prefix instead of being misrepresented as changed from 1f25.",
        "earlier_acceptances_invalidated": False,
        "core_checker_functions_unchanged": True,
    }
    receipt["retained_8de_workflow_records"] = {
        "path": records_path, "sha256": sha256(pending[records_path])}
    receipt["limits"] = summary["limits"] + [
        "Current 6860-module coverage is the union of a 6578-module full baseline and eleven original changed-mode scopes; no single full 6860-module execution is asserted.",
        "The structural-cap gate selected 43 modules, 11 groups and 75 endpoint entries with 43 fresh replays and zero cached acceptances against exact 1ee. The subsequent NativeVendor gate selected two modules and nine entries with two fresh replays and zero cached acceptances against exact 696.",
        "The newest reports already contain corrected ScalarPairing prose. Their only approved old/current metadata difference is the exact PeriodicCapGluing scope string; raw reports and both input fingerprints remain separately bound.",
        "All preceding accepted receipts and original successful, failed, source-reconstruction and publication attempts remain preserved; metadata validation does not rerun those proofs.",
        "Upstream current and historical source-manifest schema adapters remain exact and intact.",
        "Final organization audit and main publication remain separate gates; neither is claimed by this proof-evidence receipt.",
    ]
    intake_path = "docs/audit/8de_proof_intake.json"
    pending[intake_path] = encode({
        "schema": 1, "status": "passed", "previous_accepted_snapshot": SEED["previous"],
        "current_snapshot": SEED["target"], "counts": receipt["counts"],
        "all_previous_mathematical_inputs_unchanged": True, "added_inputs": added,
        "new_modules": sorted(set(reports[-1]["source_modules_sha256"])
                              - {e.module_name(path) for path in old_manifest["input_git_blob_sha1"]
                                 if e.is_module_input(path)}),
        "coverage_consolidation": receipt["coverage_consolidation"],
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
    print("CURRENT_1F25_EVIDENCE_READY " + json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
