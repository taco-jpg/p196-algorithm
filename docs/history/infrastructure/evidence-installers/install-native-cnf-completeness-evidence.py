#!/usr/bin/env python3
"""Bind the retained NativeCNF gate to exact 7b16 inputs; no Lean invocation."""
import argparse,ast,copy,gzip,hashlib,io,json,os,pprint,re,stat,subprocess,sys,tarfile,unittest,urllib.request,urllib.parse,zipfile
from pathlib import Path,PurePosixPath
REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
MAX_ARCHIVE_BYTES=12*1024*1024
MAX_MEMBER_BYTES=24*1024*1024
ROOT=Path(os.environ.get("P196_EVIDENCE_ROOT",os.environ.get("GITHUB_WORKSPACE",Path.cwd()))).resolve()
BASE=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"p196-active-7b16-finalize"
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






SEED = json.loads("{\"schema\":1,\"target\":\"7b16b676a887cc04a4eef76baf61eee4e063b07e\",\"previous\":\"8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"previous_accepted_integration_commit\":\"b6c622817a45ce4108bfaa1e2ea757a95f0dfc56\",\"expected\":{\"active_modules\":6862,\"registered_projects\":562,\"endpoint_entries\":12248,\"mathematical_inputs\":7126},\"expected_unique_endpoint_names\":11651,\"expected_input_fingerprint_sha256\":\"f7705999e2df66d11c5c78eeefe85c01165065dabe713f2f4a63d843d9f2f0e2\",\"original_executions\":[{\"id\":\"cnf\",\"run\":{\"id\":51596903195,\"head_sha\":\"d81b252ba92910b0190bb55661abd63cbf44f485\",\"status\":\"completed\",\"conclusion\":\"success\",\"event\":\"push\",\"path\":\".github/workflows/research-41ada-native-cnf-clause-completeness.yml\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51596903195\",\"run_attempt\":1,\"created_at\":\"2026-12-24T13:41:10Z\",\"updated_at\":\"2026-12-24T13:45:12Z\"},\"job\":{\"id\":159475769336,\"run_id\":51596903195,\"status\":\"completed\",\"conclusion\":\"success\",\"html_url\":\"https://github.com/taco-jpg/p196-algorithm/actions/runs/51596903195/job/159475769336\",\"head_sha\":\"d81b252ba92910b0190bb55661abd63cbf44f485\",\"started_at\":\"2026-12-24T13:41:18Z\",\"completed_at\":\"2026-12-24T13:45:12Z\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1,\"started_at\":\"2026-12-24T13:41:19Z\",\"completed_at\":\"2026-12-24T13:41:20Z\"},{\"name\":\"Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2,\"started_at\":\"2026-12-24T13:41:20Z\",\"completed_at\":\"2026-12-24T13:42:00Z\"},{\"name\":\"Install pinned Lean toolchain manager\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":3,\"started_at\":\"2026-12-24T13:42:00Z\",\"completed_at\":\"2026-12-24T13:42:01Z\"},{\"name\":\"Restore source-bound verification cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4,\"started_at\":\"2026-12-24T13:42:01Z\",\"completed_at\":\"2026-12-24T13:42:46Z\"},{\"name\":\"Reconcile current main without changing verified source bytes\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5,\"started_at\":\"2026-12-24T13:42:46Z\",\"completed_at\":\"2026-12-24T13:43:22Z\"},{\"name\":\"Run repository tooling regression tests\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":6,\"started_at\":\"2026-12-24T13:43:22Z\",\"completed_at\":\"2026-12-24T13:43:24Z\"},{\"name\":\"Run unchanged source verification gate\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":7,\"started_at\":\"2026-12-24T13:43:24Z\",\"completed_at\":\"2026-12-24T13:43:53Z\"},{\"name\":\"Retain full diagnostics for failed owned modules\",\"status\":\"completed\",\"conclusion\":\"skipped\",\"number\":8,\"started_at\":\"2026-12-24T13:43:53Z\",\"completed_at\":\"2026-12-24T13:43:53Z\"},{\"name\":\"Preserve successful source-bound receipt\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":9,\"started_at\":\"2026-12-24T13:43:53Z\",\"completed_at\":\"2026-12-24T13:43:53Z\"},{\"name\":\"Regenerate catalogs and check local references\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":10,\"started_at\":\"2026-12-24T13:43:53Z\",\"completed_at\":\"2026-12-24T13:44:26Z\"},{\"name\":\"Commit verified receipt and generated catalogs to isolated branch\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":11,\"started_at\":\"2026-12-24T13:44:26Z\",\"completed_at\":\"2026-12-24T13:44:50Z\"},{\"name\":\"Publish verified reconciliation to main without force\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":12,\"started_at\":\"2026-12-24T13:44:50Z\",\"completed_at\":\"2026-12-24T13:44:51Z\"},{\"name\":\"Retain exact verification evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":13,\"started_at\":\"2026-12-24T13:44:51Z\",\"completed_at\":\"2026-12-24T13:44:53Z\"},{\"name\":\"Preserve verified dependency cache\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":14,\"started_at\":\"2026-12-24T13:44:53Z\",\"completed_at\":\"2026-12-24T13:45:10Z\"},{\"name\":\"Post Run actions/checkout@v4\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":28,\"started_at\":\"2026-12-24T13:45:10Z\",\"completed_at\":\"2026-12-24T13:45:10Z\"},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":29,\"started_at\":\"2026-12-24T13:45:10Z\",\"completed_at\":\"2026-12-24T13:45:10Z\"}]},\"artifact\":{\"id\":17772223386,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc3MjIyMzM4Ng==\",\"name\":\"native-cnf-clause-completeness-51596903195-1\",\"size_in_bytes\":1567596,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17772223386\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17772223386/zip\",\"expired\":false,\"digest\":\"sha256:6e75a4f95ae76039c5ba65ba1be7a3047082c8631d2a498d2bb0b7797b1d4e30\",\"created_at\":\"2026-12-24T13:44:52Z\",\"updated_at\":\"2026-12-24T13:44:52Z\",\"expires_at\":\"2027-01-23T13:44:52Z\",\"workflow_run\":{\"id\":51596903195,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"research/41ada-native-cnf-clause-completeness\",\"head_sha\":\"d81b252ba92910b0190bb55661abd63cbf44f485\"}},\"report_path\":\"reports/research/NativeCNFClauseCompleteness/verification.json\",\"report_blob\":\"db6eae0d7fc7df03b256a9ad262725240d89c7b3\",\"report_sha256\":\"aad841492d05af6cf808da083747b47817dc320197325bb3b17a531d620a3e11\",\"report_basename\":\"native-cnf-clause-completeness-verification.json\",\"log_basename\":\"native-cnf-clause-completeness-verification.log\",\"archive_path\":\"docs/audit/history/native_cnf_ce36d08_artifact.zip\",\"source_commit\":\"ce36d081720e92d389cb1f49121bef011ff8c33f\",\"base\":\"8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"counts\":{\"selected_modules\":2,\"audited_projects\":1,\"endpoint_entries\":26,\"cached_replay_keys\":0,\"fresh_replays\":2},\"required_steps\":[\"Reconcile current main without changing verified source bytes\",\"Run unchanged source verification gate\",\"Preserve successful source-bound receipt\",\"Publish verified reconciliation to main without force\"],\"source_parents\":[\"d81b252ba92910b0190bb55661abd63cbf44f485\"],\"workflow_blob\":\"749e1056116676e33c15599f7a88514d524b7fb0\",\"workflow_preparation_kind\":\"documentation-only\",\"workflow_head_to_source_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/endpoints.csv\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\"]}],\"context_comparisons\":[{\"source_commit\":\"94fdb0bb7d964404f78698f1a36d32187fbef5c6\",\"base_commit\":\"8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/94fdb0bb7d964404f78698f1a36d32187fbef5c6...8de09b79c55f3ea0921f434b46855cb6280c5e1d\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"94fdb0bb7d964404f78698f1a36d32187fbef5c6\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/NativeVendorClosureCompleteness/README.md\",\"reports/research/NativeVendorClosureCompleteness/canonical_publication_summary.json\",\"reports/research/NativeVendorClosureCompleteness/verification.json\"]},{\"source_commit\":\"ce36d081720e92d389cb1f49121bef011ff8c33f\",\"base_commit\":\"7b16b676a887cc04a4eef76baf61eee4e063b07e\",\"comparison_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...7b16b676a887cc04a4eef76baf61eee4e063b07e\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"ce36d081720e92d389cb1f49121bef011ff8c33f\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/NativeCNFClauseCompleteness/README.md\",\"reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json\",\"reports/research/NativeCNFClauseCompleteness/verification.json\"]}],\"added_input_git_blob_sha1\":{\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseRules.lean\":\"9084694205a0edde1649dde85fe217e3d5437882\",\"lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseSemantics.lean\":\"1d4bad7763af388e0aa94ba021fba070d6f39e1c\",\"lean/registry.d/NativeCNFClauseCompleteness.json\":\"27d717248ccafd5986d9a35cf115357cd341d24e\"},\"exact_upstream_adapters\":{\"reports/research/Actual196PositiveSampleProvenance/publication_manifest.json\":\"7b2154f7d847320b440546fe8dd63d4aeb84c32e\",\"reports/research/Actual196PositiveSampleProvenance/schema-binding.json\":\"c649e7eda2ff7d3997535d425001ccc47fb6f8b2\",\"reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json\":\"eef76f55a467695bb171c72c833521e5bd44ba5b\",\"reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json\":\"f7a806414d8fd2790be313ce855c11d1fbe140f6\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json\":\"0edf07fedb109e64283782ba330472757a65f780\",\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json\":\"664d9463ebfa4063876989f49dc66daab61e62f9\",\"reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json\":\"5e3fe78cd0c678fb9bd4081b01e9081a0ee0169c\",\"research/checkpoints/4363-t240-fifth/verify-labelled21-manifest-bindings.py\":\"3accbdbc2d826ef73ed58b9cf619be029b70cb75\",\"research/checkpoints/4363-t240-fifth/verify-positive-manifest-binding.py\":\"a6c6747a9d0aedb94459aaa9cdff397f01b62cca\",\"reports/research/Actual196NativeSuffixCore/publication_manifest.json\":\"16f0ad70c731a032ef3e8cacca54b50dd5aa7c48\",\"reports/research/Actual196NativeSuffixCore/source_history/publication_manifest.json.before.txt\":\"f2f20642418742bb2484e40fe517cfc67236e886\",\"reports/research/Actual196NativeSuffixCore/source_history/source_manifest.json.before.txt\":\"970e8b87b713fe431d650fe709b81528d8c3a4c0\",\"reports/research/Actual196NativeSuffixCore/source_manifest.json\":\"06be8e23ef4bdaaba756c2f299bad48752d388a5\",\"reports/research/Actual196AnchorNormalForm/source_manifest.json\":\"cbf2310671e5d1a334d738931756f90445341122\",\"reports/research/Actual196AnchorNormalForm/publication_manifest.json\":\"722f73f2a6752f39fc441b6646dc0561c26a3dae\",\"reports/research/Actual196AnchorNormalFormN/source_manifest.json\":\"d1414612398950b531dbb910c9d6c50032dcc792\",\"reports/research/Actual196AnchorNormalFormN/publication_manifest.json\":\"37ab7c6756657583c790b81da9f0d6a831dca82a\",\"reports/research/NativeEncodingClosureCompleteness/source_manifest.json\":\"16ac091b57f0b90c6654915d5c4391f8bfa5f77d\",\"reports/research/NativeEncodingClosureCompleteness/publication_manifest.json\":\"cb637fcd9a1c70cbf6534c251c48076fb0de8950\",\"reports/research/NativeEncodingSafetyCompleteness/source_manifest.json\":\"73fa6a8b645226683350ba1affe72bbc39aef746\",\"reports/research/NativeEncodingSafetyCompleteness/publication_manifest.json\":\"1df7594ab3a0af5e9245e213e9b2ad4a361969b5\",\"reports/research/CanonicalBooleanCertificateCompleteness/source_manifest.json\":\"a33625e592141e92900c37e8cdf8d6b6ac316f6d\",\"reports/research/CanonicalBooleanCertificateCompleteness/publication_manifest.json\":\"22230bd86b0d3bb8c3ef4142e1bd4fb208911840\",\"reports/research/NativeVendorClosureCompleteness/source_manifest.json\":\"93831fcac55fc0ad385f569d3d0e169ef3e2959b\",\"reports/research/NativeVendorClosureCompleteness/publication_manifest.json\":\"a9e0009f846dbd80fd923ee3069c3d8f5696d43d\",\"reports/research/NativeCNFClauseCompleteness/source_manifest.json\":\"7e566f6c06a4903ecaad533a8b3b5730e9d095f6\",\"reports/research/NativeCNFClauseCompleteness/publication_manifest.json\":\"d1cf9475b9322b66ecc886d90a26a35bcb062f08\"},\"historical_original_reports\":[{\"id\":\"cnf\",\"path\":\"reports/research/NativeCNFClauseCompleteness/verification.json\",\"git_blob_sha1\":\"db6eae0d7fc7df03b256a9ad262725240d89c7b3\",\"sha256\":\"aad841492d05af6cf808da083747b47817dc320197325bb3b17a531d620a3e11\"}],\"no_new_lean_execution\":true}")
CONFIG_TESTS = "\nclass Pinned7b16ConfigurationTests(unittest.TestCase):\n    def test_cnf_pin_appends_to_the_preserved_twelve_execution_union(self):\n        self.assertGreaterEqual(len(checker.DEFAULT_EXTENSIONS), 12)\n        self.assertEqual(checker.DEFAULT_EXTENSIONS[11],\n                         \"reports/research/NativeCNFClauseCompleteness/verification.json\")\n        pin = checker.PINNED_METADATA_REPORTS[\"ce36d081720e92d389cb1f49121bef011ff8c33f\"]\n        self.assertEqual(pin[\"report_base\"], \"8de09b79c55f3ea0921f434b46855cb6280c5e1d\")\n        self.assertEqual(pin[\"report_sha256\"],\n                         \"aad841492d05af6cf808da083747b47817dc320197325bb3b17a531d620a3e11\")\n        self.assertEqual(pin[\"patches\"], [\"PeriodicCapGluing\"])\n\n    def context_fixture(self):\n        source = \"ce36d081720e92d389cb1f49121bef011ff8c33f\"\n        base = \"7b16b676a887cc04a4eef76baf61eee4e063b07e\"\n        binding = copy.deepcopy(checker.CONTEXT_BINDINGS[(source, base)])\n        previous = {\"source_commit\": source} | {key: binding[key] for key in (\n            \"source_tree_sha256\", \"registry_sha256\", \"verification_script_sha256\",\n            \"verification_support_sha256\")}\n        return source, base, binding, previous\n\n    def test_cnf_publication_context_preserves_original_report_identity(self):\n        source, base, binding, previous = self.context_fixture()\n        result = checker.context_binding(previous, base)\n        self.assertEqual(result[\"kind\"], \"pinned-git-comparison\")\n        self.assertEqual(result[\"registry_sha256\"],\n                         checker.PINNED_METADATA_REPORTS[source][\"reported_registry_sha256\"])\n\n    def test_cnf_context_cannot_hide_a_verifier_edit(self):\n        source, base, binding, previous = self.context_fixture()\n        binding[\"complete_changed_paths\"].append(\"tools/verify.py\")\n        with patch.dict(checker.CONTEXT_BINDINGS, {(source, base): binding}):\n            with self.assertRaisesRegex(checker.EvidenceError, \"mathematical or verification input\"):\n                checker.context_binding(previous, base)\n\n    def test_cnf_context_rejects_a_wrong_report_fingerprint(self):\n        source, base, binding, previous = self.context_fixture()\n        previous[\"source_tree_sha256\"] = \"0\" * 64\n        with self.assertRaisesRegex(checker.EvidenceError, \"context fingerprint mismatch\"):\n            checker.context_binding(previous, base)\n"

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
            "caaed99f3baab9f0f8e7a3bdf75578e9c22fe170cf7326b4a6df00dc3c2c279d"),
        "lean_input_manifest.json": (
            "docs/audit/lean_input_manifest.json",
            "2a7443112ce6dad9469bfaac2359f1b8625572330eea8869d1b8cb0a0e15c231"),
        "composition_validation.json": (
            "docs/audit/current_composition_validation.json",
            "73c06dd46c0442a9f89d8373be7d530db7e9be15382f8848e6eaab701222ebca"),
    }
    result = {}
    for name, (path, digest) in expected.items():
        body = path_at(ROOT, path).read_bytes()
        require(sha256(body) == digest, "Accepted 8de metadata changed: " + path)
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
    require(sha256(old_code) == "c54230d38a4bfe1d6a6dd480e700bcb95344818cc2bc470dd6552d56fc526e51",
            "Accepted 8de checker differs")
    require(sha256(old_tests) == "7f37e75093bd6e9bde301ca1adefadb3f01f157f505845668b0338760938396e",
            "Accepted 8de regression source differs")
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
            "Current input universe is not exact 7b16")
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
                require(record["id"] == "cnf"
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
            "Final report does not bind every 7b16 mathematical input")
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
    require(len(old_paths) == 11 and tuple(old_paths) == e.DEFAULT_EXTENSIONS,
            "Accepted 8de ordered scopes differ")
    new_paths = tuple(old_paths) + tuple(record["report_path"] for record in SEED["original_executions"])
    lines = code.splitlines(keepends=True)
    lines[node.lineno-1:node.end_lineno] = [
        "DEFAULT_EXTENSIONS = " + pprint.pformat(new_paths, width=100) + "\n"]
    code = "".join(lines)
    insert = "\n# Exact 7b16 retained gate; no verifier or acceptance-rule change.\n"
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
    require(tests.count("checker.DEFAULT_EXTENSIONS[9:]") == 1,
            "Preserved structural-prefix test differs")
    tests = tests.replace("checker.DEFAULT_EXTENSIONS[9:]", "checker.DEFAULT_EXTENSIONS[9:11]", 1)
    require(tests.count('\nif __name__ == "__main__":') == 1, "Ambiguous focused-test insertion point")
    tests = tests.replace('\nif __name__ == "__main__":',
                          "\n" + CONFIG_TESTS + '\nif __name__ == "__main__":', 1)
    compile(tests, str(testfile), "exec")
    testfile.write_text(tests)
    regression = BASE / "7b16-regression.log"
    with regression.open("wb") as out:
        done = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover",
                               "-s", "tools", "-p", "test_check_composed_evidence.py"],
                              cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    expected_tests = 92
    require(done.returncode == 0 and ("Ran " + str(expected_tests) + " tests").encode() in regression.read_bytes()
            and re.search(rb"(?:^|\n)OK\s*$", regression.read_bytes()), "Focused 7b16 regression gate failed")
    summary_path = BASE / "7b16-composition.json"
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
    for result, execution in zip(summary["extensions"][-1:], executions):
        execution["composition_context"] = result

    history_path = "docs/audit/history/composed_active_8de09b7.tar.gz"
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
            "Existing 8de history has different original bytes")
    pending[history_path] = history_raw
    index = BASE / "proof-index-7b16"
    require(not index.exists(), "Unexpected proof-only temporary index")
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree", SEED["target"], env=env)
    oid = git("hash-object", "-w", periodic["path"]).decode().strip()
    require(oid == periodic["current_blob"], "Current corrected registry Git identity differs")
    git("update-index", "--cacheinfo", "100644," + oid + "," + periodic["path"], env=env)
    tree = git("write-tree", env=env).decode().strip()
    lean_tree = git("rev-parse", tree + ":lean").decode().strip()
    context_path = "docs/audit/registry_metadata_context_7b16b67.json"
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
    records_path = "docs/audit/history/retained_7b16_workflow_records.json"
    pending[records_path] = encode({
        "schema": 1, "executions": observations, "context": context,
        "no_new_lean_execution": True,
        "original_research_reports_preserved": SEED["historical_original_reports"],
    })
    summary_repo = "docs/audit/current_composition_validation.json"
    pending[summary_repo] = summary_raw
    tests_repo = "docs/audit/history/7b16_composition_regression.log"
    guards_repo = "docs/audit/history/7b16_installer_guard_tests.log"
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
        "scopes. The accepted 8de union is preserved and the original changed-8de NativeCNF two-module scope is appended. "
        "This retained-evidence validation performed no Lean build or kernel replay.")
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
    receipt["history"]["previous_8de_composition"] = {
        "path": history_path, "sha256": sha256(history_raw), "members": sorted(old_raw),
        "counts": old_receipt["counts"], "receipt_sha256": sha256(old_raw["lean_ci_verification.json"]),
        "manifest_sha256": sha256(old_raw["lean_input_manifest.json"]),
        "source_commit": SEED["previous"], "original_member_bytes_exact": True,
    }
    receipt["coverage_consolidation"]["additional_later_scopes"] = [
        {"source_commit": report["source_commit"], "base": report["base"]} for report in reports]
    receipt["retained_7b16_workflow_records"] = {
        "path": records_path, "sha256": sha256(pending[records_path])}
    receipt["limits"] = summary["limits"] + [
        "Current 6862-module coverage is the union of a 6578-module full baseline and twelve original changed-mode scopes; no single full 6862-module execution is asserted.",
        "The newest original NativeCNFClauseCompleteness gate selected two modules with two fresh kernel replays, zero cached acceptances and 26 endpoint audits against exact 8de.",
        "The newest reports already contain corrected ScalarPairing prose. Their only approved old/current metadata difference is the exact PeriodicCapGluing scope string; raw reports and both input fingerprints remain separately bound.",
        "All preceding accepted receipts and original successful, failed, source-reconstruction and publication attempts remain preserved; metadata validation does not rerun those proofs.",
        "Upstream current and historical source-manifest schema adapters remain exact and intact.",
        "Final organization audit and main publication remain separate gates; neither is claimed by this proof-evidence receipt.",
    ]
    intake_path = "docs/audit/7b16_proof_intake.json"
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
    print("CURRENT_7B16_EVIDENCE_READY " + json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
