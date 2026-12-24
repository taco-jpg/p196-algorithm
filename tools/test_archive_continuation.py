"""Selection and profile safety regressions; never invokes Lean."""
import contextlib, copy, io, json, os, subprocess, tempfile, unittest
from pathlib import Path
from unittest import mock
import archive_continuation as continuation
import archive_k7c003_diagnostic as diagnostic

class SelectionTests(unittest.TestCase):
    def setUp(self):
        self.known={"K7C000","K7C003","K7C006","K8C001","K8C010"}
        self.accepted={"K7C000","K7C003"}
        self.run={"id":51531667591,"head_sha":"a"*40,"status":"in_progress"}
    def job(self,package,status="completed",conclusion="failure"):
        return {"id":len(package),"run_id":self.run["id"],"head_sha":self.run["head_sha"],
                "name":"Verify "+package,"status":status,"conclusion":conclusion}
    def test_accepted_and_live_work_never_reselected(self):
        rows=[self.job("K7C000",conclusion="success"),self.job("K7C006"),
              self.job("K8C001","in_progress",None),self.job("K8C010","queued",None)]
        selected,busy,awaiting=continuation.selected_packages(self.known,self.accepted,[(self.run,rows)],0)
        self.assertEqual(selected,["K7C006"]); self.assertEqual(busy,["K8C001","K8C010"]); self.assertEqual(awaiting,[])
    def test_job_success_without_receipt_is_deferred(self):
        rows=[self.job("K8C001",conclusion="success"),self.job("K7C006")]
        selected,_,awaiting=continuation.selected_packages(self.known,self.accepted,[(self.run,rows)],0)
        self.assertNotIn("K8C001",selected); self.assertEqual(awaiting,["K8C001"]); self.assertNotIn("K8C001",self.accepted)
    def test_unmaterialized_other_plan_blocks_duplicate_launch(self):
        selected,busy,_=continuation.selected_packages(self.known,self.accepted,[(self.run,[])],0)
        self.assertEqual(selected,[]); self.assertEqual(set(busy),self.known-self.accepted)
    def test_current_plan_does_not_block_itself(self):
        selected,_,_=continuation.selected_packages(self.known,self.accepted,[(self.run,[])],self.run["id"])
        self.assertEqual(set(selected),self.known-self.accepted)
    def test_mismatched_head_refuses_selection(self):
        row=dict(self.job("K7C006"),head_sha="b"*40)
        with self.assertRaises(ValueError):
            continuation.selected_packages(self.known,self.accepted,[(self.run,[row])],0)
    def test_unknown_package_refuses_selection(self):
        with self.assertRaises(ValueError):
            continuation.selected_packages(self.known,self.accepted,[(self.run,[self.job("K7C999")])],0)
    def test_prior_attempt_artifact_keeps_its_producing_attempt(self):
        run={"id":1234,"run_attempt":2}
        self.assertEqual(continuation.artifact_attempt(run,"archive-package-K7C006-continuation-1234-1"),1)
        self.assertEqual(continuation.artifact_attempt(run,"archive-package-K7C006-continuation-1234-2"),2)
        with self.assertRaises(ValueError): continuation.artifact_attempt(run,"archive-package-K7C006-continuation-1234-3")
        with self.assertRaises(ValueError): continuation.artifact_attempt(run,"archive-package-K7C006-continuation-9999-1")
    def test_original_unsuffixed_artifact_is_first_attempt_only(self):
        run={"id":51531667591,"run_attempt":2}
        self.assertEqual(continuation.artifact_attempt(run,"archive-package-K7C006"),1)
        with self.assertRaises(ValueError): continuation.artifact_attempt({"id":1234,"run_attempt":1},"archive-package-K7C006")

class ProfileTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix="archive-profile-tests-"); self.root=Path(self.temp.name)
        self.profile=diagnostic.default_profile()
        self.profile.update(package="K8C010",input_fingerprint="9"*64,
            counts={"archive_lean_members":2589,"active_dependency_modules":16,"archive_final_theorems":2},
            original_attempt={"run_id":51513534539,"job_id":159200712525,"artifact_id":17748469887},
            original_cache_key="archive-v1-K8C010-"+"9"*64+"-51513534539-1",
            selected_cache_key="archive-v1-K8C010-"+"9"*64+"-51513534539-1")
        self.profile["selected_cache_source"].update(input_fingerprint="9"*64,ref="refs/heads/main",
            run_id=51513534539,job_id=159200712525,artifact_id=17748469887)
    def tearDown(self): self.temp.cleanup()
    def save(self,value=None):
        path=self.root/"profile.json"; path.write_text(json.dumps(self.profile if value is None else value))
        return path,diagnostic.digest(path)
    def test_original_default_remains_compatible(self):
        self.assertEqual(diagnostic.load_profile(),diagnostic.default_profile())
        self.assertEqual(diagnostic.load_profile()["input_fingerprint"],diagnostic.FINGERPRINT)
    def test_default_branch_profile_with_exact_digest(self):
        path,digest=self.save(); self.assertEqual(diagnostic.load_profile(path,digest),self.profile)
    def test_tampered_profile_rejected(self):
        path,digest=self.save(); path.write_text(path.read_text()+" ")
        with self.assertRaises(ValueError): diagnostic.load_profile(path,digest)
    def test_other_input_cache_rejected(self):
        profile=copy.deepcopy(self.profile); profile["selected_cache_source"]["input_fingerprint"]="0"*64
        path,digest=self.save(profile)
        with self.assertRaises(ValueError): diagnostic.load_profile(path,digest)
    def test_invisible_sibling_cache_rejected(self):
        profile=copy.deepcopy(self.profile); profile["selected_cache_source"]["ref"]="refs/heads/unrelated"
        path,digest=self.save(profile)
        with self.assertRaises(ValueError): diagnostic.load_profile(path,digest)
    def test_preparation_counts_must_match(self):
        work=self.root/"work"; work.mkdir()
        manifest={"input_fingerprint":"9"*64,"archive_sha256":diagnostic.ARCHIVE_SHA256,
            "selected_packages":["K8C010"],**self.profile["counts"],
            "archive_runner_sha256":diagnostic.RUNNER_SHA256,"verification_tools_sha256":diagnostic.TOOL_SHA256,
            "toolchain":"leanprover/lean4:v4.19.0"}
        (work/"archive-preparation.json").write_text(json.dumps(manifest))
        self.assertEqual(diagnostic.validate_manifest(work,self.profile),manifest)
        manifest["archive_lean_members"]-=1; (work/"archive-preparation.json").write_text(json.dumps(manifest))
        with self.assertRaises(ValueError): diagnostic.validate_manifest(work,self.profile)
    def test_default_branch_cache_query_preserves_current_branch(self):
        env={"GITHUB_REPOSITORY":diagnostic.REPOSITORY,"GITHUB_REF":diagnostic.CACHE_REF,
             "GITHUB_RUN_ID":"123","GITHUB_RUN_ATTEMPT":"1","GH_TOKEN":"synthetic-token"}
        response=subprocess.CompletedProcess([],0,json.dumps([{"total_count":0,"actions_caches":[]}]),"")
        with mock.patch.dict(os.environ,env),mock.patch.object(diagnostic.subprocess,"run",return_value=response) as call:
            with contextlib.redirect_stdout(io.StringIO()): observed=diagnostic.observe_cache(self.root,self.profile)
            self.assertIn("ref=refs/heads/main",call.call_args.args[0])
            self.assertEqual(diagnostic.select_cache_mode(observed,"","",True,self.profile),"cold-after-confirmed-cache-absence")
            with self.assertRaises(ValueError): diagnostic.select_cache_mode(observed,"","",True)

if __name__=="__main__": unittest.main()
