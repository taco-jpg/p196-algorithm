#!/usr/bin/env python3
"""Test finite8 admission, credit, retained controls and complete source graphs.

The graph cases use explicit synthetic text-only fixtures. They are not original
proof objects or acceptance records. No test acquires an archive or invokes Lean.
"""
import contextlib, copy, hashlib, importlib.util, json, os, re, sys
import tempfile, types, unittest
from pathlib import Path
from unittest import mock
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
RETAINED_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
WORKFLOW = ".github/workflows/research-direct196-finite8-native.yml"
OLD_FIXTURES = json.loads(r'''[{"path":"calculation/direct196_odd_overflow_5c8c/isolated/nine_runs/test_inputs.py","sha256":"0ffddcb37f42d63669278fbd2932dd91013e2d53bab3ddd4d3b7185e1ee283a0","test_count":144},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post17/test_inputs.py","sha256":"17fc1f3a965570c1d0da06bc2fcab3e3972b0b0ff6b13e0192d510f7354e9c5d","test_count":125},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post17/test_resume_thirty_three.py","sha256":"08950b6655e6c44d5ed450f6191c9f0c8c59e44cb3eef5e8ae648edd15fde31d","test_count":280},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_inputs.py","sha256":"df44ccc77d78df5695c91a22232932d289bea962a85ebe7f1f313888f51275e6","test_count":149},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_full_high_original.py","sha256":"060601b0fdbcb8ce36c57ee00e3c40d766df07abdb98294f1734034ed4910d34","test_count":18},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_four.py","sha256":"effa48c78a48064702cc91db8f64d43d039eb5fbdee90265227ae52061c1cfd7","test_count":161},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nine_run_partial.py","sha256":"bdb4bff75bde0808d916911565f5288af1c24cfd4b2f6a468c1d7f84bb2cd942","test_count":130},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_five.py","sha256":"7c298213a4ab6d7f0f7d8fcd8a53d4d5239caf64e2d6d633de386f2cdf2745ef","test_count":112},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_six.py","sha256":"5f5b9842b888413425b6080f0a82d7abdd385ffc1471eb2b389befaa3a8e566a","test_count":159},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_seven.py","sha256":"c9c57065cf56a49f4c51a03d74e8f2e9e651ad1c69ff1e2889c040f10bde2756","test_count":166},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eight.py","sha256":"a49b56e51c1aa95e552fd1848915992e2774aa5bffc8e3593f756e6faa684c5f","test_count":173},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nine.py","sha256":"c0de6f5a542cd217d57f2cc78ece91608061eef2ccae3df1995e824dd47eb8f9","test_count":180},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eleven.py","sha256":"1835bd4223081e22f4df0094af6de5f1d8919d1e812f7283c513c833d6005670","test_count":276},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twelve.py","sha256":"da642f10f6aefb67d49435abe9030d7068fecae1d95c1d572a91e1f1cdd4dafc","test_count":201},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_thirteen.py","sha256":"db00f37fb8915e5b05d6e4bc6cce65ccc5d4b1818ced1af2de5fdf53aca5c889","test_count":208},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_fifteen.py","sha256":"833a240775fc76ac5297b79d8f3c90de0dbc19c749f2fca035d49784d2f3a759","test_count":302},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_sixteen.py","sha256":"8ae6fc6c4324d42203394d0b8c6a8e38e5abe2f72a4c98b2c00b3e4ef763eaf6","test_count":222},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_seventeen.py","sha256":"4d4eabec9c7199bfcb8b10b19b461728d49f9a408b9b44c5d93efb41addeb700","test_count":228},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eighteen.py","sha256":"07e3d092357e60b1db9e1d419bc98d1687e31b31839daf738c44af2186e0f93c","test_count":236},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nineteen.py","sha256":"5894c74f3249083cc967ee07d4cf997d3855845846234e2d7abb0333ccb575ff","test_count":242},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twenty_one.py","sha256":"26c8a22c10b2172064698ac97dc0027a245cae630ae554f16b4388feeb98ae54","test_count":335},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twenty_two.py","sha256":"b52eaa8f3016ad4569b5cfa9c647e275a4ae9b5efe4057659d1b23b18b2ab734","test_count":260},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_temporary_ci.py","sha256":"13ac173a6b4f42410462af361fc10f9d5ec8468ab57496e4fc0eef7065875dfa","test_count":25}]''')
MUTATIONS = json.loads(r'''[{"label":"target_order_swap","path":["target_order"],"value":["P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"]},{"label":"mathematical_count","path":["scope","new_mathematical_modules"],"value":8},{"label":"theorem_count","path":["scope","new_mathematical_endpoints"],"value":21},{"label":"definition_count","path":["scope","definition_api_checks"],"value":0},{"label":"definition_boolean_count","path":["scope","new_definition_support_modules"],"value":true},{"label":"target_count","path":["scope","target_modules"],"value":9},{"label":"accepted_count","path":["scope","accepted_inputs"],"value":324},{"label":"graph_count","path":["scope","closure_modules"],"value":339},{"label":"thread_count","path":["limits","threads"],"value":2},{"label":"boolean_thread_count","path":["limits","threads"],"value":true},{"label":"memory_limit","path":["limits","address_space_bytes"],"value":8589934593},{"label":"wall_limit","path":["limits","proof_action_wall_seconds"],"value":1201},{"label":"cpu_limit","path":["limits","proof_action_cpu_seconds"],"value":1201},{"label":"workflow_limit","path":["limits","workflow_timeout_minutes"],"value":41},{"label":"definitions_as_math","path":["new_mathematical_modules"],"value":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"]},{"label":"definition_module_removed","path":["new_definition_support_modules"],"value":[]},{"label":"context_revalidation","path":["context_revalidation_modules"],"value":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment"]},{"label":"cumulative_successor","path":["cumulative_successor_modules"],"value":["P196.Direct196Overflow.AZeroMinimalWidthExperiment"]},{"label":"source_hash","path":["targets","P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","source_sha256"],"value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"audit_hash","path":["targets","P196.Direct196Overflow.AZeroMinimalWidthExperiment","audit_sha256"],"value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"source_path","path":["targets","P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","source_file"],"value":"lean/P196/Direct196Overflow/AZeroFoldedPredecessorExperiment.lean"},{"label":"definition_math_credit","path":["targets","P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","new_endpoints"],"value":["Direct196Overflow.AZeroFoldedPredecessorExperiment.predecessorWords","Direct196Overflow.AZeroFoldedPredecessorExperiment.pCandidates"]},{"label":"definition_role","path":["targets","P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","verification_role"],"value":"new_mathematical_target"},{"label":"retained_endpoint_credit","path":["targets","P196.Direct196Overflow.AZeroMinimalWidthExperiment","retained_endpoints"],"value":["Direct196Overflow.AZeroMinimalWidthExperiment.six_m4_templates_pass_lower_check"]},{"label":"future_import","path":["targets","P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","imports"],"value":["P196.Direct196Overflow.AZeroOlderSPrefixStates"]},{"label":"theorem_endpoint_missing","path":["targets","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","endpoints"],"value":["Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_word_and_lower_checks","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_original_prefix_gates_through_P","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_first_P_has_empty_R_search"]},{"label":"stage1_promoted_complete","path":["retained_stage1","native_status"],"value":"ISOLATED_ACCEPTANCE"},{"label":"stage1_objects_promoted","path":["retained_stage1","objects_restored_for_finite_gate"],"value":23},{"label":"stage1_original_action_repeated","path":["retained_stage1","original_actions_repeated"],"value":1}]''')
ADMISSION_CASES = json.loads(r'''[{"label":"retired_branch","env":{"GITHUB_REF_NAME":"research/direct196-a-suffix-outputs5-5c8c105226cc"}},{"label":"unrelated_branch","env":{"GITHUB_REF_NAME":"ci/unrelated"}},{"label":"second_attempt","env":{"GITHUB_RUN_ATTEMPT":"2"}},{"label":"wrong_repository","env":{"GITHUB_REPOSITORY":"other/repository"}},{"label":"wrong_policy","env":{"PINS_SHA256":"0000000000000000000000000000000000000000000000000000000000000000"}},{"label":"wrong_checkout","env":{"GITHUB_SHA":"0000000000000000000000000000000000000000"}}]''')
ENTRY_CASES = json.loads(r'''[{"label":"retired_branch","env":{"GITHUB_REF_NAME":"research/direct196-a-suffix-outputs5-5c8c105226cc"}},{"label":"second_attempt","env":{"GITHUB_RUN_ATTEMPT":"2"}},{"label":"wrong_policy","env":{"CURRENT_PINS_SHA256":"0000000000000000000000000000000000000000000000000000000000000000"}},{"label":"wrong_checkout","env":{"GITHUB_SHA":"0000000000000000000000000000000000000000"}}]''')

class IntakeBoundaryReached(Exception):
    pass

class FiniteEightControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path.cwd().resolve()
        cls.policy_path = cls.root / CONTROL / "policy.json"
        cls.raw = cls.policy_path.read_bytes()
        cls.policy_sha = hashlib.sha256(cls.raw).hexdigest()
        if cls.policy_sha != os.environ["PINS_SHA256"]:
            raise AssertionError("actual finite policy hash")
        cls.policy = json.loads(cls.raw)
        def load(path,label):
            if hashlib.sha256((cls.root/path).read_bytes()).hexdigest() != cls.policy["program_sha256"][path]:
                raise AssertionError("pinned test import: "+path)
            spec = importlib.util.spec_from_file_location(label,cls.root/path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        cls.common = load(CONTROL+"/common.py","finite8_common_test")
        cls.prepare = load(CONTROL+"/prepare.py","finite8_prepare_test")
        cls.entry = load(CONTROL+"/prepare_original314.py","finite8_original_entry_test")
        cls.utility = load(cls.policy["utility_path"],"finite8_unchanged_action_utility")
        cls.original_policy = cls.common.old_policy(cls.root)
        cls.original_raw = (cls.root/cls.common.OLD_POLICY).read_bytes()

    def verified(self,policy=None,env=None):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.dict(os.environ,env or {},clear=False):
                return self.common.verify(self.root,Path(directory),self.policy_path,
                                          self.policy if policy is None else policy)

    def original_entry_boundary(self,env=None,accepted=True):
        values={"PINS_SHA256":self.common.OLD_POLICY_SHA,
                "CURRENT_PINS_SHA256":self.policy_sha}
        values.update(env or {})
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.dict(os.environ,values,clear=False):
                with mock.patch.object(self.entry,"inspect_inputs",
                                       side_effect=IntakeBoundaryReached) as boundary:
                    expected = IntakeBoundaryReached if accepted else ValueError
                    with self.assertRaises(expected):
                        self.entry.prepare(self.root,Path(directory),
                                           self.original_policy,self.original_raw)
                    self.assertEqual(boundary.call_count,1 if accepted else 0)

    @contextlib.contextmanager
    def graph_fixture(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            root=Path(directory)
            out=root/"isolated"
            (out/"payload/sources").mkdir(parents=True)
            policy=copy.deepcopy(self.policy)
            imported=json.loads((self.root/policy["imports_file"]).read_bytes())
            names=[n for group in policy["input_modules"].values() for n in group]
            bindings={n:{"source":"sources/"+n.replace(".","/")+".lean",
                         "imports":list(imported[n])} for n in names}
            expected=copy.deepcopy(imported)
            policy["imports_file"]="fixture-imports.json"
            def write_source(name,deps):
                binding=policy["targets"].get(name,bindings.get(name))
                binding["imports"]=list(deps)
                raw=("-- Explicit synthetic graph fixture; no Lean execution.\n"+
                     "".join("import "+d+"\n" for d in deps)).encode()
                path=out/"payload"/binding["source"]
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_bytes(raw)
                binding["source_sha256"]=hashlib.sha256(raw).hexdigest()
                expected[name]=list(deps)
            def write_expected():
                raw=(json.dumps(expected,sort_keys=True)+"\n").encode()
                (root/policy["imports_file"]).write_bytes(raw)
                policy["imports_sha256"]=hashlib.sha256(raw).hexdigest()
            for name in list(bindings)+policy["target_order"]:
                write_source(name,imported[name])
            write_expected()
            def real_parser(ignored,path,wanted,label):
                self.assertEqual(path,"tools/lean_source.py")
                return self.common.load(self.root,path,wanted,label)
            common=types.SimpleNamespace(load=real_parser,jread=self.common.jread,
                                         pinned=self.common.pinned)
            yield types.SimpleNamespace(root=root,out=out,policy=policy,bindings=bindings,
                expected=expected,write_source=write_source,write_expected=write_expected,
                common=common)

    def graph(self,g):
        return self.prepare.parse_closure(g.root,g.out,g.policy,g.bindings,g.common)

    def test_real_checkout_and_reserved_admission(self):
        self.assertEqual(self.verified(),self.original_policy)

    def test_original314_actual_admission_stops_at_mocked_intake(self):
        self.original_entry_boundary()

    def test_retained_program_pin_cannot_change(self):
        p=copy.deepcopy(self.policy)
        name=RETAINED_CONTROL+"/prepare_original314_resume22.py"
        self.assertIn(name,p["program_sha256"])
        p["program_sha256"][name]="0"*64
        with self.assertRaises(ValueError):
            self.common.retained_controls(self.root,p)

    def test_retained_source_pin_map_cannot_change(self):
        p=copy.deepcopy(self.policy)
        name=self.common.RETAINED_STAGE1["policy_file"]
        self.assertIn(name,p["preserved_file_sha256"])
        p["preserved_file_sha256"][name]="0"*64
        with self.assertRaises(ValueError):
            self.common.retained_controls(self.root,p)

    def test_accepted_selection_order_cannot_change(self):
        p=copy.deepcopy(self.policy)
        group=p["input_modules"]["original314"]
        group[0],group[1]=group[1],group[0]
        self.common.scope(p)
        with self.assertRaises(ValueError):
            self.common.retained_controls(self.root,p)

    def test_all_retained_fixture_pins_and_counts(self):
        self.assertEqual(len(OLD_FIXTURES),23)
        self.assertEqual(sum(x["test_count"] for x in OLD_FIXTURES),4332)
        for item in OLD_FIXTURES:
            self.assertEqual(self.policy["program_sha256"][item["path"]],item["sha256"])
            self.assertEqual(self.common.digest(self.root/item["path"]),item["sha256"])

    def test_retained_workflows_are_genuine_fixture_context(self):
        r=self.common.RETAINED_STAGE1
        text=(self.root/r["native_workflow_file"]).read_text()
        self.assertEqual(self.common.digest(self.root/r["native_workflow_file"]),r["native_workflow_sha256"])
        for token in ("CURRENT_PINS_SHA256","prepare_original314_resume22.py",
                      "prepare_resume22.py","resume_twenty_two.py","test_temporary_ci.py"):
            self.assertIn(token,text)
        self.assertIn("branches: [ci/direct196-resume22-3f9d98b3-5c8c105226cc]",text)
        self.assertNotIn(self.policy["branch"],text)
        output=(self.root/r["output_workflow_file"]).read_text()
        self.assertEqual(self.common.digest(self.root/r["output_workflow_file"]),r["output_workflow_sha256"])
        self.assertIn("workflow_dispatch",output)
        self.assertNotIn("  push:",output)

    def test_finite_workflow_runs_all_real_retained_commands(self):
        text=(self.root/WORKFLOW).read_text()
        pattern=r"^\s+PINS_SHA256=([0-9a-f]{64}) CONTROL=(\S+) python3 -B (\S+)$"
        found=re.findall(pattern,text,re.M)
        self.assertEqual([x[2] for x in found],[x["path"] for x in OLD_FIXTURES])
        self.assertTrue(all(x[0]==self.common.RETAINED_STAGE1["policy_sha256"] and
                            x[1]==RETAINED_CONTROL for x in found))
        self.assertEqual(text.count('python3 -B "$CONTROL/test_finite8.py"'),1)
        self.assertIn("branches: ["+self.policy["branch"]+"]",text)
        self.assertEqual(re.findall(r"^\s+group:\s*(.+)$",text,re.M),
                         ["direct196-a-post17-isolated1-5c8c105226cc"])
        self.assertIn("  cancel-in-progress: false",text)

    def test_definition_provider_has_two_complete_signature_checks(self):
        name=self.policy["target_order"][0]
        b=self.policy["targets"][name]
        self.assertEqual(b["new_endpoints"],[])
        self.assertEqual(len(b["definition_endpoints"]),2)
        audit=(self.root/b["audit_file"]).read_text()
        self.assertIn("#check (predecessorWords : List Nat → Nat → List (List Nat))",audit)
        self.assertIn("#check (pCandidates : Nat → List (List Nat))",audit)
        self.assertNotIn(name,self.policy["new_mathematical_modules"])

    def test_unchanged_axiom_auditor_accepts_real_definition_names(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        text="\n".join("'"+e+"' does not depend on any axioms" for e in endpoints)
        self.assertEqual(self.utility.audit_axioms(text,endpoints),{e:[] for e in endpoints})

    def test_definition_audit_missing_name_rejected(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        with self.assertRaises(AssertionError):
            self.utility.audit_axioms("'"+endpoints[0]+"' does not depend on any axioms",endpoints)

    def test_definition_custom_axiom_rejected(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        text="\n".join("'"+e+"' depends on axioms: [unapproved]" for e in endpoints)
        with self.assertRaises(AssertionError):
            self.utility.audit_axioms(text,endpoints)

    def test_complete331_graph_including_unused_original_context(self):
        with self.graph_fixture() as g:
            parsed=self.graph(g)
            self.assertEqual(parsed,g.expected)
            self.assertEqual(len(parsed),331)
            self.assertEqual(len(g.bindings),323)

    def test_original_context_cannot_depend_on_new_target(self):
        with self.graph_fixture() as g:
            name=next(iter(g.bindings))
            g.write_source(name,[g.policy["target_order"][0]])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"original323 context is import-closed"):
                self.graph(g)

    def test_source_graph_cycle_rejected(self):
        with self.graph_fixture() as g:
            name=next(iter(g.bindings))
            g.write_source(name,[name])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"acyclic"):
                self.graph(g)

    def test_forward_new_dependency_rejected(self):
        with self.graph_fixture() as g:
            order=g.policy["target_order"]
            g.write_source(order[5],g.policy["targets"][order[5]]["imports"]+[order[6]])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"strict dependency order"):
                self.graph(g)

    def test_source_graph_hash_mismatch_rejected(self):
        with self.graph_fixture() as g:
            b=g.policy["targets"][g.policy["target_order"][0]]
            b["source_sha256"]="0"*64
            with self.assertRaisesRegex(ValueError,"source-matched"):
                self.graph(g)

    def test_source_import_record_mismatch_rejected(self):
        with self.graph_fixture() as g:
            b=g.policy["targets"][g.policy["target_order"][-1]]
            b["imports"]=[]
            with self.assertRaisesRegex(ValueError,"exact declared direct imports"):
                self.graph(g)

    def test_preserved_import_map_mismatch_rejected(self):
        with self.graph_fixture() as g:
            g.expected[g.policy["target_order"][-1]]=[]
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"complete import map"):
                self.graph(g)

    def test_graph_cardinality_rejects_extra_context(self):
        with self.graph_fixture() as g:
            name="P196.SyntheticExtraContext"
            g.bindings[name]={"source":"sources/P196/SyntheticExtraContext.lean","imports":[]}
            g.write_source(name,[])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"complete323"):
                self.graph(g)

def install_mutation(case):
    def test(self):
        p=copy.deepcopy(self.policy)
        target=p
        for key in case["path"][:-1]:
            self.assertIn(key,target)
            target=target[key]
        leaf=case["path"][-1]
        self.assertIn(leaf,target)
        self.assertNotEqual(json.dumps(target[leaf],sort_keys=True),
                            json.dumps(case["value"],sort_keys=True))
        target[leaf]=copy.deepcopy(case["value"])
        with self.assertRaises(ValueError):
            self.common.scope(p)
    return test

def install_admission(case):
    def test(self):
        with self.assertRaises(ValueError):
            self.verified(env=case["env"])
    return test

def install_entry(case):
    def test(self):
        self.original_entry_boundary(case["env"],False)
    return test

for case in MUTATIONS:
    setattr(FiniteEightControls,"test_scope_rejects_"+case["label"],install_mutation(case))
for case in ADMISSION_CASES:
    setattr(FiniteEightControls,"test_admission_rejects_"+case["label"],install_admission(case))
for case in ENTRY_CASES:
    setattr(FiniteEightControls,"test_original_entry_rejects_"+case["label"],install_entry(case))

if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(FiniteEightControls)
    if suite.countTestCases() != 59:
        raise AssertionError("complete finite8 prerequisite declaration count")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
