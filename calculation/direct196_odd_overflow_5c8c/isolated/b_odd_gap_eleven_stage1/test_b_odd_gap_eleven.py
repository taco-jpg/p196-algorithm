#!/usr/bin/env python3
"""Test live J prefix3 continuation,31-source scope, ready338 boundary and366 graph.

Synthetic graph and API metadata cases exercise explicit rejection boundaries.
They are not original objects, acceptance evidence or native proof execution.
"""
import ast, contextlib, copy, hashlib, importlib.util, inspect, json, os, re, sys
import tempfile, types, unittest
from pathlib import Path
from unittest import mock
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"
RETAINED_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
WORKFLOW = ".github/workflows/research-direct196-b-odd-gap-eleven-native.yml"
OLD_FIXTURES = json.loads(r'''[{"path":"calculation/direct196_odd_overflow_5c8c/isolated/nine_runs/test_inputs.py","sha256":"0ffddcb37f42d63669278fbd2932dd91013e2d53bab3ddd4d3b7185e1ee283a0","test_count":144},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post17/test_inputs.py","sha256":"17fc1f3a965570c1d0da06bc2fcab3e3972b0b0ff6b13e0192d510f7354e9c5d","test_count":125},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post17/test_resume_thirty_three.py","sha256":"08950b6655e6c44d5ed450f6191c9f0c8c59e44cb3eef5e8ae648edd15fde31d","test_count":280},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_inputs.py","sha256":"df44ccc77d78df5695c91a22232932d289bea962a85ebe7f1f313888f51275e6","test_count":149},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_full_high_original.py","sha256":"060601b0fdbcb8ce36c57ee00e3c40d766df07abdb98294f1734034ed4910d34","test_count":18},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_four.py","sha256":"effa48c78a48064702cc91db8f64d43d039eb5fbdee90265227ae52061c1cfd7","test_count":161},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nine_run_partial.py","sha256":"bdb4bff75bde0808d916911565f5288af1c24cfd4b2f6a468c1d7f84bb2cd942","test_count":130},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_five.py","sha256":"7c298213a4ab6d7f0f7d8fcd8a53d4d5239caf64e2d6d633de386f2cdf2745ef","test_count":112},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_six.py","sha256":"5f5b9842b888413425b6080f0a82d7abdd385ffc1471eb2b389befaa3a8e566a","test_count":159},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_seven.py","sha256":"c9c57065cf56a49f4c51a03d74e8f2e9e651ad1c69ff1e2889c040f10bde2756","test_count":166},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eight.py","sha256":"a49b56e51c1aa95e552fd1848915992e2774aa5bffc8e3593f756e6faa684c5f","test_count":173},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nine.py","sha256":"c0de6f5a542cd217d57f2cc78ece91608061eef2ccae3df1995e824dd47eb8f9","test_count":180},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eleven.py","sha256":"1835bd4223081e22f4df0094af6de5f1d8919d1e812f7283c513c833d6005670","test_count":276},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twelve.py","sha256":"da642f10f6aefb67d49435abe9030d7068fecae1d95c1d572a91e1f1cdd4dafc","test_count":201},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_thirteen.py","sha256":"db00f37fb8915e5b05d6e4bc6cce65ccc5d4b1818ced1af2de5fdf53aca5c889","test_count":208},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_fifteen.py","sha256":"833a240775fc76ac5297b79d8f3c90de0dbc19c749f2fca035d49784d2f3a759","test_count":302},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_sixteen.py","sha256":"8ae6fc6c4324d42203394d0b8c6a8e38e5abe2f72a4c98b2c00b3e4ef763eaf6","test_count":222},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_seventeen.py","sha256":"4d4eabec9c7199bfcb8b10b19b461728d49f9a408b9b44c5d93efb41addeb700","test_count":228},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eighteen.py","sha256":"07e3d092357e60b1db9e1d419bc98d1687e31b31839daf738c44af2186e0f93c","test_count":236},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nineteen.py","sha256":"5894c74f3249083cc967ee07d4cf997d3855845846234e2d7abb0333ccb575ff","test_count":242},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twenty_one.py","sha256":"26c8a22c10b2172064698ac97dc0027a245cae630ae554f16b4388feeb98ae54","test_count":335},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twenty_two.py","sha256":"b52eaa8f3016ad4569b5cfa9c647e275a4ae9b5efe4057659d1b23b18b2ab734","test_count":260},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_temporary_ci.py","sha256":"13ac173a6b4f42410462af361fc10f9d5ec8468ab57496e4fc0eef7065875dfa","test_count":25}]''')

def load_control_cases():
    root=Path.cwd().resolve()
    raw=(root/CONTROL/"policy.json").read_bytes()
    if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual J policy for current control cases")
    policy=json.loads(raw)
    path=CONTROL+"/control_cases.json"
    data=(root/path).read_bytes()
    if hashlib.sha256(data).hexdigest()!=policy["program_sha256"][path]:
        raise AssertionError("exact current control cases")
    return json.loads(data)

CASES=load_control_cases()
MUTATIONS=CASES["mutations"]
ADMISSION_CASES=CASES["admission"]
ENTRY_CASES=CASES["entry"]
EXISTING_CASES=CASES["existing"]
API_CASES=CASES["api"]

SHORT_AUDIT_ROUTES = {
    "P196.Direct196Overflow.BNonfullMFourReturnUpperCut":
        "Direct196Overflow.BNonfullMFourReturnUpperCut",
    "P196.Direct196Overflow.BOddGapElevenInverseCompleteness":
        "Direct196Overflow.BOddGapElevenInverseCompleteness",
}

# This sole selected audit has four complete types with every variable explicitly
# bound. Its entire reviewed body fixes the exception; other audits keep both options.
EXPLICIT_INVERSE_COMPLETENESS_AUDIT = """import P196.Direct196Overflow.BOddGapElevenInverseCompleteness

open DecimalDigits FoldedDecimal
open Direct196Overflow.BOddGapElevenInverseEnumeration
open Direct196Overflow.BOddGapElevenInverseCompleteness

example (target : List Nat) (growth W : Nat)
    (q : Nat → Nat) (ha : Admissible W q) (hc : carry q W=growth)
    (hw : nextWidth q W=target.length)
    (hm : ∀ i, i<target.length → nextColumns q W i=target.getD i 0) :
    (List.range W).map q∈inverseWords target growth := by
  exact admissible_inverseWords_member target growth W q ha hc hw hm

example
    (target : List Nat) (growth W : Nat) (q : Nat → Nat)
    (ha : Admissible W q) (hc : carry q W=growth)
    (hw : nextWidth q W=target.length)
    (hm : ∀ i, i<target.length → nextColumns q W i=target.getD i 0)
    (hempty : inverseWords target growth=[]) : False := by
  exact no_admissible_preimage_of_inverse_empty target growth W q ha hc hw hm hempty

example (target growths : List Nat)
    (W : Nat → Nat) (q : Nat → Nat → Nat)
    (hstart : (List.range (W 0)).map (q 0)=target)
    (ha : ∀ j, j<growths.length → Admissible (W (j+1)) (q (j+1)))
    (hc : ∀ j, j<growths.length → carry (q (j+1)) (W (j+1))=growths.getD j 0)
    (hw : ∀ j, j<growths.length → nextWidth (q (j+1)) (W (j+1))=W j)
    (hm : ∀ j, j<growths.length → ∀ i, i<W j →
      nextColumns (q (j+1)) (W (j+1)) i=q j i) :
    (List.range (W growths.length)).map (q growths.length)∈backwards target growths := by
  exact admissible_history_member target growths W q hstart ha hc hw hm

example (target growths : List Nat)
    (W : Nat → Nat) (q : Nat → Nat → Nat)
    (hstart : (List.range (W 0)).map (q 0)=target)
    (ha : ∀ j, j<growths.length → Admissible (W (j+1)) (q (j+1)))
    (hc : ∀ j, j<growths.length → carry (q (j+1)) (W (j+1))=growths.getD j 0)
    (hw : ∀ j, j<growths.length → nextWidth (q (j+1)) (W (j+1))=W j)
    (hm : ∀ j, j<growths.length → ∀ i, i<W j →
      nextColumns (q (j+1)) (W (j+1)) i=q j i)
    (hempty : backwards target growths=[]) : False := by
  exact no_admissible_history_of_backwards_empty target growths W q hstart ha hc hw hm hempty

#print axioms admissible_inverseWords_member
#print axioms no_admissible_preimage_of_inverse_empty
#print axioms admissible_history_member
#print axioms no_admissible_history_of_backwards_empty
"""

def audited_endpoint_names(module,text):
    owner=module.removeprefix("P196.")
    tokens=re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)\s*$",text,re.M)
    names=[]
    for token in tokens:
        if "." not in token:
            if SHORT_AUDIT_ROUTES.get(module)!=owner or len(re.findall(
                    r"^open "+re.escape(owner)+r"\s*$",text,re.M))!=1:
                raise ValueError("short audit token has its exact selected owner opening")
            token=owner+"."+token
        if not token.startswith(owner+"."):
            raise ValueError("fully qualified audit token belongs to the selected owner")
        names.append(token)
    return names

class IntakeBoundaryReached(Exception):
    pass

class OddGapElevenControls(unittest.TestCase):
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
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            cls.common.verify(cls.root,Path(directory),cls.policy_path,cls.policy)
        cls.historical_j_common,cls.historical_j_policy = cls.common.historical_j_context(
            cls.root,cls.policy)
        cls.restorer = load(CONTROL+"/restore_i.py","b_odd_gap_eleven_original_i_test")
        cls.descriptor = cls.restorer.load_descriptor(
            cls.root,cls.historical_j_common,cls.historical_j_policy)
        cls.resumer = load(CONTROL+"/restore_j_three.py","b_odd_gap_eleven_original_j_three_test")
        cls.resume_descriptor = cls.resumer.load_descriptor(cls.root,cls.common,cls.policy)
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
        self.assertEqual(text.count('python3 -B "$CONTROL/test_b_odd_gap_eleven.py"'),1)
        self.assertIn("branches: ["+self.policy["branch"]+"]",text)
        self.assertEqual(re.findall(r"^\s+group:\s*(.+)$",text,re.M),
                         ["direct196-a-post17-isolated1-5c8c105226cc"])
        self.assertIn("  cancel-in-progress: false",text)

    def test_all_selected_sources_and_complete_audits_are_exact(self):
        pin=self.policy["source_inventory"]
        inventory=json.loads(self.common.pinned(self.root,pin["path"],pin["sha256"]).read_bytes())
        selected={x["module"]:x for x in inventory["selected"]}
        mathematical=definitions=0
        for name in self.policy["target_order"]:
            binding=self.policy["targets"][name]
            source=(self.root/binding["source_file"]).read_bytes()
            audit=(self.root/binding["audit_file"]).read_bytes()
            self.assertEqual(hashlib.sha256(source).hexdigest(),binding["source_sha256"])
            self.assertEqual(hashlib.sha256(audit).hexdigest(),binding["audit_sha256"])
            text=audit.decode()
            endpoints=audited_endpoint_names(name,text)
            self.assertEqual(endpoints,binding["endpoints"])
            self.assertEqual(binding["new_endpoints"],endpoints)
            self.assertEqual(binding["retained_endpoints"],[])
            self.assertEqual(re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",text,re.M),[name])
            typed=re.findall(r"^#check\s+\(([A-Za-z0-9_.]+)\s*:",text,re.M)
            examples=re.findall(r"^example\b",text,re.M)
            self.assertEqual(re.findall(r"^set_option .*",source.decode(),re.M),
                             selected[name]["selected_source_options"])
            self.assertEqual(re.findall(r"^set_option .*",text,re.M),
                             selected[name]["selected_audit_options"])
            self.assertIn("set_option autoImplicit false",source.decode())
            self.assertIn("set_option Elab.async false",source.decode())
            if name=="P196.Direct196Overflow.BOddGapElevenInverseCompleteness":
                self.assertEqual(binding["audit_sha256"],
                    "c8bef3cb86f690276c94d326c095f988ab1552f85e0b3a0d7c98a2b6bfb93aea")
                self.assertEqual(text,EXPLICIT_INVERSE_COMPLETENESS_AUDIT)
                self.assertEqual(selected[name]["selected_audit_options"],[])
                self.assertEqual(typed,[])
                self.assertEqual(len(examples),4)
            else:
                self.assertIn("set_option autoImplicit false",text)
                self.assertIn("set_option Elab.async false",text)
            self.assertNotRegex(source.decode(),r"\b(?:sorry|admit|native_decide)\b")
            if binding["verification_role"]=="definition_support_only":
                self.assertEqual(endpoints,[])
                self.assertEqual(typed,binding["definition_endpoints"])
                self.assertEqual(len(typed),3)
                self.assertEqual(examples,[])
                definitions+=len(typed)
            else:
                self.assertEqual(binding["definition_endpoints"],[])
                self.assertEqual(len(typed)+len(examples),len(endpoints))
                mathematical+=len(endpoints)
        self.assertEqual((mathematical,definitions),(98,3))

    def test_unchanged_axiom_auditor_accepts_exact_selected_endpoint_names(self):
        endpoints=[e for n in self.policy["target_order"] for e in self.policy["targets"][n]["endpoints"]]
        text="\n".join("'"+e+"' does not depend on any axioms" for e in endpoints)
        self.assertEqual(self.utility.audit_axioms(text,endpoints),{e:[] for e in endpoints})

    def test_missing_expected_audit_name_rejected(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        text="\n".join("'"+e+"' does not depend on any axioms" for e in endpoints[:-1])
        with self.assertRaises(AssertionError):
            self.utility.audit_axioms(text,endpoints)

    def test_custom_audit_axiom_rejected(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        text="\n".join("'"+e+"' depends on axioms: [unapproved]" for e in endpoints)
        with self.assertRaises(AssertionError):
            self.utility.audit_axioms(text,endpoints)

    def test_prior_finite8_F_G_and_I_contexts_remain_historical(self):
        current=(self.root/WORKFLOW).read_text()
        for finite in (self.common.RETAINED_FINITE8,self.common.RETAINED_B_FINITE3,
                       self.common.RETAINED_B_FINITE6,self.common.RETAINED_I):
            self.assertEqual(self.common.digest(self.root/finite["policy_file"]),finite["policy_sha256"])
            self.assertEqual(self.common.digest(self.root/finite["native_workflow_file"]),
                             finite["native_workflow_sha256"])
            prior=(self.root/finite["native_workflow_file"]).read_text()
            self.assertIn("workflow_dispatch",prior)
            self.assertNotIn("  push:",prior)
            self.assertEqual(finite["original_actions_repeated"],0)
        self.assertEqual(self.common.RETAINED_FINITE8["historical_prerequisite_tests"],4716)
        self.assertIs(self.common.RETAINED_FINITE8["historical_prerequisites_repeated"],False)
        self.assertEqual(self.common.RETAINED_B_FINITE3["historical_prerequisite_tests"],5828)
        self.assertIs(self.common.RETAINED_B_FINITE3["historical_admission_tests_repeated"],False)
        self.assertEqual(self.common.RETAINED_B_FINITE6["historical_prerequisite_tests"],6891)
        self.assertIs(self.common.RETAINED_B_FINITE6["historical_admission_tests_repeated"],False)
        self.assertEqual(self.common.RETAINED_B_FINITE6["objects_selected_for_H"],0)
        self.assertEqual(self.common.RETAINED_I["historical_prerequisite_tests"],6194)
        self.assertIs(self.common.RETAINED_I["historical_admission_tests_repeated"],False)
        for old in ("test_finite8.py","test_resume_four.py","test_b_finite3.py",
                    "test_original_eight.py","test_resume_one.py","test_resume_two.py",
                    "test_b_finite6.py","test_original_four.py","test_b_five_m4_upper_cut.py"):
            self.assertNotIn('python3 -B "$CONTROL/'+old+'"',current)
        self.assertEqual(current.count('python3 -B "$CONTROL/test_historical_contracts.py"'),1)

    def test_complete366_graph_including_all_original_context(self):
        with self.graph_fixture() as g:
            parsed=self.graph(g)
            self.assertEqual(parsed,g.expected)
            self.assertEqual(len(parsed),366)
            self.assertEqual(len(g.bindings),335)

    def test_original_context_cannot_depend_on_new_target(self):
        with self.graph_fixture() as g:
            name=next(iter(g.bindings))
            g.write_source(name,[g.policy["target_order"][0]])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"original335 context is import-closed"):
                self.graph(g)

    def test_source_graph_cycle_rejected(self):
        with self.graph_fixture() as g:
            name=next(iter(g.bindings))
            g.write_source(name,[name])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"acyclic"):
                self.graph(g)

    def test_self_unknown_and_forward_target_dependencies_rejected(self):
        for kind in ("self","unknown","forward"):
            with self.subTest(kind=kind), self.graph_fixture() as g:
                name=g.policy["target_order"][0]
                dependency=(name if kind=="self" else
                    "P196.UnselectedFreshDependency" if kind=="unknown" else
                    g.policy["new_definition_support_modules"][0])
                g.write_source(name,g.policy["targets"][name]["imports"]+[dependency])
                g.write_expected()
                with self.assertRaisesRegex(ValueError,
                        "acyclic" if kind=="self" else
                        "declared proof dependency" if kind=="unknown" else
                        "strict dependency order"):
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
            with self.assertRaisesRegex(ValueError,"exact335 original plus31"):
                self.graph(g)


    def boundary(self,metadata=None,environment=None,existing=None):
        t=self.resume_descriptor["transport"]
        # Explicit synthetic API records containing only the validated fields.
        meta={"artifact":{"id":t["artifact_id"],"name":t["artifact_name"],
              "size_in_bytes":t["artifact_bytes"],"digest":"sha256:"+t["artifact_sha256"],
              "expired":False,"workflow_run":{"id":t["run_id"],"head_sha":t["source_commit"]}},
              "run":{"id":t["run_id"],"head_sha":t["source_commit"],"run_attempt":1,
                     "status":"completed","conclusion":"success"},
              "job":{"id":t["job_id"],"run_id":t["run_id"],"status":"completed","conclusion":"success"}}
        if metadata:
            target=meta[metadata["record"]]
            for key in metadata["path"][:-1]:
                target=target[key]
            self.assertNotEqual(target[metadata["path"][-1]],metadata["value"])
            target[metadata["path"][-1]]=metadata["value"]
        api="https://api.github.com/repos/"+self.policy["repository"]
        urls=[api+"/actions/artifacts/"+str(t["artifact_id"]),
              api+"/actions/runs/"+str(t["run_id"]),api+"/actions/jobs/"+str(t["job_id"]),
              api+"/actions/artifacts/"+str(t["artifact_id"])+"/zip"]
        responses={urls[i]:json.dumps(meta[key]).encode()
                   for i,key in enumerate(("artifact","run","job"))}
        def read(url):
            if url==urls[3]:
                raise IntakeBoundaryReached("mocked archive boundary; no payload returned")
            self.assertIn(url,responses)
            return responses[url]
        reader=types.SimpleNamespace(get=mock.Mock(side_effect=read))
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            out=Path(directory)
            if existing:
                path=out/existing
                path.write_text("{}") if existing.endswith(".json") else path.mkdir()
            with mock.patch.dict(os.environ,environment or {},clear=False):
                # This synthetic path substitutes only the fixed output constant; live admission stays real.
                with mock.patch.object(self.resumer,"ORIGINAL_OUT",out.resolve()), \
                     mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no copy before complete authentication")) as copied:
                    expected=ValueError if metadata or environment or existing else IntakeBoundaryReached
                    with self.assertRaises(expected):
                        self.resumer.restore(self.root,out,self.common,self.policy,
                                              self.resume_descriptor,reader,self.utility)
                    copied.assert_not_called()
        return reader,urls

    def test_real_J_admission_reaches_only_mocked_archive_boundary(self):
        reader,urls=self.boundary()
        self.assertEqual([call.args[0] for call in reader.get.call_args_list],urls)

    def test_current_J_restoration_has_exact_identity_and_separate_child_I_plan(self):
        record=self.restorer.restoration_fields(self.historical_j_policy,self.descriptor)
        self.assertEqual(record["source_commit"],os.environ["GITHUB_SHA"])
        self.assertEqual(record["run_id"],os.environ["GITHUB_RUN_ID"])
        self.assertEqual(record["policy_sha256"],os.environ["PINS_SHA256"])
        self.assertEqual((record["accepted_inputs"],record["complete_context"]),(335,366))
        self.assertEqual(record["fresh_modules"],self.policy["target_order"])
        self.assertEqual((record["fresh_actions"],record["fresh_mathematical_assertions"]),(124,98))
        self.assertEqual((record["fresh_mathematical_modules"],record["fresh_definition_modules"],
                          record["fresh_definition_signatures"]),(30,1,3))
        self.assertEqual((record["original_actions_reused"],record["original_mathematical_assertions"]),(4,2))
        self.assertEqual((record["prior_b_finite3_actions_reused"],
                          record["prior_b_finite3_mathematical_assertions"]),(12,15))
        self.assertEqual((record["prior_finite8_actions_reused"],
                          record["prior_finite8_mathematical_assertions"]),(32,19))
        self.assertEqual(record["prior_finite8_definition_signatures"],2)
        self.assertEqual(record["definition_theorem_credit"],0)
        self.assertEqual(record["all_original_input_actions_reused"],48)
        self.assertEqual(record["current_api_snapshot_count"],15)
        self.assertEqual(record["historical_current_restoration_records"],
                          self.descriptor["current_restoration_records"])
        self.assertEqual(record["origins"],self.descriptor["original_contract_origins"])
        self.assertIs(record["historical_child_plans_retained"],True)
        self.assertIs(record["new_acceptance_claimed"],False)
        for key in ("original_actions_repeated","prior_finite8_actions_repeated",
                    "prior_b_finite3_actions_repeated","Lean_invocations","ledger_writes",
                    "nested_archive_acquisitions"):
            self.assertEqual(record[key],0)
        child=self.restorer.child_three_fields(self.descriptor)
        historical=copy.deepcopy(self.descriptor["current_restoration_records"]["original_three"]["fields"])
        historical.update(source_commit=os.environ["GITHUB_SHA"],run_id=os.environ["GITHUB_RUN_ID"],
                          policy_sha256=os.environ["PINS_SHA256"])
        self.assertEqual(child,historical)
        self.assertEqual((child["accepted_inputs"],child["complete_context"]),(334,335))
        self.assertEqual((child["fresh_actions"],child["fresh_mathematical_assertions"]),(4,2))
        self.assertEqual(child["fresh_modules"],self.policy["input_modules"]["original_i"])
        raw=(json.dumps(child,indent=2,sort_keys=True)+"\n").encode()
        self.assertEqual(hashlib.sha256(raw).hexdigest(),record["current_original_three_restoration_sha256"])
        i_common,i_policy=self.common.historical_i_context(self.root,self.policy)
        path=self.common.RETAINED_I["restore_three_file"]
        three=self.common.load(self.root,path,self.policy["program_sha256"][path],"j_child_writer_fixture")
        d3=three.load_descriptor(self.root,i_common,i_policy)
        self.assertEqual(three.restoration_fields(i_policy,d3),child)

    def test_historical_F_and_I_cannot_replace_current_J_policy(self):
        for context in (self.common.historical_context,self.common.historical_i_context,
                        self.common.historical_j_context):
            old_common,historical=context(self.root,self.policy)
            self.assertNotEqual(historical["branch"],self.policy["branch"])
            with self.assertRaises(ValueError):
                self.common.scope(historical)
            with self.assertRaises(ValueError):
                old_common.scope(self.policy)
        text=inspect.getsource(self.restorer)
        for forbidden in ("historical_common.verify(","i_common.verify(","one.acquire(",
                          "two.acquire(","eight.restore(","one.install(","two.install(",
                          "one.validate_restored(","two.validate_restored(","three.restore("):
            self.assertNotIn(forbidden,text)

    def test_prepare_authenticates_all_original_contracts_before_payload(self):
        text=inspect.getsource(self.prepare.prepare)
        self.assertLess(text.index("common.verify("),text.index("common.original_inputs("))
        self.assertLess(text.index("restorer.restore("),text.index('payload = out/"payload"'))
        self.assertLess(text.index("bindings == original335"),text.index('payload = out/"payload"'))
        self.assertLess(text.index('payload = out/"payload"'),text.index("common.copy_exact("))
        self.assertIn("dict(finite_locations,**three_locations,**i_locations)",text)
        self.assertIn('"the new name has no accepted source or object"',text)
        self.assertIn('"fresh target object is absent"',text)
        self.assertIn("validate_prepared_inputs(root,out,policy)",text)

    def test_all_nested_contract_validators_precede_returned_input_authority(self):
        text=inspect.getsource(self.restorer.validate_all)
        for token in ("three.validate_all(","validate_i_contract(","validate_original_context(",
                      "validate_context_api(","validate_current_metadata(","bindings_and_locations("):
            self.assertIn(token,text)
        self.assertLess(text.index("three.validate_all("),text.index("validate_i_contract("))
        self.assertLess(text.index("validate_i_contract("),text.index("bindings_and_locations("))
        self.assertLess(text.index("validate_original_context("),text.index("bindings_and_locations("))
        self.assertNotIn("common.copy_exact(",text)
        i_common,i_policy=self.common.historical_i_context(self.root,self.policy)
        path=self.common.RETAINED_I["restore_three_file"]
        three=self.common.load(self.root,path,self.policy["program_sha256"][path],"j_nested_validator_source")
        child=inspect.getsource(three.validate_all)
        for token in ("eight.validate_all(","one.validate_all(","two.validate_all(",
                      "validate_y_contract(","bindings_and_locations("):
            self.assertIn(token,child)
        self.assertLess(child.index("two.validate_all("),child.index("validate_y_contract("))
        restore=inspect.getsource(self.restorer.restore)
        self.assertLess(restore.index("common.verify("),restore.index("three.fetch_current_metadata("))
        self.assertLess(restore.index("cache_names ="),restore.index("three.fetch_current_metadata("))
        self.assertLess(restore.index("validate_all("),restore.index("common.atomic("))
        self.assertLess(restore.index("validate_all("),restore.index("return result"))
        outer=inspect.getsource(self.resumer.validate_all)
        for token in ("previous.validate_all(","validate_texts(","validate_original_context(",
                      "validate_original_contract(","validate_context_api(","validate_current_metadata(",
                      "bindings_and_locations("):
            self.assertIn(token,outer)
        self.assertLess(outer.index("previous.validate_all("),outer.index("validate_original_contract("))
        self.assertLess(outer.index("validate_original_context("),outer.index("bindings_and_locations("))
        self.assertLess(outer.index("validate_original_contract("),outer.index("bindings_and_locations("))
        self.assertNotIn("common.copy_exact(",outer)
        acquire=inspect.getsource(self.resumer.acquire_originals)
        self.assertLess(acquire.index("common.verify("),acquire.index("three.fetch_current_metadata("))
        self.assertLess(acquire.index("cache_names ="),acquire.index("three.fetch_current_metadata("))
        self.assertLess(acquire.index("validate_all("),acquire.index("common.atomic("))
        self.assertNotIn("previous.restore(",acquire)
        self.assertNotIn("old_common.verify(",inspect.getsource(self.resumer))
        install=inspect.getsource(self.resumer.install_original_targets)
        self.assertLess(install.index("_validate_restored_bundle("),install.index("common.copy_exact("))
        self.assertLess(install.index("actual == expected"),install.index("common.copy_exact("))
        self.assertLess(install.index("all three current sources"),install.index("common.copy_exact("))
        self.assertIn("dict(records[\"execution.json\"][\"targets\"])",install)
        self.assertEqual(str(self.resumer.ORIGINAL_OUT),
                         "/home/runner/work/_temp/b-odd-gap-eleven-stage-isolated")

    def test_nested_carriers_are_authenticated_before_metadata_and_not_reacquired(self):
        i_common,i_policy=self.common.historical_i_context(self.root,self.policy)
        path=self.common.RETAINED_I["restore_three_file"]
        three=self.common.load(self.root,path,self.policy["program_sha256"][path],"j_nested_seed_source")
        seed=inspect.getsource(three.seed_nested)
        self.assertLess(seed.index("common.digest(source)"),seed.index("fetch_current_metadata("))
        self.assertLess(seed.index("fetch_current_metadata("),seed.index("common.copy_exact("))
        self.assertLess(seed.index("common.copy_exact("),seed.index("previous.unpack("))
        restore=inspect.getsource(self.restorer.restore)
        self.assertEqual(restore.count("three.seed_nested("),4)
        self.assertEqual(inspect.getsource(self.restorer).count('"/zip"'),1)
        self.assertIn('cache_names = (CACHE,three.CACHE,two.CACHE,one.CACHE,eight.CACHE)',restore)
        self.assertIn('out/eight.CACHE/"original/original_four/original.zip"',restore)
        self.assertIn('out/eight.CACHE/"prior_four"',restore)
        self.assertNotIn("three.restore(",restore)
        for source in ("run.py","accept.py"):
            current=(self.root/CONTROL/source).read_text()
            self.assertIn('"original_j_three/restoration.json"',current)
            self.assertIn('"original_i/restoration.json"',current)
            self.assertIn('"original_three/restoration.json"',current)
        acquire=inspect.getsource(self.resumer.acquire_originals)
        self.assertEqual(acquire.count("three.seed_nested("),5)
        self.assertEqual(inspect.getsource(self.resumer).count('"/zip"'),1)
        self.assertIn("cache_names = (CACHE, previous.CACHE, three.CACHE, two.CACHE, one.CACHE, eight.CACHE)",acquire)
        self.assertIn('cache / "original/original_i/original.zip"',acquire)
        self.assertIn('out / eight.CACHE / "original/original_four/original.zip"',acquire)
        self.assertIn('out / eight.CACHE / "prior_four"',acquire)
        self.assertNotIn("previous.restore(",acquire)
        self.assertNotIn("three.restore(",acquire)

    def test_original335_preload_precedes_every_fresh_action(self):
        text=(self.root/CONTROL/"run.py").read_text()
        self.assertLess(text.index("restorer.validate_restored("),text.index("restorer.install_original_targets("))
        self.assertLess(text.index("restorer.install_original_targets("),text.index("fixed_files ="))
        self.assertLess(text.index("ready = dict(accepted)"),text.index("        check_inputs({})"))
        self.assertLess(text.index("len(ready) == 338"),text.index("        check_inputs({})"))
        self.assertIn("accepted == original335",text)
        self.assertIn('config = {"modules":ready,"targets":{name:b},"target_order":[name]}',text)
        loop=text[text.index("for index,name in enumerate(order):"):]
        self.assertLess(loop.index("if name in original_modules:"),loop.index('record["active_target"] = name'))
        self.assertLess(loop.index("continue"),loop.index("node.mkdir("))
        self.assertIn('common.exact_json(record["targets"][name],restored_targets[name])',loop)
        self.assertIn('"targets":dict(restored_targets)',text)
        self.assertIn('record["fresh_action_count"] = 112',text)
        self.assertIn('record["reused_action_count"] = 12',text)
        self.assertIn('"original_j_actions_repeated":0',text)
        self.assertIn('"original_i_actions_repeated":0',text)
        self.assertIn('"original_b_finite3_actions_repeated":0',text)


    def test_acceptance_requires31_complete_contracts_and_exact366_objects(self):
        text=(self.root/CONTROL/"accept.py").read_text()
        for token in ("inputs==original335==verified_inputs and len(inputs)==335",
                      "actual_objects==expected_objects and len(actual_objects)==366",
                      "actions_seen==124 and fresh_actions_seen==112 and reused_actions_seen==12",'len(actions)==4',
                      '"complete_object_context":366','"native_targets":31',
                      '"new_mathematical_endpoints":98',
                      '"new_definition_support_modules":1',
                      '"definition_signature_check_count":3'):
            self.assertIn(token,text)
        self.assertIn('"audit-imported-endpoints-0"',text)
        self.assertIn('"explicit-full-type-and-axiom-audit"',text)
        self.assertIn('"original_b_finite3_contracts_reused":3',text)
        self.assertIn('"original_b_finite3_actions_reused":12',text)
        self.assertIn('"original_i_contracts_reused":1',text)
        self.assertIn('"original_i_actions_reused":4',text)
        self.assertIn('"reused_input_actions":48',text)
        self.assertIn('"original_j_contracts_reused":3',text)
        self.assertIn('"original_j_actions_reused":12',text)
        self.assertIn('"fresh_actions":112,"reused_actions":12',text)
        self.assertIn('descriptor["original_global_bindings"][name]',text)

    def test_current_workflow_orders_all_fixtures_before_any_acquisition(self):
        text=(self.root/WORKFLOW).read_text()
        for name in ("test_b_odd_gap_eleven.py","test_historical_contracts.py",
                     "test_original_three.py","test_original_i.py","test_original_j_three.py"):
            command='python3 -B "$CONTROL/'+name+'"'
            self.assertEqual(text.count(command),1)
            self.assertLess(text.index(command),text.index('python3 -B tools/verify.py --rules-only'))
            self.assertLess(text.index(command),text.index('python3 -B "$CONTROL/prepare_original314.py"'))
        self.assertLess(text.index('python3 -B "$CONTROL/prepare.py"'),
                        text.index('python3 -u -B "$CONTROL/run.py"'))
        self.assertLess(text.index('python3 -u -B "$CONTROL/run.py"'),
                        text.index('python3 -B "$CONTROL/accept.py"'))
        self.assertNotIn("GITHUB_REF_NAME=",text)
        self.assertIn("timeout-minutes: 40",text)
        self.assertIn("ulimit -v 8388608",text)
        self.assertIn("ulimit -v 2097152",text)
        self.assertIn("ulimit -t 300",text)

    def test_declared_current_and_historical_fixture_counts(self):
        item=self.policy["prerequisites"]
        prerequisite=json.loads(self.common.pinned(self.root,item["path"],item["sha256"]).read_bytes())
        self.assertEqual(prerequisite["retained_C_test_count"],4332)
        self.assertEqual(prerequisite["retained_C_command_count"],23)
        self.assertEqual(prerequisite["historical_F_test_count"],5828)
        self.assertEqual(prerequisite["historical_F_command_count"],27)
        self.assertIs(prerequisite["historical_F_admission_repeated"],False)
        self.assertEqual(prerequisite["historical_I_test_count"],6194)
        self.assertIs(prerequisite["historical_I_admission_repeated"],False)
        self.assertEqual(prerequisite["historical_J_test_count"],7082)
        self.assertEqual(prerequisite["historical_J_command_count"],27)
        self.assertIs(prerequisite["historical_J_admission_repeated"],False)
        self.assertEqual(prerequisite["historical_J_source_commit"],self.common.RETAINED_J["source_commit"])
        self.assertEqual(prerequisite["fresh_control_command"]["test_count"],MAIN_TEST_COUNT)
        self.assertEqual(prerequisite["fresh_historical_contract_command"]["test_count"],1320)
        self.assertEqual(prerequisite["fresh_original_three_command"]["test_count"],316)
        self.assertEqual(prerequisite["fresh_original_i_command"]["test_count"],492)
        self.assertEqual(prerequisite["fresh_original_i_command"]["explicit_protocol_context"],
                         "HISTORICAL_J_AFTER_GENUINE_CURRENT_CONTINUATION_ADMISSION")
        current=prerequisite["fresh_original_j_three_command"]
        self.assertEqual(current["test_count"],869)
        self.assertEqual((current["positive_cases"],current["typed_original_negative_cases"],
                          current["original_text_corruption_cases"],current["current_envelope_negative_cases"]),
                         (11,684,51,123))
        self.assertEqual(current["excluded_catalog_candidates"],89)
        self.assertIs(current["materialization_stub_used_only_for_current_envelope_tests"],True)
        self.assertIs(current["current_admission_or_acquisition_credit"],False)
        self.assertEqual(prerequisite["required_command_count"],28)
        self.assertEqual(prerequisite["required_test_count"],6460+MAIN_TEST_COUNT+current["test_count"])
        for key in ("fresh_control_command","fresh_historical_contract_command",
                    "fresh_original_three_command","fresh_original_i_command","fresh_original_j_three_command"):
            command=prerequisite[key]
            self.assertEqual(self.common.digest(self.root/command["path"]),command["sha256"])

    def test_historical_adapter_rejects_a_current_policy_substitution(self):
        path=CONTROL+"/historical_f_contract_fixtures.py"
        adapter=self.common.load(self.root,path,self.policy["program_sha256"][path],"g_historical_policy_test")
        with self.assertRaises(AssertionError):
            adapter._policy_context(self.policy)
        _,historical=self.common.historical_context(self.root,self.policy)
        self.assertEqual(adapter._policy_context(historical),historical)

    def test_all_fifty_historical_admission_obligations_have_real_J_replacements(self):
        path=CONTROL+"/historical_exclusion_replacements.json"
        records=json.loads(self.common.pinned(self.root,path,self.policy["program_sha256"][path]).read_bytes())
        self.assertEqual(records["total"],50)
        self.assertEqual(len(records["replacements"]),50)
        names=set(unittest.defaultTestLoader.getTestCaseNames(type(self)))
        seen=set()
        for item in records["replacements"]:
            key=(item["historical_group"],item["historical_test"])
            self.assertNotIn(key,seen)
            seen.add(key)
            self.assertTrue(item["current_J_tests"])
            self.assertTrue(set(item["current_J_tests"]).issubset(names))
        self.assertIs(records["old_F_admission_executed"],False)
        self.assertIs(records["actual_event_identity_rewritten"],False)

    def test_selected_source_inventory_binds_all_original_and_new_sources(self):
        pin=self.policy["source_inventory"]
        inventory=json.loads(self.common.pinned(self.root,pin["path"],pin["sha256"]).read_bytes())
        self.assertEqual(inventory["selected_order"],self.policy["target_order"])
        self.assertEqual((inventory["accepted_original_context"],inventory["complete_context"]),(335,366))
        self.assertEqual((inventory["new_mathematical_modules"],inventory["full_type_assertions"],
                          inventory["fresh_action_count"]),(30,98,112))
        self.assertEqual((inventory["new_definition_support_modules"],
                          inventory["definition_signature_checks"],inventory["definition_theorem_credit"]),(1,3,0))
        self.assertEqual(inventory["accepted_Y_source_sha256"],
            self.descriptor["accepted334"]["original_three_bindings"][
                "P196.Direct196Overflow.BGrowingYEightObstruction"]["source_sha256"])
        self.assertEqual(inventory["original_i_binding"],
            self.descriptor["accepted335"]["original_i_bindings"]["P196.Direct196Overflow.BFiveMFourReturnUpperCut"])
        self.assertEqual((inventory["original_j_target_modules"],inventory["ready_object_context"],
                          inventory["fresh_target_modules"],inventory["fresh_full_type_assertions"]),
                         (3,338,28,92))
        self.assertEqual(inventory["reused_target_actions"],12)
        self.assertEqual(len(inventory["selected"]),31)
        for item in inventory["selected"]:
            binding=self.policy["targets"][item["module"]]
            self.assertEqual(item["source"]["sha256"],binding["source_sha256"])
            self.assertEqual(item["audit"]["sha256"],binding["audit_sha256"])
            self.assertEqual(item["imports"],binding["imports"])
            self.assertEqual(item["endpoints"],binding["endpoints"])
            self.assertEqual(item["definition_endpoints"],binding["definition_endpoints"])
            self.assertEqual(item["source_api_review"]["status"],"SOURCE_ONLY_PEER_COMPLETE")


    def test_short_audit_routes_require_literal_owner_openings(self):
        for name,owner in SHORT_AUDIT_ROUTES.items():
            text=(self.root/self.policy["targets"][name]["audit_file"]).read_text()
            self.assertEqual(audited_endpoint_names(name,text),self.policy["targets"][name]["endpoints"])
            changed=text.replace("open "+owner+"\n","")
            self.assertNotEqual(changed,text)
            with self.assertRaises(ValueError):
                audited_endpoint_names(name,changed)

    def test_short_audit_routes_reject_foreign_and_unknown_owners(self):
        for name in SHORT_AUDIT_ROUTES:
            text=(self.root/self.policy["targets"][name]["audit_file"]).read_text()
            token=re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)",text,re.M)[0]
            for foreign in ("Foreign."+token,"Direct196Overflow.Foreign."+token):
                changed=text.replace("#print axioms "+token,"#print axioms "+foreign,1)
                with self.assertRaises(ValueError):
                    audited_endpoint_names(name,changed)
            with self.assertRaises(ValueError):
                audited_endpoint_names("P196.Direct196Overflow.UnknownOwner",text)

    def test_definition_support_import_audit_is_empty_but_full_signature_audit_is_not(self):
        name=self.policy["new_definition_support_modules"][0]
        b=self.policy["targets"][name]
        self.assertEqual(b["endpoints"],[])
        self.assertEqual(b["new_endpoints"],[])
        self.assertEqual(b["retained_endpoints"],[])
        self.assertEqual(len(b["definition_endpoints"]),3)
        self.assertEqual(self.utility.audit_axioms("",[]),{})
        raw=(self.root/b["audit_file"]).read_text()
        self.assertEqual(re.findall(r"^#check\s+\(([A-Za-z0-9_.]+)\s*:",raw,re.M),b["definition_endpoints"])
        self.assertEqual(re.findall(r"^#print axioms",raw,re.M),[])
        self.assertEqual(len(raw.strip())>0,True)
        self.assertEqual(self.policy["scope"]["zero_endpoint_support_import_audits"],1)

    def test_historical_I_pure_fixtures_have_explicit_context_after_current_admission(self):
        text=(self.root/CONTROL/"test_original_three.py").read_text()
        self.assertLess(text.index("common.verify("),text.index("common.historical_i_context("))
        self.assertIn("adapter.load_suite(root,historical_policy,historical_common,restorer)",text)
        self.assertNotIn("os.environ[",text[text.index("common.verify("):])
        self.assertNotIn("patch.dict",text)

    def test_original_J_context_and_live_pins_are_separate(self):
        historical_common,historical=self.common.historical_j_context(self.root,self.policy)
        self.assertEqual(historical,self.historical_j_policy)
        self.assertEqual(historical["branch"],"ci/direct196-b-odd-gap-eleven-31-retry1-65c2ee8f-5c8c105226cc")
        self.assertNotEqual(historical["branch"],self.policy["branch"])
        for file_key,hash_key in (("policy_file","policy_sha256"),("common_file","common_sha256"),
                                  ("restore_i_file","restore_i_sha256")):
            retained=self.common.RETAINED_J
            self.assertEqual(self.policy["program_sha256"][retained[file_key]],retained[hash_key])
        self.assertEqual((self.policy["scope"]["accepted_inputs"],self.policy["scope"]["ready_inputs"],
                          self.policy["scope"]["closure_modules"]),(335,338,366))
        self.assertEqual(self.policy["reuse_j_three"]["completed_modules"],self.policy["target_order"][:3])
        self.assertEqual(self.policy["reuse_j_three"]["fresh_modules"],self.policy["target_order"][3:])
        historical_common.scope(historical)
        with self.assertRaises(ValueError):
            self.common.scope(historical)
        with self.assertRaises(ValueError):
            historical_common.scope(self.policy)

    def test_unchanged_I_fixtures_use_historical_J_after_live_admission(self):
        text=(self.root/CONTROL/"test_original_i.py").read_text()
        self.assertLess(text.index("common.verify("),text.index("common.historical_j_context("))
        self.assertLess(text.index('policy["program_sha256"][path]'),
                        text.index("common.historical_j_context("))
        self.assertIn("adapter.load_suite(root,historical_policy,historical_common,restorer)",text)
        self.assertNotIn("os.environ[",text[text.index("common.verify("):])
        self.assertNotIn("patch.dict",text)

    def test_current_outer_J3_writer_binds_both_exact_historical_child_writers(self):
        record=self.resumer.restoration_fields(self.policy,self.resume_descriptor)
        self.assertEqual(record["source_commit"],os.environ["GITHUB_SHA"])
        self.assertEqual(record["run_id"],os.environ["GITHUB_RUN_ID"])
        self.assertEqual(record["policy_sha256"],os.environ["PINS_SHA256"])
        self.assertEqual((record["accepted_inputs"],record["ready_context_after_install"],
                          record["complete_context"]),(335,338,366))
        self.assertEqual(record["completed_modules"],self.policy["target_order"][:3])
        self.assertEqual(record["fresh_modules"],self.policy["target_order"][3:])
        self.assertEqual((record["fresh_actions"],record["fresh_mathematical_modules"],
                          record["fresh_mathematical_assertions"],record["fresh_definition_modules"],
                          record["fresh_definition_signatures"]),(112,27,92,1,3))
        self.assertEqual((record["original_actions_reused"],record["original_mathematical_modules"],
                          record["original_mathematical_assertions"]),(12,3,6))
        self.assertEqual((record["prior_original_input_actions_reused"],record["all_original_actions_reused"]),
                         (48,60))
        self.assertEqual((record["current_api_snapshot_count"],record["current_restoration_envelope_count"]),(18,3))
        self.assertEqual(record["origins"],self.resume_descriptor["original_contract_origins"])
        self.assertEqual(record["historical_current_restoration_records"],
                         self.resume_descriptor["current_restoration_records"])
        self.assertEqual(record["original_global_status"],"FAILED_INCOMPLETE")
        self.assertIs(record["historical_child_plans_retained"],True)
        self.assertIs(record["new_acceptance_claimed"],False)
        for field in ("original_actions_repeated","prior_original_input_actions_repeated",
                      "original_definition_signatures","definition_theorem_credit","Lean_invocations",
                      "ledger_writes","nested_archive_acquisitions"):
            self.assertEqual(record[field],0)
        child_i,child_three=self.resumer.child_restoration_fields(self.resume_descriptor)
        self.assertEqual(child_i,self.restorer.restoration_fields(self.historical_j_policy,self.descriptor))
        self.assertEqual(child_three,self.restorer.child_three_fields(self.descriptor))
        self.assertEqual((child_i["fresh_actions"],child_i["fresh_mathematical_assertions"],
                          child_i["fresh_definition_signatures"]),(124,98,3))
        self.assertEqual((child_three["fresh_actions"],child_three["fresh_mathematical_assertions"]),(4,2))
        for child,hash_key in ((child_i,"current_original_i_restoration_sha256"),
                               (child_three,"current_original_three_restoration_sha256")):
            raw=(json.dumps(child,indent=2,sort_keys=True)+"\n").encode()
            self.assertEqual(self.resumer.writer_bytes(child),raw)
            self.assertEqual(hashlib.sha256(raw).hexdigest(),record[hash_key])
        self.assertEqual(child_i["current_original_three_restoration_sha256"],
                         record["current_original_three_restoration_sha256"])

MAIN_TEST_COUNT = 693

def install_mutation(case):
    def test(self):
        p=copy.deepcopy(self.policy)
        target=p
        for key in case["path"][:-1]:
            self.assertIn(key,target)
            target=target[key]
        leaf=case["path"][-1]
        self.assertIn(leaf,target)
        canonical=lambda value:json.dumps(value,sort_keys=True,separators=(",",":"))
        self.assertEqual(canonical(target[leaf]),canonical(case["before"]))
        self.assertNotEqual(canonical(target[leaf]),canonical(case["value"]))
        target[leaf]=copy.deepcopy(case["value"])
        with self.assertRaises(ValueError):
            if case["validator"]=="scope":
                self.common.scope(p)
            elif case["validator"]=="retained_controls":
                self.common.retained_controls(self.root,p)
            else:
                self.fail("unknown fixed mutation validator")
    return test

def install_admission(case):
    def test(self):
        with self.assertRaises(ValueError):
            self.verified(env=case["env"])
        reader,_=self.boundary(environment=case["env"])
        reader.get.assert_not_called()
    return test

def install_entry(case):
    def test(self):
        self.original_entry_boundary(case["env"],False)
    return test

def install_existing(case):
    def test(self):
        reader,_=self.boundary(existing=case["path"])
        reader.get.assert_not_called()
    return test

def install_api(case):
    def test(self):
        reader,urls=self.boundary(metadata=case)
        self.assertEqual([call.args[0] for call in reader.get.call_args_list],urls[:3])
    return test

for case in MUTATIONS:
    setattr(OddGapElevenControls,"test_scope_rejects_"+case["label"],install_mutation(case))
for case in ADMISSION_CASES:
    setattr(OddGapElevenControls,"test_admission_rejects_"+case["label"],install_admission(case))
for case in ENTRY_CASES:
    setattr(OddGapElevenControls,"test_original_entry_rejects_"+case["label"],install_entry(case))
for case in EXISTING_CASES:
    setattr(OddGapElevenControls,"test_existing_"+case["label"]+"_blocks_requests",install_existing(case))
for case in API_CASES:
    setattr(OddGapElevenControls,"test_transport_rejects_"+case["label"],install_api(case))

if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OddGapElevenControls)
    if suite.countTestCases()!=MAIN_TEST_COUNT:
        raise AssertionError("complete current odd-gap eleven control declaration count")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
