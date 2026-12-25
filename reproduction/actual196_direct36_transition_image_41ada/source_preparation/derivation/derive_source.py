#!/usr/bin/env python3
"""Metadata/source derivation only. No source imports, emitters, proof or query."""
from pathlib import Path
import ast, hashlib, json, sys

ROOT=Path("/workspace/scratch/41adaf5a294f")
PARENT=ROOT/"strengthened_terminal_intake_51803257892/inputs/package"
BASE=PARENT/"source/dfa196_search"
DEST=Path("/tmp/p196_transition_image_native_successor_source_preparation_0001")
INPUT=Path(__file__).with_name("native_successor_source_inputs_0001.json")
DATA=json.loads(INPUT.read_bytes())
PARENT_COMMIT="0db06babace4d47bbd9e9d738deb4b1d14d9879e"
PARENT_TREE="4e6b2683b34d2fdada2e561245e08eecd7de014e"
ORDER="existing-strengthened-then-image-definitions-input-output-projections"
ADAPTER_SHA="47a5e27eaa5cfcc5c8dac3ec0f7278b874741581b21de4089aebcf9f10eba060"
THEOREM_SHA="8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5"
ENDPOINTS=[
"Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage."+s
for s in ("image_definition_iff","canonical_image_definitions","joint_image_projection","concrete_image_witness")]
PREFIX="source/dfa196_search/"
PROOF=PREFIX+"profile_transition_image_proof/"
def need(ok,msg):
 if not ok:raise RuntimeError(msg)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(obj):return (json.dumps(obj,indent=2,ensure_ascii=True)+"\n").encode()
def info(raw,path=None):
 d={"bytes":len(raw),"sha256":digest(raw),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
 if path is not None:d["path"]=path
 return d
def write(path,raw):
 if isinstance(raw,str):raw=raw.encode()
 p=DEST/path;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(raw)
 return info(raw,path)
def read(name):return (BASE/name).read_text()
def derive(before,edits):
 after=before
 for i,e in enumerate(edits):
  need(after.count(e["old"])==e["count"],"forward anchor "+str(i))
  after=after.replace(e["old"],e["new"])
 reverse=after
 for i,e in reversed(list(enumerate(edits))):
  need(reverse.count(e["new"])==e["count"],"inverse anchor "+str(i))
  reverse=reverse.replace(e["new"],e["old"])
 need(reverse==before,"whole exact inverse")
 return after
def edit(old,new,count=1):return {"old":old,"new":new,"count":count}
need(not DEST.exists(),"new source destination must be absent")
manifest_raw=(PARENT/"manifest.json").read_bytes()
need(digest(manifest_raw)=="c201fd3de357eb70cc1ce1fd69bf346a40bcbf0008f92a92ce0205c0f7fcac44","parent manifest")
manifest=json.loads(manifest_raw)
for row in manifest["files"]:
 p=PARENT/"source"/row["path"]
 need(p.is_file() and not p.is_symlink() and p.stat().st_size==row["bytes"] and digest(p.read_bytes())==row["sha256"],"inherited source "+row["path"])
need(len(manifest["files"])==374,"all original source files")
parent_driver=read("run_actual196_direct36_strengthened_profile.py")
parent_records=read("direct36_strengthened_profile_records.py")
need(digest(parent_driver.encode())=="85ee91f281333c9d52577c7d60fb88e6b4eed343312076e70933f0dab1db47cb","parent driver")
need(digest(parent_records.encode())=="08cc2a3bcd757828b9689a7b29e11326689e82839c1755c12b3f9527b6f274e3","parent records")
need(digest(DATA["controls_acceptance_raw"].encode())=="c5f653288a2486712707d6a667ba3dfd56e7a932b6fac3a6532e497ac10cbfbb","actual control acceptance")
need(digest(DATA["parent_native_acceptance_raw"].encode())=="9a32b0ac09aec8a11c671b70d690a8480e8a978bf74938cc44145843bc468454","parent UNKNOWN acceptance")
DEST.mkdir(parents=True)
write("derivation/derive_source.py",Path(__file__).read_bytes())
write("derivation/source_binding_inputs.json",INPUT.read_bytes())
write("history/parent_driver.py.txt",parent_driver)
write("history/parent_records.py.txt",parent_records)
write("references/parent_native_manifest.json",manifest_raw)
write("references/parent_native_source_review.json",(PARENT/"source_review.json").read_bytes())
write("references/parent_native_dispatch.json",(PARENT/"dispatch.json").read_bytes())
write("references/parent_native_acceptance.json",DATA["parent_native_acceptance_raw"])
write("references/parent_operations_context.json",(PARENT/"operations_context.json").read_bytes())

evidence={}
for role,name,key in [
 ("controls_result","controls/result.json","controls_result_raw"),
 ("controls_invocation","controls/invocation.json","controls_invocation_raw"),
 ("controls_plan","controls/plan.json","controls_plan_raw"),
 ("controls_program","controls/program.py.txt","controls_program_raw"),
 ("controls_stdout","controls/stdout.txt","controls_stdout_raw"),
 ("controls_N36","controls/positive_N36.json","controls_n36_raw"),
 ("controls_acceptance","controls/independent_acceptance.json","controls_acceptance_raw"),
 ("numeric_source_review","numeric_source_review.json","numeric_source_review_raw")]:
 raw=DATA[key].encode();write(PROOF+name,raw)
 evidence[role]=info(raw,"dfa196_search/profile_transition_image_proof/"+name)
theorem=(ROOT/"profile_transition_image/source_preparation_0001/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileTransitionImage.lean").read_bytes()
need(digest(theorem)==THEOREM_SHA,"known theorem source")
write(PROOF+"ProfileTransitionImage.lean.txt",theorem)
evidence["theorem_source"]=info(theorem,"dfa196_search/profile_transition_image_proof/ProfileTransitionImage.lean.txt")
adapter=(ROOT/"profile_transition_image/numeric_source_preparation_0001/profile_transition_image_adapter.py").read_bytes()
need(digest(adapter)==ADAPTER_SHA,"reviewed adapter unchanged")
write(PREFIX+"profile_transition_image_adapter.py",adapter)
future_roles=("primary_report","source_object","compile_receipt","compile_log","source_snapshot","official_receipt",
 "invocation_receipt","replay_log","audit_source","audit_log","protected_snapshot","actual_plan","official_wrapper",
 "execution_review","independent_acceptance","same_witness_integration_review")
binding={
 "schema":"p196-transition-image-native-proof-control-binding-v1",
 "status":"UNBOUND_PENDING_ACTUAL_IMAGE_ONE_MODULE_FOUR_ENDPOINTS",
 "states":36,"order":ORDER,
 "parent_native_source":PARENT_COMMIT,"parent_native_query_sha256":"4fc8a20cfb16b3a7b3fc5d170b68ee5288c2ae4403d64d10841369fbc0aaf379",
 "parent_native_result":"UNKNOWN_NO_VALIDATED_CANDIDATE","parent_native_rerun_allowed":False,
 "retained_completed_refinements":6805,"retained_prefix_exclusions":213,
 "adapter_sha256":ADAPTER_SHA,"theorem_source_sha256":THEOREM_SHA,
 "module":"P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage",
 "qualified_endpoints":ENDPOINTS,"module_count":1,"endpoint_count":4,"accepted_imports":83,"prospective_closure":84,
 "source_API_review":{"commit":"29033647f839b854d46b1dc75211d37d2931a18f","git_blob":"e4542fad60a136d95f540818fd3a2fb79597dd1a","sha256":"b1e114ce061932f0d779f73418e07df22308b9f3a7c5e551689fd89c55a38d9e"},
 "numeric_source_review":{"commit":"65ab2658ecc93d00ee149d81f93a054a2ad8236b","sha256":"1ba1385b3705c55097af6cbdfbe306a018d7904e88a14b56d96cc2b0d57e5209"},
 "original_new_controls":{"source_commit":"8cec0b924f356ca7c7229aa268dd2b826d179d9c","result_commit":"5a852e64e19acc637b9f0e687b706bf5b52ba0ab","readback_commit":"b19ddce5a2bec83d3aa76c0cbf25cc3ba0b5c05f","acceptance_commit":"be1f9be8d55bb42bacf4f0f3961f8f519ba81c37","result_sha256":evidence["controls_result"]["sha256"],"independent_acceptance_sha256":evidence["controls_acceptance"]["sha256"],"repeated_here":False},
 "known_evidence":evidence,
 "actual_Lean_verification":None,"actual_image_evidence":{role:None for role in future_roles},
 "accepted_image_runtime_guard":None,"final_native_execution_review":None,
 "observed_finite_control_delta_N36":{"clauses":380412,"literal_occurrences":831420,"new_variables":684,"maximum_clause_length":37},
 "actual_native_counts":None,"actual_native_query_sha256":None,
 "full_numeric_CNF_equivalence_claimed":False,"P196":"UNRESOLVED"
}
binding_raw=encode(binding);binding_sha=digest(binding_raw)
write(PREFIX+"direct36_transition_image_binding.unbound.json",binding_raw)

gate='''"""Inert image-only gate boundary; genuine 1/4 evidence is still unavailable.
The original seven accepted gate implementations remain unchanged. This source
cannot enable a native query, even if somebody edits only the pending JSON fields.
A later actual-evidence guard derivative needs independent review before activation.
"""
import hashlib
import json
from pathlib import Path

BINDING_PATH = Path(__file__).resolve().parent / 'direct36_transition_image_binding.unbound.json'
BINDING_SHA256 = %r
_EXPECTED_STATUS = 'UNBOUND_PENDING_ACTUAL_IMAGE_ONE_MODULE_FOUR_ENDPOINTS'
def _read_binding():
    raw = BINDING_PATH.read_bytes()
    if hashlib.sha256(raw).hexdigest() != BINDING_SHA256:
        raise ValueError('Pinned transition-image source binding differs')
    value = json.loads(raw)
    if (type(value) is not dict or value.get('status') != _EXPECTED_STATUS
            or value.get('actual_Lean_verification') is not None
            or type(value.get('actual_image_evidence')) is not dict
            or any(v is not None for v in value['actual_image_evidence'].values())
            or value.get('accepted_image_runtime_guard') is not None
            or value.get('final_native_execution_review') is not None):
        raise ValueError('An unreviewed actual image binding was substituted')
    return value
BINDING = _read_binding()

def _refuse_unbound(pin):
    if type(pin) is not dict or pin != BINDING or _read_binding() != BINDING:
        raise ValueError('The complete transition-image source binding differs')
    raise ValueError('UNBOUND: genuine TransitionImage 1/4 acceptance and an independently reviewed actual runtime guard are required')

def check_gate(workspace, pin):
    return _refuse_unbound(pin)

def copy_gate_receipts(workspace, run_dir, pin):
    return _refuse_unbound(pin)

def check_run_gate(run_dir, pin):
    return _refuse_unbound(pin)
''' % binding_sha
write(PREFIX+"profile_transition_image_gate.py",gate)
gate_sha=digest(gate.encode())

fixed=dict(DATA["observed_image_record"]);fixed["image_id_inventory_sha256"]=None
new_records_helper='''
# The fixed shape comes from accepted NEW-family finite controls, not from a
# native query. The actual fresh-ID digest and full before/after counts are read
# from the new emission; no prospective final query digest or totals are pinned.
_IMAGE_FIXED_RECORD = json.loads(r\'\'\'%s\'\'\')
_IMAGE_ORDER = %r

def check_transition_image_extension_records(extension, total_clauses, total_variables):
    """Require the old full block, then validate measured image-only accounting."""
    require(type(extension) is dict, 'Missing transition-image extension')
    record = extension.get('profile_transition_image')
    accounting = extension.get('profile_transition_image_accounting')
    require(type(record) is dict and type(accounting) is dict,
            'Missing measured transition-image records')
    expected = dict(_IMAGE_FIXED_RECORD)
    actual_digest = record.get('image_id_inventory_sha256')
    require(type(actual_digest) is str and len(actual_digest) == 64
            and all(c in '0123456789abcdef' for c in actual_digest),
            'Malformed actual fresh-image ID digest')
    expected['image_id_inventory_sha256'] = actual_digest
    require(enc(record) == enc(expected), 'The complete new image-family record differs')
    count_fields = ('clauses_before', 'variables_before', 'clauses_after', 'variables_after',
                    'added_clauses', 'added_variables', 'added_literal_occurrences',
                    'maximum_added_clause_length')
    require(set(accounting) == set(count_fields) | {'schema', 'states', 'order'}
            and accounting['schema'] == 'p196-transition-image-observed-accounting-v1'
            and type(accounting['states']) is int and accounting['states'] == 36
            and accounting['order'] == _IMAGE_ORDER
            and all(type(accounting[k]) is int and accounting[k] >= 0 for k in count_fields),
            'The measured image accounting schema differs')
    # Apply the unchanged original checker to the actual boundary before images.
    check_strengthened_extension_records(extension, accounting['clauses_before'],
                                         accounting['variables_before'])
    require(type(total_clauses) is int and type(total_variables) is int
            and total_clauses == accounting['clauses_after']
            and total_variables == accounting['variables_after'],
            'Measured query counts differ from the emitted image boundary')
    require(accounting['clauses_after'] - accounting['clauses_before'] ==
            accounting['added_clauses'] == record['clauses']
            and accounting['variables_after'] - accounting['variables_before'] ==
            accounting['added_variables'] == record['new_variables']
            and accounting['added_literal_occurrences'] == record['literal_occurrences']
            and accounting['maximum_added_clause_length'] == record['max_clause_length'],
            'Measured image-only delta differs from the accepted new-family controls')

''' % (json.dumps(fixed,indent=2),ORDER)
record_edits=[
 edit("from profile_strengthened_gate import check_run_gate as check_strengthened_run_gate\n",
      "from profile_strengthened_gate import check_run_gate as check_strengthened_run_gate\nfrom profile_transition_image_gate import check_run_gate as check_image_run_gate\n"),
 edit("\ndef audit_history(rd, cfg):\n",new_records_helper+"\ndef audit_history(rd, cfg):\n"),
 edit("            'Simultaneous strengthened-witness proof/control binding differs')\n",
      "            'Simultaneous strengthened-witness proof/control binding differs')\n    image_gate = check_image_run_gate(rd, cfg['transition_image_gate'])\n    require(enc(image_gate) == enc(cfg['sources']['transition_image_lean_gate'])\n            and cfg.get('transition_image_order') == "+repr(ORDER)+",\n            'Accepted transition-image proof/control binding differs')\n"),
 edit("    check_strengthened_extension_records(extension, query['total_clauses'], query['total_variables'])\n",
      "    check_transition_image_extension_records(extension, query['total_clauses'], query['total_variables'])\n")
]
records=derive(parent_records,record_edits);records_sha=digest(records.encode())
write(PREFIX+"direct36_transition_image_records.py",records)

image_emission='''    # Append only the reviewed new image family after the exact old boundary.
    profile_transition_image_gate.check_gate(WORK, cfg['transition_image_gate'])
    image_before_clauses = len(learner.cnf)
    image_before_variables = learner.ids.top
    image_extension = profile_transition_image_adapter.add_profile_transition_image(
        learner, ROOT/'vendor', ROOT/'incoming_profile_proof/quotient_table.json',
        closure_record=closure_extension)
    image_records = dict(profile_transition_image=image_extension,
        profile_transition_image_accounting=dict(
            schema='p196-transition-image-observed-accounting-v1',
            states=36, order=%r,
            clauses_before=image_before_clauses, variables_before=image_before_variables,
            clauses_after=len(learner.cnf), variables_after=learner.ids.top,
            added_clauses=len(learner.cnf)-image_before_clauses,
            added_variables=learner.ids.top-image_before_variables,
            added_literal_occurrences=image_extension['literal_occurrences'],
            maximum_added_clause_length=image_extension['max_clause_length']))
    check_transition_image_extension_records(dict(strengthened_records, **image_records),
                                              len(learner.cnf), learner.ids.top)
''' % ORDER
extra_sources="""    'transition_image_adapter': ('dfa196_search/profile_transition_image_adapter.py', %r),
    'transition_image_gate_guard': ('dfa196_search/profile_transition_image_gate.py', %r),
    'transition_image_records': ('dfa196_search/direct36_transition_image_records.py', %r),
    'transition_image_binding': ('dfa196_search/direct36_transition_image_binding.unbound.json', %r),
""" % (ADAPTER_SHA,gate_sha,records_sha,binding_sha)
driver_edits=[
 edit("from direct36_strengthened_profile_records import PROTOCOL, checked_terminal, validate_config, check_strengthened_extension_records\n",
      "from direct36_transition_image_records import PROTOCOL, checked_terminal, validate_config, check_strengthened_extension_records, check_transition_image_extension_records\n"),
 edit("import profile_strengthened_gate\n", "import profile_strengthened_gate\nimport profile_transition_image_adapter\nimport profile_transition_image_gate\n"),
 edit("SOURCES = {\n","SOURCES = {\n"+extra_sources),
 edit("    out['profile_strengthened_lean_gate'] = profile_strengthened_gate.check_gate(WORK, prefix_exclusion.BINDING['profile_strengthened_gate'])\n",
      "    out['profile_strengthened_lean_gate'] = profile_strengthened_gate.check_gate(WORK, prefix_exclusion.BINDING['profile_strengthened_gate'])\n    out['transition_image_lean_gate'] = profile_transition_image_gate.check_gate(WORK, profile_transition_image_gate.BINDING)\n"),
 edit("(ROOT / 'direct36_strengthened_profile_records.py')", "(ROOT / 'direct36_transition_image_records.py')",2),
 edit("            'Strengthened-profile proof/control gate binding differs')\n",
      "            'Strengthened-profile proof/control gate binding differs')\n    require(enc(cfg['transition_image_gate']) == enc(profile_transition_image_gate.BINDING)\n            and cfg.get('transition_image_order') == "+repr(ORDER)+",\n            'Transition-image proof/control gate binding differs')\n"),
 edit("    check_strengthened_extension_records(strengthened_records, len(learner.cnf), learner.ids.top)\n",
      "    check_strengthened_extension_records(strengthened_records, len(learner.cnf), learner.ids.top)\n"+image_emission),
 edit("full_closure=closure_extension, encoding_complete=True, **strengthened_records))",
      "full_closure=closure_extension, encoding_complete=True, **strengthened_records, **image_records))"),
 edit("            profile_strengthened_order='cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection',\n",
      "            profile_strengthened_order='cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection',\n            transition_image_gate=profile_transition_image_gate.BINDING,\n            transition_image_order="+repr(ORDER)+",\n"),
 edit("        profile_strengthened_gate.copy_gate_receipts(WORK, rd, cfg['profile_strengthened_gate'])\n",
      "        profile_strengthened_gate.copy_gate_receipts(WORK, rd, cfg['profile_strengthened_gate'])\n        profile_transition_image_gate.copy_gate_receipts(WORK, rd, cfg['transition_image_gate'])\n")
]
driver=derive(parent_driver,driver_edits);driver_sha=digest(driver.encode())
write(PREFIX+"run_actual196_direct36_transition_image.py",driver)

# Parse only newly authored source. Never import or invoke any subject module.
trees={name:ast.parse(text,filename=name) for name,text in
       [("driver",driver),("records",records),("inert_gate",gate)]}
old_terminal=parent_records[parent_records.index("def checked_terminal("):]
new_terminal=records[records.index("def checked_terminal("):]
need(old_terminal==new_terminal,"whole candidate/terminal checker preserved")
old_worker_tail=parent_driver[parent_driver.index("    def save_query():"):parent_driver.index("\ndef supervise(")]
new_worker_tail=driver[driver.index("    def save_query():"):driver.index("\ndef supervise(")]
need(old_worker_tail==new_worker_tail,"whole query journal, solver and candidate validation tail preserved")
old_strengthened=parent_records[parent_records.index("def check_strengthened_extension_records("):parent_records.index("\ndef audit_history(")]
new_strengthened=records[records.index("def check_strengthened_extension_records("):records.index("\n# The fixed shape")]
need(old_strengthened.strip()==new_strengthened.strip(),"original strengthened checker preserved")
source_keys=None
for node in trees["driver"].body:
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="SOURCES" for t in node.targets):
  source_keys=[ast.literal_eval(k) for k in node.value.keys]
need(source_keys is not None and len(source_keys)==len(set(source_keys)),"unique exact source keys")
parent_driver_tree=ast.parse(parent_driver,filename="accepted_parent_driver")
def node_body(text,tree,name):
 node=next(n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name==name)
 return ast.get_source_segment(text,node)
# Existing independent metadata/closure helpers stay byte-exact.
unchanged=[]
for name in ("now","checked_bytes","load_pinned","add_global_safety"):
 need(node_body(parent_driver,parent_driver_tree,name)==node_body(driver,trees["driver"],name),"unchanged helper "+name);unchanged.append(name)
checks={
 "all_374_inherited_source_files_exact":True,
 "parent_driver_sha256":digest(parent_driver.encode()),
 "parent_records_sha256":digest(parent_records.encode()),
 "driver_exact_forward_inverse":True,"driver_edit_operations":len(driver_edits),"driver_replacements":sum(e["count"] for e in driver_edits),
 "records_exact_forward_inverse":True,"records_edit_operations":len(record_edits),"records_replacements":sum(e["count"] for e in record_edits),
 "candidate_and_terminal_body_unchanged":True,"query_solver_candidate_tail_unchanged":True,
 "old_strengthened_checker_unchanged":True,"unchanged_driver_helpers":unchanged,
 "old_prefix_binding_and_all_existing_gate_files_unchanged":True,
 "image_call_full_closure_keyword":True,
 "image_Lean_verification_bound":False,"subject_module_imports":0,"adapter_emissions":0,
 "old_control_calls":0,"Lean_calls":0,"solver_calls":0,"native_queries":0,
 "new_source_AST_parses":3,"parent_source_AST_parses":1,
 "original_6805_refinements_and_213_exclusions_retained":True
}
write("derivation/exact_source_derivation.json",encode({"schema":"p196-transition-image-native-exact-source-derivation-v1",
 "parent_source":PARENT_COMMIT,"parent_tree":PARENT_TREE,
 "driver":{"before_sha256":digest(parent_driver.encode()),"after_sha256":driver_sha,"edits":driver_edits},
 "records":{"before_sha256":digest(parent_records.encode()),"after_sha256":records_sha,"edits":record_edits},
 "unchanged_adapter":{"sha256":ADAPTER_SHA,"copied_exactly":True},"inert_gate_is_new_source":True,"checks":checks}))
write("source_preparation_readback.json",encode({"status":"PASS_SOURCE_DERIVATION_ONLY_PENDING_INDEPENDENT_REVIEW",**checks}))

source_rows=[]
for p in sorted((DEST/"source").rglob("*")):
 if p.is_file():source_rows.append(info(p.read_bytes(),p.relative_to(DEST/"source").as_posix()))
old_paths={r["path"] for r in manifest["files"]}
need(not old_paths.intersection(r["path"] for r in source_rows),"no inherited path replaced")
source_index={"schema":"p196-transition-image-source-overlay-inventory-v1",
 "status":"SOURCE_ONLY_UNBOUND_IMAGE_PROOF","inherited_commit":PARENT_COMMIT,"inherited_tree":PARENT_TREE,
 "inherited_prefix":"reproduction/actual196_direct36_strengthened_profile_41ada/source",
 "inherited_source_rows":manifest["files"],"overlay_source_rows":source_rows,
 "inherited_files":374,"new_source_overlay_files":len(source_rows),
 "combined_known_source_files":374+len(source_rows),
 "actual_image_proof_files":None,"actual_final_source_file_count":None,
 "complete_active_native_packet":False}
write("source_inventory.json",encode(source_index))
plan={
 "schema":"p196-direct36-transition-image-source-preparation-plan-v1",
 "status":"UNBOUND_PENDING_ACTUAL_IMAGE_1_4_ACCEPTANCE_AND_NATIVE_EXECUTION_REVIEW",
 "required_workspace_root":str(ROOT),"states":36,"native_source":"dfa196_search/run_actual196_direct36_transition_image.py",
 "driver_sha256":driver_sha,"records_sha256":records_sha,"gate_sha256":gate_sha,"binding_sha256":binding_sha,
 "adapter_sha256":ADAPTER_SHA,"theorem_source_sha256":THEOREM_SHA,
 "parent_native":{"source_commit":PARENT_COMMIT,"tree":PARENT_TREE,"run":51803257892,"job":160151142947,
 "query_sha256":"4fc8a20cfb16b3a7b3fc5d170b68ee5288c2ae4403d64d10841369fbc0aaf379",
 "clauses":25437363,"variables":638502,"outcome":"UNKNOWN_NO_VALIDATED_CANDIDATE",
 "acceptance_commit":"74c9ead7a0980085309e49338e1e34aa461b6572","rerun_allowed":False},
 "accepted_new_controls":{"source_commit":"8cec0b924f356ca7c7229aa268dd2b826d179d9c",
 "result_commit":"5a852e64e19acc637b9f0e687b706bf5b52ba0ab",
 "acceptance_commit":"be1f9be8d55bb42bacf4f0f3961f8f519ba81c37",
 "acceptance_sha256":evidence["controls_acceptance"]["sha256"],"repeat_allowed":False},
 "observed_finite_controls_delta_N36":binding["observed_finite_control_delta_N36"],
 "actual_new_native_query":{"run":None,"job":None,"source":None,"artifact":None,"clauses":None,"variables":None,"query_sha256":None,"outcome":None},
 "full_query_counts_and_hash_must_be_measured_once":True,
 "retained_constraints":{"completed_refinements":6805,"prefix_exclusions":213,"all_original_seed_closure_finish_safety_rows":True,
 "all_original_proof_and_control_records":True,"original_candidate_checker_body":True,"native_state_reused":False},
 "actual_image_Lean_verification":None,"actual_image_runtime_guard":None,"actual_native_execution_review":None,
 "no_source_preparation_enablement":True,
 "resources":{"memory_mib":6144,"total_seconds":1800,"solve_seconds":1500,"storage_reserve_mib":512},
 "existing_operations":{"source_commit":PARENT_COMMIT,"prepare_sha256":"0859bd95cb2d80af266781b6ca992aad24f6dbdd070a79be4d84d26e68aef3f2",
 "launch_sha256":"65de79b3f086bb7a30ea795e5634f2c61e8cb2072d8298e39ab663c533685952",
 "workflow_sha256":"22e625dbd0ecab19ec0368ffe278a6b2dd1273a9d1559495d55a3dd9096f2b43",
 "future_adaptation_source_review_required":True,"original_wrappers_executed":False},
 "prospective_branch":"research/41ada-actual196-direct36-transition-image",
 "workflow_created":False,"branch_activated":False,"source_group_label_not_yet_bound":None,
 "P196":"UNRESOLVED"}
write("plan.unbound.json",encode(plan))
write("review_request.json",encode({
 "schema":"p196-transition-image-native-source-review-request-v1",
 "required_status":"PASS_DIRECT36_TRANSITION_IMAGE_INERT_SOURCE_DELTA",
 "scope":"Review only exact 10/4 source operations, inherited source guards, new image handoff and measured accounting, and unconditional pending-proof refusal. Adopt original native and numeric source/control reviews.",
 "driver_sha256":driver_sha,"records_sha256":records_sha,"gate_sha256":gate_sha,"binding_sha256":binding_sha,
 "adapter_sha256":ADAPTER_SHA,"parent_driver_sha256":checks["parent_driver_sha256"],
 "parent_records_sha256":checks["parent_records_sha256"],
 "actual_Lean_verification":None,"actual_native_counts":None,"no_target_execution_requested":True,
 "required_findings":["all old gates and prefix source unchanged","same full closure_record keyword","all candidate validation preserved","new IDs only from reviewed adapter","strict original limits retained","image gate remains unbound","no prospective final query hash/count asserted as observed"]}))
write("README.md",'''# Transition-image N36 source preparation

The accepted original strengthened query remains UNKNOWN and is never repeated.
This source overlay appends only the reviewed image adapter after its exact
four-family boundary. All 374 inherited source entries remain byte-identical.

The accepted new-family finite controls measured 380,412 added clauses,
831,420 literal occurrences and 684 fresh image variables at N36. These are
finite-control observations. This preparation contains no new native query,
query hash or final full-query counts. A future distinct native run must measure
its own complete stream once.

The original strengthened checker is unchanged and checks the observed boundary
before image emission. A new checker compares the measured image delta with the
accepted control shape. The original candidate/terminal body and entire native
query/solver/candidate-validation tail are unchanged. The full closure record is
passed through the explicit keyword argument.

The image guard is unconditionally inert. Its actual four-endpoint Lean evidence,
actual runtime guard and final native execution review remain null. Populating
JSON alone cannot enable this source. The later actual-evidence guard and exact
operations derivative require review before Root may activate a distinct query.

Original runtime limits are retained: 6 GiB memory, 1800 s total, 1500 s one solve,
and 512 MiB storage reserve. No active workflow or branch was created. Source
preparation imported or invoked no adapter, old guard, control, solver or proof.
''')
files=[info(p.read_bytes(),p.relative_to(DEST).as_posix()) for p in sorted(DEST.rglob("*")) if p.is_file()]
write("source_manifest.json",encode({"schema":"p196-transition-image-native-source-packet-v1","status":"SOURCE_ONLY_UNBOUND","files":files,"file_count":len(files),"actual_Lean_verification":None,"native_queries":0}))
print(json.dumps({"directory":str(DEST),"driver":info(driver.encode()),"records":info(records.encode()),"gate":info(gate.encode()),"binding":info(binding_raw),"files_including_manifest":len(files)+1,"overlay_source_files":len(source_rows),"inherited_source_files":374,"driver_operations":len(driver_edits),"driver_substitutions":sum(e["count"] for e in driver_edits),"record_operations":len(record_edits),"record_substitutions":sum(e["count"] for e in record_edits),"actual_Lean_verification":None,"all_exact_inverse":True,"subject_calls":0}))
