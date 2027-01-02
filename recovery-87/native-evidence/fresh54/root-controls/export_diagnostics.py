#!/usr/bin/env python3
"""Complete bounded selected Common06 diagnostics; whole artifacts remain separately retained."""
import base64, hashlib, json, os, re, stat, sys
from pathlib import Path, PurePosixPath
ROOT=Path(sys.argv[1]).absolute()
FILE_MAX=4194304
WIRE_MAX=8388608
CHUNK=16384
MAX_FILES=128
PREFIX="PUBLIC_COMMON06_COMPLETE_DIAGNOSTICS "
def need(value,label):
    if not value:raise ValueError(label)
def strict(raw):
    def pairs(items):
        out={}
        for k,v in items:
            need(k not in out,"Duplicate diagnostic JSON key");out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)))
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def same_pin(actual,expected):
    return (type(expected) is dict and set(expected)=={"bytes","sha256","git_blob"}
            and type(expected["bytes"]) is int and expected["bytes"]>=0
            and type(expected["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",expected["sha256"]) is not None
            and type(expected["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",expected["git_blob"]) is not None
            and actual==expected)
def read_file(name):
    need(type(name) is str and name and PurePosixPath(name).as_posix()==name
         and not name.startswith("/") and not any(x in ("",".","..") for x in name.split("/")),"Exact diagnostic relative path")
    path=ROOT/name
    need(not any(p.is_symlink() for p in [path,*path.parents]),"No diagnostic symlink")
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC)
    try:
        first=os.fstat(fd)
        need(stat.S_ISREG(first.st_mode) and first.st_size<=FILE_MAX,"Bounded regular diagnostic file")
        chunks=[];size=0
        while True:
            block=os.read(fd,65536)
            if not block:break
            size+=len(block);need(size<=FILE_MAX,"Diagnostic file grew beyond limit");chunks.append(block)
        last=os.fstat(fd);current=path.lstat()
        fields=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
        need(fields(first)==fields(last)==fields(current) and size==first.st_size,"Stable whole diagnostic file")
        return b"".join(chunks)
    finally:os.close(fd)
need(ROOT.is_dir() and not any(p.is_symlink() for p in [ROOT,*ROOT.parents]),"Ordinary existing evidence root")
required=["execution.json","antecedent-cases.json","width-one-cases.json","owned-cases.json","controls-before.json"]
optional=["driver-error.txt","source-before.json","source-after.json","common06-native-proof.json","public-types-and-axioms.json","fresh-replay-ledger.json","runtime-preparation.json","native-call-index.json","official-replay-phases.json"]
selected=required+optional
missing=[];records={};execution=None
try:
    records["execution.json"]=read_file("execution.json");execution=strict(records["execution.json"])
    need(type(execution) is dict,"Typed execution report")
except FileNotFoundError:missing.append("execution.json")
if execution is not None:
    phases=execution.get("phases",[])
    has_bundle="complete_official_replay_phase_bundle" in execution
    if has_bundle:required.append("official-replay-phases.json")
    need(type(phases) is list and len(phases)<=4096,"Finite original phase list")
    for i,row in enumerate(phases):
        need(type(row) is dict and type(row.get("name")) is str and type(row.get("receipt")) is str,"Typed phase row")
        if row["name"] in ("antecedent-cases","width-one-cases","owned-cases","fresh-54-build","public-types-00","public-types-01") or (row["name"].startswith("fresh-replay-") and not has_bundle) or row.get("status")!="PASSED" or i==len(phases)-1:
            receipt=row["receipt"]
            need(re.fullmatch(r"phases/[0-9]{3,6}-[A-Za-z0-9-]+/receipt\.json",receipt),"Exact selected phase receipt")
            parent=receipt.rsplit("/",1)[0];required.extend([receipt,parent+"/stdout.log",parent+"/stderr.log"])
selected=list(dict.fromkeys(required+optional))
need(len(selected)<=MAX_FILES,"Finite selected diagnostic files")
for name in selected:
    if name in records or name in missing:continue
    try:
        records[name]=read_file(name)
        need(sum(len(v) for v in records.values())<=WIRE_MAX,"Complete raw diagnostics exceed the finite budget")
    except FileNotFoundError:missing.append(name)
if execution is not None:
    for row in execution.get("phases",[]):
        name=row["receipt"]
        if name not in records:continue
        need(same_pin(pin(records[name]),row["identity"]),"Original execution/phase whole identity")
        receipt=strict(records[name]);parent=name.rsplit("/",1)[0]
        for stream in ("stdout","stderr"):
            target=parent+"/"+stream+".log"
            if target in records:
                expected={k:receipt["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
                need(same_pin(pin(records[target]),expected),"Original phase/stream whole identity")
    if "owned-cases.json" in records and "owned_cases" in execution:
        need(same_pin(pin(records["owned-cases.json"]),execution["owned_cases"]),"Original execution/cases identity")
    if "width-one-cases.json" in records and "width_one_cases" in execution:
        need(same_pin(pin(records["width-one-cases.json"]),execution["width_one_cases"]),"Literal WidthOne cases identity")
    if "antecedent-cases.json" in records and "antecedent_cases" in execution:
        need(same_pin(pin(records["antecedent-cases.json"]),execution["antecedent_cases"]),"Literal antecedent cases identity")
EXPECTED_METHODS=["test01_complete_exact_54_module_selection","test02_missing_transitive_supplier_is_refused","test03_changed_import_or_extra_module_is_refused","test04_all54_fresh_objects_and_replays_are_required","test05_duplicate_or_missing_compilation_is_refused","test06_compiler_source_change_is_refused","test07_wrong_compiler_or_checker_is_refused","test08_missing_or_duplicate_replay_is_refused","test09_changed_object_or_trace_is_refused","test10_missing_trace_is_refused","test11_failed_or_truncated_native_call_is_refused","test12_exact_external_binding_shape","test13_actual_source_or_parent_drift_is_refused","test14_boolean_counter_or_run_number_is_refused","test15_historical_credit_or_restore_is_refused","test16_ci_parent_order_and_branch_are_exact","test17_exact_source_transition_and_extra_change_refusal","test18_complete_public_headers_and_two_insertions_are_literal","test19_all23_exact_full_type_and_axiom_queries","test20_current_source_files_and_imports","test21_real_source_mutation_is_refused","test22_real_extra_project_source_is_refused","test23_real_preexisting_object_and_ledger_are_refused","test24_real_complete_phase_streams_and_mutation","test25_original_resource_and_object_limits","test26_real_source_symlink_is_refused","test27_original_public_axiom_domain","test28_complete_selected_before_after_measurement","test29_real_lossless_complete54_replay_bundle","test30_replay_bundle_missing_duplicate_order_and_stream_refusal","test31_replay_bundle_path_size_and_failed_phase_refusal","test32_real_exporter_full_bundle_and_inner_corruption_refusal"]
WIDTH_ONE_METHODS=["test01_complete_exact_five_module_selection","test02_missing_transitive_supplier_is_refused","test03_changed_import_or_extra_module_is_refused","test04_five_fresh_objects_and_replays_are_required","test05_duplicate_or_missing_compilation_is_refused","test06_compiler_source_change_is_refused","test07_wrong_compiler_or_checker_is_refused","test08_missing_or_duplicate_replay_is_refused","test09_changed_object_or_trace_is_refused","test10_missing_trace_is_refused","test11_failed_or_truncated_native_call_is_refused","test12_exact_external_binding_shape","test13_actual_source_or_parent_drift_is_refused","test14_boolean_counter_or_run_number_is_refused","test15_historical_credit_or_restore_is_refused","test16_ci_parent_order_and_branch_are_exact","test17_exact_source_transition_and_extra_change_refusal","test18_complete_public_headers_and_token_are_literal","test19_six_exact_full_type_and_axiom_queries","test20_current_source_files_and_imports","test21_real_source_mutation_is_refused","test22_real_extra_project_source_is_refused","test23_real_preexisting_object_and_ledger_are_refused","test24_real_complete_phase_streams_and_mutation","test25_original_resource_and_object_limits","test26_real_source_symlink_is_refused","test27_original_public_axiom_domain","test28_complete_selected_before_after_measurement"]
ANTECEDENT_METHODS=["test01_complete_literal_profile","test02_duplicate_source_owner","test03_missing_transitive_supplier","test04_dependency_order_is_exact","test05_four_key_physical_tuple","test06_duplicate_public_declaration","test07_registry_endpoint_coverage","test08_exact_root_binding_shape","test09_missing_actual_authority_is_refused","test10_boolean_file_count_is_refused","test11_wrong_native_tree_is_refused","test12_complete_native_tree_parser","test13_symlink_native_input_is_refused","test14_path_traversal_is_refused","test15_complete_additive_native_transition","test16_changed_old_native_leaf_is_refused","test17_extra_native_input_is_refused","test18_exact_transitive_graph","test19_unknown_import_is_refused","test20_old_module_importing_new_source_is_refused","test21_changed_verifier_requires_fresh_all5","test22_exact_one_compile_per_closure_module","test23_changed_replay_object_is_refused","test24_literal_type_queries_and_owned_runtime_children","test25_exact_official_external_module_domain","test26_all_resource_and_object_bounds_remain_exact","test27_no_prior_compilation_or_replay_authority","test28_exact_provider_parents_run_number_and_attempt","test29_exact_source_projection_and_leaf_count","test30_duplicate_existing_dependency_cannot_replace_another","test31_endpoint_owner_matches_exact_public_source","test32_compilation_binds_current_source_and_native_identity","test33_no_dependency_replay_is_inherited_or_duplicated","test34_current_dependency_import_or_source_change_is_refused","test35_five_old_audit_files_are_literal_input_only","test36_all_current_registry_audits_and_replays_must_finish"]
case_domain=None
if "owned-cases.json" in records:
    cases=strict(records["owned-cases.json"])
    case_domain=(type(cases) is dict and cases.get("schema")=="p196.common06.owned-cases.v1"
                 and cases.get("methods")==EXPECTED_METHODS and type(cases.get("expected")) is int
                 and cases["expected"]==32)
antecedent_domain=None
if "antecedent-cases.json" in records:
    prior=strict(records["antecedent-cases.json"])
    antecedent_domain=(type(prior) is dict and prior.get("schema")=="p196.public-moving-cuts-periodic-forcing.owned-cases.v1"
                       and prior.get("methods")==ANTECEDENT_METHODS and type(prior.get("expected")) is int
                       and prior["expected"]==36)
width_one_domain=None
if "width-one-cases.json" in records:
    prior_width=strict(records["width-one-cases.json"])
    width_one_domain=(type(prior_width) is dict and prior_width.get("schema")=="p196.width-one.owned-cases.v1"
                      and prior_width.get("methods")==WIDTH_ONE_METHODS
                      and type(prior_width.get("expected")) is int and prior_width["expected"]==28)
bundle_domain=None
EXPECTED_TOPOLOGICAL=["P196.DigitCarry.Flux.MovingCorridorFlux.Core","P196.DigitCarry.AffineLengths.RunDefs","P196.DigitCarry.AffineLengths.AffineArithmetic","P196.Periodic.AffineReturns.AffineRuns.Sums","P196.Periodic.Bulk.BulkLinearCharges.Congruence","P196.DigitCarry.Flux.CentreBoundaryFlux.Algebra","P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base","P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Template","P196.Bands.Lattice.Band","P196.Bands.Lattice.Digits","P196.Bands.Lattice.Pairs","P196.DigitCarry.Flux.MovingCorridorFlux.Physical","P196.DigitCarry.Flux.CentreBoundaryFlux.Physical","P196.Foundations.LychrelDigitSums","P196.Bands.MaximalRuns.RunAncestry","P196.Bands.EighteenRuns.PopulationRenewal.AncestryExtinction","P196.DigitCarry.Centres.LowCenters.Step","P196.DigitCarry.Centres.LowCenters.CentralAncestry","P196.DigitCarry.Centres.LowCenters.Recurrence","P196.DigitCarry.Centres.LowCenters.Quantitative","P196.DigitCarry.Centres.CompanionRuns.Centered","P196.DigitCarry.Centres.CompanionRuns.Local","P196.Nondecimal.GeneralBase.NumericSemantics.BaseDigits","P196.DigitCarry.Centres.PureProfiles.Actual","P196.Periodic.Bulk.BulkArithmetic.Scalar","P196.Periodic.Bulk.BulkArithmetic.Local","P196.Bands.SaturatedEightCycle.TemplateStep","P196.DigitCarry.Centres.ThreeRun.Normalize","P196.DigitCarry.RunDynamics.RunRewrite.Local","P196.DigitCarry.RunDynamics.BandBudgets.Runs","P196.DigitCarry.RunDynamics.BandBudgets.Reset","P196.DigitCarry.Centres.CompanionRuns.NoOverflow","P196.DigitCarry.Centres.CompanionRuns.Overflow","P196.DigitCarry.Centres.CompanionRuns.Balance","P196.Bands.Complementary.LocalPhaseArithmetic.BulkPhase","P196.DigitCarry.RunDynamics.BandBudgets.Cores","P196.Periodic.AffineReturns.AffineRuns.Numeric","P196.Periodic.AffineReturns.AffineRuns.Conservation","P196.Periodic.AffineReturns.AffineRuns.Permutation","P196.Periodic.AffineReturns.AffineDynamics.Finite","P196.Periodic.AffineReturns.PermutationReturns.FiniteOrder","P196.Periodic.Bulk.BulkArithmetic.Modular","P196.Periodic.Bulk.BulkArithmetic.Recurrence","P196.Periodic.Bulk.BulkArithmetic.Orders","P196.Periodic.Bulk.BulkArithmetic.Existence","P196.DigitCarry.Centres.PureProfiles.Refolding","P196.DigitCarry.Centres.PureProfiles.Pattern","P196.DigitCarry.Centres.PureProfiles.Necessity","P196.DigitCarry.Centres.PureProfiles.Classification","P196.DigitCarry.Centres.PureProfiles.Escape","P196.Periodic.Bulk.BulkArithmetic.Ordinary","P196.Periodic.Bulk.BulkArithmetic.Examples","P196.DigitCarry.RunDynamics.BandBudgets.Returns","P196.DigitCarry.RunDynamics.BandBudgets.EvenBase"]
if "official-replay-phases.json" in records:
    raw=records["official-replay-phases.json"]
    need(execution is not None and same_pin(pin(raw),execution.get("complete_official_replay_phase_bundle")),
         "Whole execution/replay-bundle identity")
    bundle=strict(raw)
    need(type(bundle) is dict and set(bundle)=={"schema","modules","phases","files","file_count",
         "whole_original_bytes","encoding","original_file_cap","native_acceptance"},
         "Exact complete replay-bundle field domain")
    need(bundle["schema"]=="p196.common06.complete-replay-phase-bundle.v1"
         and bundle["modules"]==EXPECTED_TOPOLOGICAL and len(EXPECTED_TOPOLOGICAL)==54
         and type(bundle["file_count"]) is int and bundle["file_count"]==162
         and type(bundle["whole_original_bytes"]) is int and 0<=bundle["whole_original_bytes"]<=FILE_MAX
         and bundle["encoding"]=="base64" and type(bundle["original_file_cap"]) is int
         and bundle["original_file_cap"]==FILE_MAX and bundle["native_acceptance"] is False,
         "Exact finite54x3 replay-bundle scope")
    selected_replays=[r for r in execution["phases"] if r["name"].startswith("fresh-replay-")]
    need(bundle["phases"]==selected_replays
         and [r["name"] for r in selected_replays]==["fresh-replay-%02d"%i for i in range(54)],
         "Every original execution replay phase in exact order")
    expected_files={};total=0
    need(type(bundle["files"]) is dict and len(bundle["files"])==162,"Finite exact replay member census")
    for row in selected_replays:
        name=row["receipt"]
        need(re.fullmatch(r"phases/[0-9]{3,6}-fresh-replay-[0-9]{2}/receipt\.json",name) is not None,
             "Exact relative replay receipt path")
        expected_files[name]=row["identity"]
        record=bundle["files"].get(name)
        need(type(record) is dict and set(record)=={"identity","base64"}
             and same_pin(record["identity"],row["identity"])
             and record["identity"]["bytes"]<=FILE_MAX and type(record["base64"]) is str,
             "Bounded exact replay receipt before decoding")
        receipt_raw=base64.b64decode(record["base64"],validate=True)
        need(same_pin(pin(receipt_raw),row["identity"])
             and base64.b64encode(receipt_raw).decode("ascii")==record["base64"],"Canonical complete receipt bytes")
        receipt=strict(receipt_raw)
        need(type(receipt) is dict and receipt.get("status")=="PASSED"
             and type(receipt.get("returncode")) is int and receipt["returncode"]==0
             and receipt.get("complete_streams") is True and receipt.get("overflow") is False
             and receipt.get("interrupted_signal") is None
             and type(receipt.get("cleanup")) is dict
             and receipt["cleanup"].get("remaining")=={},"Successful whole original replay phase")
        for stream in ("stdout","stderr"):
            stream_row=receipt["streams"][stream]
            need(stream_row["path"]==stream+".log","Exact original replay stream name")
            identity={k:stream_row[k] for k in ("bytes","sha256","git_blob")}
            expected_files[name.rsplit("/",1)[0]+"/"+stream+".log"]=identity
    need(set(bundle["files"])==set(expected_files),"Exact complete replay byte-member set")
    for name,expected in expected_files.items():
        record=bundle["files"][name]
        need(type(record) is dict and set(record)=={"identity","base64"}
             and same_pin(record["identity"],expected) and expected["bytes"]<=FILE_MAX
             and type(record["base64"]) is str,"Bounded complete replay member before decoding")
        total+=expected["bytes"];need(total<=FILE_MAX,"Complete replay bytes within unchanged file bound")
        body=base64.b64decode(record["base64"],validate=True)
        need(same_pin(pin(body),expected)
             and base64.b64encode(body).decode("ascii")==record["base64"],"Lossless complete original replay member")
    need(total==bundle["whole_original_bytes"],"Exact complete replay bundle accounting")
    bundle_domain=True
elif execution is not None and "complete_official_replay_phase_bundle" in execution:
    need(False,"Promised complete replay bundle absent")

manifest={"schema":"p196.common06.complete-selected-diagnostics.v1",
          "selected_files":selected,"missing_files":missing,"required_missing":[n for n in missing if n in required],
          "files":{name:pin(raw) for name,raw in sorted(records.items())},
          "file_count":len(records),"whole_original_bytes":sum(len(v) for v in records.values()),
          "selection":"execution, literal36 and literal28 antecedents and32 separate cases, exact source/native/query proofs, lossless54x3 replay bundle and complete other selected phase streams",
          "exact32_method_domain":case_domain,"literal36_method_domain":antecedent_domain,"literal28_method_domain":width_one_domain,"complete54_replay_bundle":bundle_domain,"per_file_bound":FILE_MAX,"encoded_output_bound":WIRE_MAX,
          "native_acceptance":False,"original_endpoint_requests":0}
frames=[{"kind":"manifest","manifest":manifest}]
for name,raw in sorted(records.items()):
    parts=[raw[i:i+CHUNK] for i in range(0,len(raw),CHUNK)]
    frames.append({"kind":"file","path":name,"whole":pin(raw),"chunks":len(parts),"encoding":"base64"})
    for number,part in enumerate(parts):
        frames.append({"kind":"chunk","path":name,"index":number,"byte_offset":number*CHUNK,
                       "bytes":len(part),"base64":base64.b64encode(part).decode("ascii")})
    frames.append({"kind":"end","path":name,"whole":pin(raw),"complete":True})
frames.append({"kind":"complete","manifest_identity":pin((json.dumps(manifest,sort_keys=True,separators=(",",":"))+"\n").encode()),
               "file_count":len(records),"truncation":False,"missing_files":missing,"native_acceptance":False})
wire=[(PREFIX+json.dumps(row,sort_keys=True,separators=(",",":"),ensure_ascii=True)+"\n").encode("ascii") for row in frames]
need(sum(len(row) for row in wire)<=WIRE_MAX,"Complete selected diagnostics exceed the wire budget; original artifact remains retained")
for row in wire:sys.stdout.buffer.write(row)
sys.stdout.buffer.flush()
if manifest["required_missing"] or case_domain is not True or antecedent_domain is not True or width_one_domain is not True:sys.exit(1)
