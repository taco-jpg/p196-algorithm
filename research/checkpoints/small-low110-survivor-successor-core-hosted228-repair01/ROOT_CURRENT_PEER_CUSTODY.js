function intake228r1Controls(){
 const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const d=load("root228r1_control_descriptor"),pd=load("root228r1_control_peer_descriptor"),p=load("root228r1_current_control_review"),pc=load("root228r1_control_peer_carrier"),cf=load("root228r1_controller_files"),checks=[];
 function test(name,pass){checks.push({name,pass:!!pass});}
 function exact(name,raw,pin){const h=H.fingerprint(raw);test(name,h.bytes===pin.bytes&&h.sha256===pin.sha256&&h.git_blob_sha1===pin.git_blob_sha1);}
 exact("whole current peer carrier",load("root228r1_control_peer_carrier_raw"),pd.carrier);
 exact("whole current peer readback",load("root228r1_control_peer_readback_raw"),pd.readback);
 exact("whole genuine review main",load("root228r1_current_control_review_raw"),pd.main);
 exact("approved complete candidate descriptor",load("root228r1_control_descriptor_raw"),pd.candidate_descriptor);
 exact("approved eight-part transport index",load("root228r1_control_carrier_index_raw"),pd.candidate_transport_index);
 for(const row of pc.manifest)exact("whole peer body "+row.path,pc.files[row.path],row);
 for(const [path,pin] of [["HOSTED_RUNNER.py",p.approved_runner],["HOSTED_WORKFLOW.yml.txt",p.approved_workflow],["INPUT_BINDINGS.json",p.approved_inputs],["ACTIVATION.TEMPLATE.json",p.approved_activation_template],["CLOSED_ACCEPTED_OBJECT_MANIFEST.json",p.approved_closed_manifest],["ACCEPTED_OBJECT_IDENTITIES_51.json",p.approved_identity_map],["SOURCE_IMPORT_CLOSURE.json",p.approved_graph],["EXACT_CONTROLLER_DELTA.json",p.approved_exact_delta],["LATE_ACTUAL228_LEDGER_DELTA.json",p.approved_late_actual_delta],["TARGET_METADATA_CORRECTION.json",p.approved_target_metadata_correction]])exact("exact approved "+path,cf[path],pin);
 test("peer main equals carrier member",pc.files[pd.main.path]===load("root228r1_current_control_review_raw"));
 test("current peer distinct from adapter and repair authors",pd.reviewer==="/root/uniform_gluing"&&pd.candidate_author==="/root/cap_continuation"&&p.independence.current_adapter_authored_by_reviewer===false&&p.independence.current_proof_repair_authored_by_reviewer===false);
 test("current215 coverage and14 assessments",pd.current_comparisons===215&&pd.retained_prefix===45&&pd.new_current===170&&pd.manual_assessments===14&&pd.failed_current===0);
 test("original1228 source116 delta65 authorities reused",pd.reused_unchanged_authorities.original_control_comparisons===1228&&pd.reused_unchanged_authorities.prior_source_comparisons===116&&pd.reused_unchanged_authorities.current_source_delta_comparisons===65&&pd.reused_unchanged_authorities.suites_rerun===0);
 test("same repaired source",cf["source/OneEightLow111SmallSurvivorSuccessor.lean.txt"]===load("root228r1_source_raw"));
 test("same full17 audit",cf["source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt"]===load("root228r1_audit_raw"));
 test("same genuine65 source peer",cf["reference/source_repair_peer/INDEPENDENT_SOURCE_DELTA_REVIEW.json"]===load("root228r1_current_source_review_raw"));
 test("actual failed228 original raw log exact",cf["failure228/compile.log"]===load("root228_failed_compile_log_raw"));
 test("actual failed228 finalized public receipt exact",cf["failure228/LEAN_VERIFICATION.redacted.json"]===load("root228_failed_receipt_raw"));
 const a=JSON.parse(cf["ACTIVATION.TEMPLATE.json"]),input=JSON.parse(cf["INPUT_BINDINGS.json"]);
 test("disabled fresh228r1 authority",a.enabled===false&&a.activation_id===null&&a.approved_preparation_commit===null&&a.task===null&&a.approved_task_id===null);
 test("35provider51identity62part closure",p.current_counts.selected===35&&p.current_counts.historical===51&&p.current_counts.encoded_parts===62&&p.current_counts.raw_object_bytes===78043736);
 test("only repaired module selected",a.target_order.length===1&&a.target_order[0]==="OneEightLow111SmallSurvivorSuccessor"&&a.maximum_new_targets===1);
 test("actual failed charge once and unknown remainder retained",pd.accounting.actual_failed228_wrapper_once==="63.810028137"&&pd.accounting.exact_total===null&&pd.accounting.old70705==="INTERRUPTED_UNKNOWN"&&pd.accounting.unknown_remainder==="UNQUANTIFIED");
 test("no peer execution or source-suite rerun",["native","controller","helper_main","provider_compile","provider_replay","physical_provider_restore","source_suite","old_control_suite","author_suite","executor_probe","ref_mutation"].every(k=>p.execution[k]===0));
 test("whole142 candidate current peer coverage",pd.candidate_body_count===142&&Object.keys(cf).length===142&&pd.complete_individual_and_carrier_readback===true);
 store("root228r1_current_peer_binding_checks",checks);
 return {checks,approved:checks.every(x=>x.pass),candidate:pd.candidate_descriptor,review:pd.main,qualification:"Root custody binds exact independent current-control approval; it does not rerun original1228 controls or116/65 source reviews, and grants no native acceptance. Current797 task, operative ledger and sole fresh activation are still required."};
}
