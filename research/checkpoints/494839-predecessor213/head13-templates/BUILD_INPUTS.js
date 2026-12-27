function buildHead13Inputs(load,store,H) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const rec=k=>load(k), prior=rec("head13/baseline_inputs_actual"), base=prior.value;
  const c=rec("head13/restoration_contract").value,r=rec("head13/restoration").value;
  const cfg=clone(base),aliases=rec("head13/metadata_aliases").value;
  Object.assign(cfg,{
    schema:"p196-head25-thirteen-cover-two-source-verification-inputs-v1",ready:false,
    source_checkpoint:c.source_checkpoint,branch:c.branch,workflow:c.workflow,
    source_stage_commit:null,source_stage_tree:null,
    controller:rec("head13/controller").pin,tests:null,restoration:rec("head13/restoration").pin,
    restoration_review:null,restoration_comparison:null,controller_review:null,controller_comparison:null,
    scope:clone(r.scope),required_synthetic_tests:37,
    author_comparison:rec("head13/controller_comparison").pin,fixture_author:null,fixture_inverse:null,
    restoration_author:rec("head13/metadata_handoff").pin,
    source_controller_inverses:[rec("head13/controller_inverse").pin,rec("head13/official_helper_inverse").pin],
    subject_history:rec("head13/subject_history").pin,
    forward_official_originals_api:rec("head13/forward_api").pin,
    original_intake_parser:rec("head13/parser").pin
  });
  cfg.evidence.artifact_name=base.evidence.artifact_name.replace("code1-head-core","head25-thirteen-cover-two");
  cfg.qualification={
    statement:"Exactly two reviewed new Head25 thirteen-cover sources are scheduled against57 retained originals. Selected Native33 successes are exactly2 and the released same-object official Forward is exactly1; complete historical outcomes and all original qualifications are retained. No successful supplier source is recompiled.",
    official_forward_original:"Released official producer for exactly the historical source and raw object; original qualified diagnostic descriptor remains unchanged in history. Compressed and raw identity checks are mandatory before installation.",
    native33_raw_verification:"REQUIRED_BEFORE_INSTALL_FOR_SELECTED_TWO_ORIGINALS",
    forward_official_raw_verification:"REQUIRED_BEFORE_INSTALL_FOR_SELECTED_ONE_ORIGINAL",
    GuardedForward:"QUALIFIED_LOCAL_PASS",
    PrefixTreeMembership:"QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
    native195_raw_adoption:false,
    source_checkpoint:"CP209 is BASE_ONLY; both current sources and all runtime metadata are staged with exact pins.",
    observed_failure_repair_invocations:0,current_source_first_invocations:2,qualification_gap_reverifications:0,
    canonical_acceptance:false,ledger_adoption:false
  };
  cfg.source_packet={
    source_import_print_readiness:pin(c.source_projection),runtime_contract:rec("head13/restoration_contract").pin,
    current_sources:r.subjects.map(s=>({module:s.module,source:pin(s.source),axiom_commands:clone(s.axiom_commands)})),
    closed_source_review:pin(c.source_review),source_peer_handoff:pin(c.source_peer_handoff),
    closed_source_API:pin(c.closed_source_API),scope:"EXACT_TWO_HEAD25_THIRTEEN_COVER_SOURCES",
    review_scope:"Reuse the closed source, declaration, import and printed-axiom API peer. No source mathematics or finite predicate is reexecuted during preparation.",
    metadata_author:rec("head13/metadata_handoff").pin,controller_author:rec("head13/controller_handoff").pin,
    independent_control_handoff:null,fixture_independent_review:null,fixture_independent_comparison:null
  };
  Object.assign(cfg.import_layout_verification,{
    retained_read_only_original_links:57,new_output_links:2,synthetic_fixture_requirement:37,
    current_fixture_execution:"NOT_INVOKED_HOSTED_AST_AND_37_CASE_GATE_REQUIRED"
  });
  cfg.historical_authentication_basis.path=c.owned_prefix+"/gate/OFFICIAL_AUTHENTICATION_BASIS.json";
  cfg.baseline_provenance={
    schema:"p196-head25-thirteen-cover-two-complete-baseline-provenance-v1",
    actual_commit:prior.commit,
    inputs:prior.pin,workflow:rec("head13/baseline_workflow_actual").pin,
    controller:rec("head13/baseline_controller").pin,fixture:rec("head13/baseline_fixture").pin,
    restoration:rec("head13/core1_restoration").pin,
    previous_source_packet:clone(base.source_packet),
    previous_setup_failure_history:clone(base.setup_failure_history),
    whole_prior_provenance:clone(base.baseline_provenance),
    qualification:"The complete corrected Core1 baseline and its original zero-subject setup failure are retained as history; no previous Head13 invocation is inferred."
  };
  delete cfg.setup_failure_history;
  cfg.author_validation={
    status:"SOURCE_STATIC_BINDINGS_COMPLETE_CURRENT_FIXTURE_AND_INDEPENDENT_CONTROL_PEERS_PENDING",
    current_fixture_invocations:0,current_native_invocations:0,hosted_ast_required:true,
    hosted_37_case_gate_required:true,
    raw_native33_install_verification:"MANDATORY_FOR_SELECTED2_IN_REVIEWED_CONTROLLER_BEFORE_SUBJECT",
    raw_forward_official_install_verification:"MANDATORY_FOR_SELECTED1_IN_REVIEWED_CONTROLLER_BEFORE_SUBJECT",
    fixture_author:null,source_control_peer:null,metadata_peer:null,fixture_peer:null,
    pending:["current37_fixture_source_and_independent_peer","current_control_metadata_peer",
      "exact_immutable_candidate_release","hosted_AST_and_all37_cases","selected2_Native33_raw_identity_gate",
      "selected1_official_Forward_raw_identity_gate"]
  };
  cfg.staged_metadata_bindings=Object.fromEntries(Object.entries(aliases).filter(([name])=>
    name!=="RESTORATION.json"&&name!=="OFFICIAL_AUTHENTICATION_BASIS.json").map(([name,p])=>[name,pin(p)]));
  if(Object.keys(cfg.staged_metadata_bindings).length!==20)throw Error("Exact20 staged metadata files");
  if(JSON.stringify(cfg.recent_originals_api)!==JSON.stringify(base.recent_originals_api))throw Error("Native33 API changed");
  for(const key of ["toolchain","limits","actions","selected_official_modules","official_success_authentication_basis"])
    if(JSON.stringify(cfg[key])!==JSON.stringify(base[key]))throw Error("Inherited control changed "+key);
  if(cfg.ready!==false||cfg.source_stage_commit!==null||cfg.tests!==null)throw Error("Inert template");
  const raw=JSON.stringify(cfg,null,2)+"\n";
  const current={raw,value:cfg,pin:H.pin(raw),status:"PREPARED"};
  store("head13/inputs_template",current);
  const keys=[...new Set([...Object.keys(base),...Object.keys(cfg)])],operations=[];
  for(const key of keys) {
    const before=Object.prototype.hasOwnProperty.call(base,key),after=Object.prototype.hasOwnProperty.call(cfg,key);
    if(before===after&&JSON.stringify(base[key])===JSON.stringify(cfg[key]))continue;
    operations.push({key,had_before:before,before:before?clone(base[key]):null,had_after:after,after:after?clone(cfg[key]):null});
  }
  const forward=clone(base),backward=clone(cfg);
  for(const op of operations){if(op.had_after)forward[op.key]=clone(op.after);else delete forward[op.key];}
  for(const op of [...operations].reverse()){if(op.had_before)backward[op.key]=clone(op.before);else delete backward[op.key];}
  const ordered=(object,order)=>Object.fromEntries(order.map(key=>[key,object[key]]));
  if(JSON.stringify(ordered(forward,Object.keys(cfg)),null,2)+"\n"!==raw)throw Error("Whole INPUTS forward");
  if(JSON.stringify(ordered(backward,Object.keys(base)),null,2)+"\n"!==prior.raw)throw Error("Whole INPUTS inverse");
  const inverse={schema:"p196-head25-thirteen-cover-two-inputs-whole-inverse-v1",status:"INERT_READY_FALSE",
    baseline:prior.pin,current:current.pin,baseline_key_order:Object.keys(base),current_key_order:Object.keys(cfg),
    operations,whole_forward_exact:true,whole_inverse_exact:true,baseline_raw:prior.raw};
  const inverseRaw=JSON.stringify(inverse,null,2)+"\n";
  store("head13/inputs_template_inverse",{raw:inverseRaw,value:inverse,pin:H.pin(inverseRaw),status:"PREPARED"});
  return {inputs:current.pin,inverse:load("head13/inputs_template_inverse").pin,
    operations:operations.length,metadata_files:20,ready:cfg.ready,scope:cfg.scope};
}
