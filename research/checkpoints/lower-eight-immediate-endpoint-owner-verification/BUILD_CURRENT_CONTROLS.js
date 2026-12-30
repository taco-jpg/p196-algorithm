function buildLower8Repair02(I,H,U) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const json=x=>JSON.stringify(x,null,2)+"\n";
 const bodyPin=b=>({body:b,pin:H.fingerprint(b)});
 const oldR=I.baseline["HOSTED_RUNNER.py"],oldW=I.baseline["WORKFLOW.yml"];
 const oldT=JSON.parse(I.baseline["ACTIVATION.TEMPLATE.json"].body);
 const oldC=JSON.parse(I.baseline["PROVIDER_CLOSURE.json"].body);
 const oldJ=JSON.parse(I.baseline["INSTALLATION.json"].body);
 const oldLine=oldR.body.match(/^TARGETS = json.loads\((.+)\)$/m);
 if(!oldLine)throw Error("One TARGETS assignment required");
 const targets=JSON.parse(JSON.parse(oldLine[1]));
 if(targets.length!==1)throw Error("One target required");
 const oldTarget=clone(targets[0]),q=targets[0];
 const source=I.source.pin,audit=I.audit.pin,peer=I.peer.pin;
 const sourceOrigin={kind:"immutable_git_commit_path",repository:I.repository,
   commit:I.source.ref,path:I.source.path,blob_sha:source.git_blob_sha1,whole_read:true};
 const peerOrigin={kind:"immutable_git_commit_path",repository:I.repository,
   commit:I.peer.ref,path:I.peer.path,blob_sha:peer.git_blob_sha1,whole_read:true};
 const reviewScope="Genuine Cap950 focused repair02 review:25 current comparisons/8 assessments, one-span definitional unfolding before the existing closed decide. All44 headers,43 other declarations,public22/22,full audit,five fixed markers and query inventory unchanged. Prior source/scalar suites were not repeated; native acceptance remains pending.";
 Object.assign(q,{
   source_pin:[source.bytes,source.sha256],source_git_sha1:source.git_blob_sha1,
   source_review_blob:peer.git_blob_sha1,source_review_publication:I.peer.ref,
   source_review_path:I.peer.path,source_review_origin:peerOrigin,source_review_scope:reviewScope,
   source_origin_publication:I.source.ref,source_origin_root:I.sourceRoot,source_origin:sourceOrigin,
   source_status:"GENUINE_DECIDABILITY_REPAIR02_SOURCE_PEER_COMPLETE_NATIVE_REQUIRED"
 });
 const newLine="TARGETS = json.loads("+JSON.stringify(JSON.stringify(targets))+")";
 const runnerGroups=[{label:"One exact Python-safe TARGETS successor",occurrences:1,old_text:oldLine[0],new_text:newLine}];
 const R=bodyPin(U.applyTextGroups(oldR.body,runnerGroups));
 const oldHash=oldTarget.source_pin[1],newHash=source.sha256;
 const workflowGroups=[
   {label:"Exact source-hash push activation path",occurrences:1,
    old_text:"      - "+I.root+"/activations/"+oldHash+".json",
    new_text:"      - "+I.root+"/activations/"+newHash+".json"},
   {label:"Exact current source-hash activation fetch",occurrences:1,
    old_text:'activation_raw=fetch(packet+"/activations/'+oldHash+'.json",262144)',
    new_text:'activation_raw=fetch(packet+"/activations/'+newHash+'.json",262144)'},
   {label:"Current downloaded runner hash",occurrences:1,
    old_text:'assert hashlib.sha256(source).hexdigest()=="'+oldR.pin.sha256+'"',
    new_text:'assert hashlib.sha256(source).hexdigest()=="'+R.pin.sha256+'"'},
   {label:"Current activation runner hash",occurrences:1,
    old_text:'assert activation["approved_runner_sha256"]=="'+oldR.pin.sha256+'"',
    new_text:'assert activation["approved_runner_sha256"]=="'+R.pin.sha256+'"'}
 ];
 const W=bodyPin(U.applyTextGroups(oldW.body,workflowGroups));
 const priorAuthority=clone(oldT.current_source_authority),authority=clone(priorAuthority);
 Object.assign(authority,{
   source,audit,source_peer:peer,source_publication:I.source.ref,peer_publication:I.peer.ref,
   source_root:I.sourceRoot,source_origin:sourceOrigin,source_review_origin:peerOrigin,
   source_reviewer:"/root/cap_continuation",source_review_scope:reviewScope,
   status:"GENUINE_DECIDABILITY_REPAIR02_SOURCE_ONLY_NATIVE_REQUIRED",
   repair_author:"/root",source_repair_delta:I.peerData.exact_delta
 });
 delete authority.repair_descriptor;
 const F=I.failureData;
 const failure={
  status:F.status,source:F.source,full_literal_audit:F.full_literal_audit,
  source_peer:F.source_peer,control_peer:F.control_peer,
  run_id:F.run_id,job_id:F.job_id,head:F.head,run_attempt:F.run_attempt,
  preparation:F.preparation,consumed_activation:I.activation.pin,consumed_claim:I.claim.pin,
  failure_record:{publication:I.failurePublication,pin:I.failure.pin},
  complete_receipt:{publication:I.failurePublication,...F.receipt},
  complete_compile_log:{publication:I.failurePublication,...F.compiler_log},
  whole_charge_seconds:F.whole_charge_seconds,
  compile_seconds_included_in_whole:F.compile_seconds_included_in_whole,
  whole_charge_already_counted_once:true,claim_permanently_consumed:true,
  refunded:false,mathematical_admission:false,accounting_added_by_this_preparation:"0",
  measured_error:F.measured_error,performance_observation:F.performance_observation
 };
 const ledger=JSON.parse(I.ledger.body);
 const ledgerObservation={
  status:"WHOLE_CURRENT_LEDGER_OBSERVATION_NOT_FRESH_AUTHORITY",
  pin:I.ledger.pin,publication:I.ledger.ref,path:I.ledger.path,
  known_lower_bound_seconds:ledger.known_lower_bound_seconds,
  all_time_exact:null,unknown_historical_remainder:ledger.unknown_historical_remainder,
  unquantified_control_attempts:clone(ledger.unquantified_control_attempts),
  operative_ledger:null,new_charge_here:"0"
 };
 const T=clone(oldT);
 T.scope_id="lower8-immediate-owner-performance-repair02";
 T.approved_runner_sha256=R.pin.sha256;
 T.approved_workflow_sha256=W.pin.sha256;
 T.current_source_authority=authority;
 T.claim_path="research/checkpoints/owner-native-verification/claims/"+source.sha256+".json";
 T.activation_path=I.root+"/activations/"+source.sha256+".json";
 T.qualification="Distinct one-span decidability repair after the fully preserved original timeout and repair01 failed closed-certificate elaboration. The same module,complete full audit,59-provider closure,strict three gates,resources,official transport and five fixed marker commands remain exact. This disabled preparation creates no source entry,grant,claim,activation,ref mutation or ledger charge.";
 T.current_target_attempt_status="DISABLED_REPAIR02_SOURCE_NOT_ENTERED_BY_AUTHOR";
 T.current_source_repair_status="GENUINE_SOURCE_ONLY_DECIDABILITY_REPAIR02_NATIVE_REQUIRED";
 T.original_timeout_control_baseline=clone(oldT.executed_control_baseline);
 T.executed_control_baseline={
  runner:oldR.pin,workflow:oldW.pin,template:I.baseline["ACTIVATION.TEMPLATE.json"].pin,
  head:F.head,run_id:F.run_id,job_id:F.job_id,run_attempt:F.run_attempt,
  status:"ACTUAL_REPAIR01_FAILED_CLOSED_CERTIFICATE_ZERO_ADMISSION",
  genuine_control_review:I.baselineControlPeer.pin,failure_preservation:I.failure.pin,
  prior_suites_repeated:0
 };
 T.historical_performance_repair01_source_authority=priorAuthority;
 T.repair01_failure_preservation=failure;
 T.latest_complete_ledger_observation=ledgerObservation;
 T.retained_current_target_whole_costs={
  original_timeout:"637.503061235",repair01_failed_closed_certificate:"38.724942445",
  known_module_attempts_total:"676.228003680",already_charged_once:true,
  compile_included_not_added:true,refunded:false,new_charge:"0"
 };
 const Tbody=bodyPin(json(T));
 const C=clone(oldC);
 C.source=source;C.source_peer=peer;C.current_source_origin=sourceOrigin;C.current_source_review_origin=peerOrigin;
 C.historical_repair01_target_bindings={source:oldC.source,source_peer:oldC.source_peer,
   source_origin:oldC.current_source_origin,source_review_origin:oldC.current_source_review_origin};
 const Cbody=bodyPin(json(C));
 const J=clone(oldJ);
 const mapping={
  [I.root+"/HOSTED_RUNNER.py"]:R.pin,
  [I.workflowPath]:W.pin,
  [I.root+"/ACTIVATION.TEMPLATE.json"]:Tbody.pin,
  [I.root+"/PROVIDER_CLOSURE.json"]:Cbody.pin,
  [I.root+"/CURRENT_SOURCE_REVIEW.json"]:peer,
  [I.root+"/source/OneEightLow111LowerEightImmediateEndpointCore.lean.txt"]:source
 };
 for(const row of J.operative_files){
  if(mapping[row.path])Object.assign(row,mapping[row.path]);
  if(row.path===I.root+"/CURRENT_SOURCE_REVIEW.json")row.origin_publication=I.peer.ref;
  if(row.path===I.root+"/source/OneEightLow111LowerEightImmediateEndpointCore.lean.txt")row.origin_publication=I.source.ref;
 }
 J.source_authority={source,audit,peer,source_publication:I.source.ref,peer_publication:I.peer.ref,
   source_origin:sourceOrigin,source_review_origin:peerOrigin,audit_origin:clone(oldJ.source_authority.audit_origin)};
 J.activation_path=T.activation_path;J.claim_path=T.claim_path;
 J.baseline_exact_delta=I.baseline["EXACT_CONTROL_DELTA.json"].pin;
 J.repair01_failure_preservation=failure;
 J.latest_complete_ledger_observation=ledgerObservation;
 J.current_executed_control_baseline=T.executed_control_baseline;
 J.current_genuine_source_peer_scope={peer,comparisons:25,assessments:8,rerun:false};
 J.native_entry_status="DISABLED_REPAIR02_NO_CURRENT_SOURCE_ENTRY_BY_AUTHOR";
 const Jbody=bodyPin(json(J));
 const metadata={
  template:U.jsonDelta(oldT,T),provider_closure:U.jsonDelta(oldC,C),installation:U.jsonDelta(oldJ,J)
 };
 const delta={
  schema:"p196-lower8-repair02-exact-disabled-control-delta-v1",
  scope:"One TARGETS assignment and four exact workflow contexts; unchanged functions and provider/runtime bytes.",
  baseline_actual:T.executed_control_baseline,current_source:source,current_source_peer:peer,
  unchanged_full_audit:audit,
  runner:{preimage:oldR.pin,current:R.pin,groups:runnerGroups},
  workflow:{preimage:oldW.pin,current:W.pin,groups:workflowGroups},
  target_changed_fields:Object.keys(q).filter(k=>JSON.stringify(q[k])!==JSON.stringify(oldTarget[k])),
  metadata
 };
 return {files:{"HOSTED_RUNNER.py":R,"WORKFLOW.yml":W,"ACTIVATION.TEMPLATE.json":Tbody,
  "PROVIDER_CLOSURE.json":Cbody,"INSTALLATION.json":Jbody,"EXACT_CONTROL_DELTA.json":bodyPin(json(delta))},
  runnerGroups,workflowGroups,metadata,oldTarget,target:q};
}
