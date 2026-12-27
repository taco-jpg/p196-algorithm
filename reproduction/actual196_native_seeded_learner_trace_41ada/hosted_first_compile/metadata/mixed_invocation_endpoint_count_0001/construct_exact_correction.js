function correctMixedOfficialInvocationCount(B,H,Inputs) {
 const S=JSON.parse(JSON.stringify(B)),clone=x=>JSON.parse(JSON.stringify(x)),need=(v,m)=>{if(!v)throw Error(m);};
 const tag="mixed_invocation_endpoint_count_0001",hist="history/"+tag+"/before/",out="metadata/"+tag+"/";
 const checks=[],changes=[];
 const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const raw=p=>S.bodies[S.mapping[p].git_blob];
 const put=(path,text)=>{
  const p=H.pin(text),old=S.mapping[path];
  if(old&&old.git_blob!==p.git_blob){need(!S.mapping[hist+path]||S.mapping[hist+path].git_blob===old.git_blob,"Preserved predecessor body");S.mapping[hist+path]={...old,path:hist+path};}
  S.bodies[p.git_blob]=text;S.mapping[path]={path,mode:"100644",...p};if(!old||old.git_blob!==p.git_blob)changes.push({path,before:old||null,after:S.mapping[path]});return S.mapping[path];
 };
 const json=(p,v)=>put(p,JSON.stringify(v,null,2)+"\n");
 const check=(id,value,evidence)=>{const row={id,pass:!!value,evidence};checks.push(row);need(value,id);return row;};
 const finding=JSON.parse(Inputs.finding_raw),findingPin=H.pin(Inputs.finding_raw);
 need(findingPin.git_blob==="476e3fc6540f9ade705d97956b70ec7d1e689686"&&finding.subject_commit===Inputs.baseline_commit,"Exact peer finding");
 put(out+"independent_finding.json",Inputs.finding_raw);
 put(out+"construct_exact_correction.js",Inputs.constructor_source);
 const derivative=(path,from,to,id)=>{
  const before=raw(path),beforePin=S.mapping[path],positions=[];
  let cursor=0,k;while((k=before.indexOf(from,cursor))!==-1){positions.push(k);cursor=k+from.length;}
  need(positions.length===1,"Exactly one required literal "+path);
  const pos=positions[0],after=before.slice(0,pos)+to+before.slice(pos+from.length),afterPin=put(path,after);
  const inverse=after.slice(0,pos)+from+after.slice(pos+to.length);
  check(id,inverse===before&&after!==before,{before:beforePin,after:afterPin,position:pos,from,to});
  const d=json(out+path.replaceAll("/","__")+".derivation.json",{
   schema:"p196-exact-one-literal-forward-inverse-source-delta-v1",path,baseline_commit:Inputs.baseline_commit,
   before:beforePin,after:afterPin,operations:[{position:pos,from,to,count:1}],forward_exact:true,inverse_exact:true,
   source_program_invocations:0,prior_checks_replayed:0});
  return{path,before:beforePin,after:afterPin,derivation:d};
 };
 const wrapperDerivation=derivative("official/run_same_object.py","fresh_endpoint_audits=2","fresh_endpoint_audits=3","new_official_invocation_endpoint_count_literal_and_inverse");
 S.wrapper_pin=S.mapping["official/run_same_object.py"];
 const plan=JSON.parse(raw("plan.json"));need(plan.official_wrapper_sha256===B.wrapper_pin.sha256,"Only current wrapper dependency changes");
 plan.official_wrapper_sha256=S.wrapper_pin.sha256;S.plan_pin=json("plan.json",plan);S.current_plan=plan;
 const coordinatorDerivation=derivative("run_first_compile.py","PLAN_SHA = '"+B.plan_pin.sha256+"'","PLAN_SHA = '"+S.plan_pin.sha256+"'","new_current_plan_literal_and_inverse");
 S.coordinator_pin=S.mapping["run_first_compile.py"];
 const changedDigests={plan_sha256:S.plan_pin.sha256,coordinator_sha256:S.coordinator_pin.sha256,official_wrapper_sha256:S.wrapper_pin.sha256};
 const dispatch=JSON.parse(raw("activation_dispatch_contract.json"));
 Object.assign(dispatch.digest_bindings,changedDigests);S.dispatch_bindings=clone(dispatch.digest_bindings);
 S.dispatch_contract_pin=json("activation_dispatch_contract.json",dispatch);
 const coverage=JSON.parse(raw("metadata/mixed_seeded_current_consumer_path_coverage.json"));
 const changedPathPins={"plan.json":S.plan_pin,"official/run_same_object.py":S.wrapper_pin,"run_first_compile.py":S.coordinator_pin};
 for(const row of coverage.rows)if(changedPathPins[row.path]&&row.status==="CURRENT_PACKAGE_FILE")row.identity=pin(changedPathPins[row.path]);
 coverage.current_correction={id:tag,baseline_commit:Inputs.baseline_commit,prior_rows_replayed:false,source_program_calls:0};
 S.consumer_path_coverage_pin=json("metadata/mixed_seeded_current_consumer_path_coverage.json",coverage);
 const fields=JSON.parse(raw("metadata/mixed_seeded_current_plan_consumer_fields.json"));
 fields.plan=S.plan_pin;fields.programs=fields.programs.map(p=>S.mapping[p.path]||p);
 for(const row of fields.fields)if(row.field==="official_wrapper_sha256")row.value=S.wrapper_pin.sha256;
 Object.assign(fields.dispatch_bindings,changedDigests);
 for(const row of fields.path_bindings)if(row.field==="official_wrapper_sha256"){row.pin=S.wrapper_pin;row.pass=row.pin.sha256===fields.dispatch_bindings[row.field];}
 fields.current_correction={id:tag,baseline_commit:Inputs.baseline_commit,prior_predicates_replayed:false};
 S.plan_consumer_fields_pin=json("metadata/mixed_seeded_current_plan_consumer_fields.json",fields);
 const changedCoverageRows=coverage.rows.filter(r=>changedPathPins[r.path]&&r.status==="CURRENT_PACKAGE_FILE");
 check("new_only_changed_current_consumers_agree",
  changedCoverageRows.every(r=>JSON.stringify(r.identity)===JSON.stringify(pin(changedPathPins[r.path])))&&
  Object.entries(changedDigests).every(([k,v])=>dispatch.digest_bindings[k]===v&&fields.dispatch_bindings[k]===v)&&
  fields.plan.git_blob===S.plan_pin.git_blob&&fields.fields.find(r=>r.field==="official_wrapper_sha256")?.value===S.wrapper_pin.sha256&&
  fields.path_bindings.find(r=>r.field==="official_wrapper_sha256")?.pin.git_blob===S.wrapper_pin.git_blob&&
  plan.endpoint_count===3&&plan.planned_fresh_endpoint_count===3&&
  S.mapping["compile_source/NativeSeededLearnerTrace.lean.txt"].git_blob===B.source_pin.git_blob,
  {changed_digests:changedDigests,changed_path_rows:changedCoverageRows.length,source_unchanged:B.source_pin,
   decoder_source_unchanged:B.mapping["owned_decoder/decode_owned_original.js"],prior_author_checks_replayed:0});
 const baselineDerivations=S.mapping["metadata/mixed_seeded_constructor/program_derivation_inventory.json"];
 S.current_derivation_pin=json("metadata/mixed_seeded_constructor/program_derivation_inventory.json",{
  schema:"p196-current-mixed-source-derivation-inventory-correction-v1",
  historical_baseline:{commit:Inputs.baseline_commit,record:baselineDerivations,adopted_unreplayed:true},
  current_correction:tag,current_source_derivations:[wrapperDerivation,coordinatorDerivation],
  independent_finding:S.mapping[out+"independent_finding.json"],source_program_calls:0,prior_checks_replayed:0});
 const baselineChecks=S.mapping["metadata/mixed_seeded_constructor/current_comparisons.json"];
 S.current_checks_pin=json("metadata/mixed_seeded_constructor/current_comparisons.json",{
  schema:"p196-current-mixed-invocation-count-correction-comparisons-v1",status:"THREE_NEW_CURRENT_DELTA_COMPARISONS_PASS",
  baseline:{commit:Inputs.baseline_commit,record:baselineChecks,retained_pass_records:34,checks_replayed:0,
   uncovered_source_metadata_finding:pin(findingPin)},
  checks,new_current_checks:checks.length,failures:checks.filter(r=>!r.pass).length,
  correction_scope:"One emitted receipt literal plus exactly dependent current source pins and metadata.",
  subject_program_calls:0,decoder_calls:0,compiler_calls:0,old_validator_calls:0,original_calls:0});
 const correction=json(out+"correction_contract.json",{
  schema:"p196-current-mixed-official-invocation-count-correction-v1",baseline_commit:Inputs.baseline_commit,
  baseline_readback:Inputs.parent_commit,independent_finding:S.mapping[out+"independent_finding.json"],
  current_changed_programs:[wrapperDerivation,coordinatorDerivation],current_changed_digests:changedDigests,
  target_Lean_source_unchanged:pin(B.source_pin),all_42_imported_pairs_unchanged:true,endpoint_order_unchanged:true,
  resource_limits_unchanged:true,decoder_and_producer_bytes_unchanged:true,prior_author_checks_replayed:0,
  runtime_failure_inferred:false,target_compiled:false,activation_performed:false,source_only:true,execution_authorized:false,P196:"UNRESOLVED"});
 for(const path of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"]){
  const old=S.mapping[path];S.mapping[hist+path]={...old,path:hist+path};
 }
 const manifest=clone(B.current_manifest);
 Object.assign(manifest,{preparation_history_parent:{commit:Inputs.parent_commit,tree:Inputs.parent_tree},
  source_derivations:S.current_derivation_pin,consumer_path_coverage:S.consumer_path_coverage_pin,
  current_author_checks:S.current_checks_pin,current_source_correction:correction,
  historical_baseline_manifest:{commit:Inputs.baseline_commit,record:B.manifest_pin,uncovered_peer_finding:pin(findingPin)}});
 manifest.files=Object.values(S.mapping).filter(r=>!["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(r.path))
  .sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 S.manifest_pin=json("source_manifest.json",manifest);S.current_manifest=manifest;
 const request=JSON.parse(raw("review_request.json"));
 Object.assign(request,{parent_commit:Inputs.parent_commit,parent_tree:Inputs.parent_tree,source_manifest:S.manifest_pin,plan:S.plan_pin,
  source_derivations:S.current_derivation_pin,current_consumer_path_coverage:S.consumer_path_coverage_pin,
  current_plan_consumer_fields:S.plan_consumer_fields_pin,author_current_checks:S.current_checks_pin,
  new_metadata_validation_summary:{new_current_checks:3,failures:0,retained_baseline_author_pass_records:34,baseline_checks_replayed:0,
    uncovered_peer_finding_preserved:true,source_subject_or_old_validator_invocations:0},
  current_source_correction:correction,baseline_operations:Inputs.baseline_commit,
  review_scope:[
   "Retain the unaffected current 2ee2d7e7 operations and decoder review comparisons without replay.",
   "Check the sole successful-invocation endpoint-count literal is now three, with exact forward/inverse source evidence.",
   "Check the changed wrapper, plan, coordinator plan literal, dispatch digests, consumer metadata, source manifest and both current request bindings.",
   "All 42 accepted import pairs, the 9,239-byte Lean source, three ordered endpoints, resources, decoder and producer remain byte-exact.",
   "No actual invocation or compiler failure is inferred; all actual target tuple/object fields remain null and Root activation is pending."
  ]});
 Object.assign(request.required_review_fields,changedDigests,{source_manifest_sha256:S.manifest_pin.sha256});
 S.required_review_fields=request.required_review_fields;S.review_request_pin=json("review_request.json",request);
 const decoderRequest=JSON.parse(raw("owned_decoder/review_request.json"));
 Object.assign(decoderRequest,{plan:S.plan_pin,source_manifest:S.manifest_pin,current_source_correction:correction});
 Object.assign(decoderRequest.required_current_bindings,{plan_sha256:S.plan_pin.sha256,source_manifest_sha256:S.manifest_pin.sha256});
 decoderRequest.current_operations_delta.current_invocation_count_correction={baseline_commit:Inputs.baseline_commit,decoder_and_producer_bytes_unchanged:true,prior_decoder_checks_replayed:0};
 S.decoder_review_request_pin=json("owned_decoder/review_request.json",decoderRequest);
 S.latest_correction={id:tag,contract:correction,checks,changes,baseline_commit:Inputs.baseline_commit,parent:Inputs.parent_commit,
  target_source_unchanged:true,preparation_complete:true,source_only:true,execution_authorized:false};
 return S;
}