
const checks=[],same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,pin=v=>({bytes:v.bytes,sha256:v.sha256,git_blob_sha1:v.git_blob_sha1,mode:v.mode||"100644"});
const ck=(name,v,detail=null)=>{checks.push({name,pass:!!v,detail});input.progress=checks;};
const F=input.files,I=input.index,D=input.descriptor,J=p=>JSON.parse(F[p]),X=J("INPUT_BINDINGS.json"),A=J("ACTIVATION.TEMPLATE.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),M=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=J("ACCEPTED_OBJECT_IDENTITIES_55.json"),Q=J("QUERY_INVENTORY.json"),SA=J("CURRENT_SOURCE_AUTHORITY.json"),BA=J("BASELINE_ACTUAL_CONTROL_BINDINGS.json"),AC=J("CURRENT_PREPARATION_ACCOUNTING.json"),L=J("LATE_ROOT_ACCOUNTING_OBSERVATION.json"),MD=J("EXACT_METADATA_DELTA.json"),P=J("PREPARATION_SCOPE.json"),R=J("CURRENT_CONTROL_REVIEW.REQUIRED.json");
ck("retained_early110_pass",input.early.passed===110&&input.early.failed===0);
for(const [path,key]of [["HOSTED_RUNNER.py","runner"],["HOSTED_WORKFLOW.yml.txt","workflow"],["EXACT_CONTROLLER_DELTA.json","controller_delta"]])ck("current_exact_early_body:"+path,F[path]===input.earlyBodies[key].text);
ck("complete38_current_body_count",Object.keys(F).length===38);
ck("complete627_origin_count",I.members.length===627&&new Set(I.members.map(r=>r.path)).size===627);
const rowMap=new Map(I.members.map(r=>[r.path,r]));
for(const[path,t]of Object.entries(F)){const row=rowMap.get(path);ck("whole_current_carrier_binding:"+path,!!row&&same(pin(row),fp(t)));}
for(const k of ["main","runner","workflow","inputs","activation_template","executable_delta","metadata_delta"]){const map={main:"CONTROL_PREPARATION.json",runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",inputs:"INPUT_BINDINGS.json",activation_template:"ACTIVATION.TEMPLATE.json",executable_delta:"EXACT_CONTROLLER_DELTA.json",metadata_delta:"EXACT_METADATA_DELTA.json"};ck("descriptor_pin:"+k,same(pin(D[k]),fp(F[map[k]])));}
const metadataEvidence=[];
function clone(v){return JSON.parse(JSON.stringify(v));}
function apply(v,ops,reverse){
 let root=clone(v),failures=[];
 for(const op of reverse?[...ops].reverse():ops){
  let par=root;for(const k of op.path.slice(0,-1))par=par[k];
  const key=op.path.at(-1),kind=reverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op;
  const old=reverse?op.after:op.before,changed=reverse?op.before:op.after;
  if(kind!=="add"&&!same(op.path.length?par[key]:root,old))failures.push(op.path);
  if(!op.path.length){root=clone(changed);continue;}
  if(Array.isArray(par)){if(kind==="remove")par.splice(Number(key),1);else if(kind==="add")par.splice(Number(key),0,clone(changed));else par[key]=clone(changed);}else if(kind==="remove")delete par[key];else par[key]=clone(changed);
 }
 return {value:root,failures};
}
function reorder(value,orders,reverse){
 let root=value;
 for(const o of [...orders].sort((a,b)=>b.path.length-a.path.length)){
  let par=null,node=root;for(const k of o.path){par=node;node=node[k];}
  const keys=reverse?o.before:o.after,out={};for(const k of keys)out[k]=node[k];
  if(!o.path.length)root=out;else par[o.path.at(-1)]=out;
 }
 return root;
}
for(const g of MD.groups){
 const old=input.cache[g.before.git_blob_sha1];if(!old){ck("metadata_preimage_held:"+g.path,false);continue;}
 const before=old.text,after=F[g.path];
 ck("metadata_before_pin:"+g.path,same(pin(g.before),fp(before)));
 ck("metadata_after_pin:"+g.path,same(pin(g.after),fp(after)));
 const f=apply(JSON.parse(before),g.operations,false),r=apply(JSON.parse(after),g.operations,true);
 ck("metadata_preconditions:"+g.path,f.failures.length===0&&r.failures.length===0);
 const fw=JSON.stringify(reorder(f.value,g.object_key_orders,false),null,g.indent_spaces)+(g.trailing_LF?"\n":"");
 const rv=JSON.stringify(reorder(r.value,g.object_key_orders,true),null,g.indent_spaces)+(g.trailing_LF?"\n":"");
 ck("metadata_whole_forward:"+g.path,fw===after);ck("metadata_whole_inverse:"+g.path,rv===before);
 metadataEvidence.push({path:g.path,before:fp(before),after:fp(after),operations:g.operations.length,orders:g.object_key_orders.length,forward:fw===after,inverse:rv===before});
}
ck("metadata11_771_28",MD.groups.length===11&&MD.groups.reduce((n,g)=>n+g.operations.length,0)===771&&MD.groups.reduce((n,g)=>n+g.object_key_orders.length,0)===28);
for(const[k,p]of Object.entries(X.pin_paths||{})){const row=rowMap.get(p);ck("current150_input_binding:"+k,!!row&&same(pin(row),pin(X.pins[k])),row?null:p);}
ck("all150_current_input_pins",Object.keys(X.pins).length===150&&Object.keys(X.pin_paths).length===150);
const retainedBaseline=input.baselineIndex.members.map(old=>{const choices=I.members.filter(r=>r.git_blob_sha1===old.git_blob_sha1&&r.bytes===old.bytes&&r.sha256===old.sha256);const r=choices.find(r=>r.path===old.path||r.retained_original_path===old.path||r.path==="history/actual238repair02/"+old.path);return {old_path:old.path,current_path:r?.path||null,pin:pin(old),pass:!!r};});
ck("all513_baseline_origins_preserved",retainedBaseline.length===513&&retainedBaseline.every(r=>r.pass));
const retainedSource=input.sourceIndex.members.map(old=>{const r=rowMap.get("reference/source239_peer/complete/"+old.path);return {old_path:old.path,current_path:r?.path||null,pin:pin(old),pass:!!r&&same(pin(r),pin(old))};});
ck("all46_source_peer_origins_preserved",retainedSource.length===46&&retainedSource.every(r=>r.pass));
const baselineManifest=JSON.parse(input.cache["040f85cec42ba501a9b2464d6e08a42892b0000b"].text),baselineIdentity=JSON.parse(input.cache["22d8cad491b35ace1f6bb29c0957dc94b5fc93aa"].text);
ck("original36_carriers_exact",M.objects.slice(0,36).every((r,i)=>same(r,baselineManifest.objects[i])));
ck("original52_identities_exact",ID.objects.slice(0,52).every((r,i)=>same(r,baselineIdentity.objects[i])));
ck("original36_import_edges_exact",Object.entries(baselineManifest.accepted_imports).every(([k,v])=>same(M.accepted_imports[k],v)));
ck("exact39_carriers55_registry",M.objects.length===39&&ID.objects.length===55&&new Set(M.objects.map(r=>r.module)).size===39&&new Set(ID.objects.map(r=>r.module)).size===55);
ck("exact94parts90069624bytes",M.objects.reduce((n,r)=>n+r.parts.length,0)===94&&M.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===90069624);
ck("no233_or239_provider",!M.objects.some(r=>/SmallThree|SmallQ3|TwelveCompleteSuccessor/.test(r.module)));
ck("graph39_and40_separate",Object.keys(G.accepted_imports).length===39&&Object.keys(G.full_import_graph).length===40&&!(P.target in G.accepted_imports)&&same(G.full_import_graph[P.target],G.direct_imports));
ck("manifest_provider_graph_exact",same(M.accepted_imports,G.accepted_imports));
const visited=new Set(),active=new Set();let bad=false;function visit(m){if(m==="Std")return;if(active.has(m)||!(m in G.full_import_graph)){bad=true;return;}if(visited.has(m))return;active.add(m);for(const d of G.full_import_graph[m])visit(d);active.delete(m);visited.add(m);}
visit(P.target);ck("current_minimal_closure",!bad&&visited.size===40&&M.objects.every(r=>visited.has(r.module)));
ck("all_six_count_metadata",same(X.count_joins,{historical:55,selected:39,carriers:39,restored:39,finalized:39,authority:39}));
for(const [scope,module]of [["231","OneEightLow111SmallFourFiniteExit"],["232","OneEightLow111SmallSevenLowerFour"],["238","OneEightLow111TwelveMiddleSuccessor"]]){
 const observed=input.suppliers[scope],actual=observed.admission.data,transport=observed.transport.data,row=M.objects.find(r=>r.module===module),id=ID.objects.find(r=>r.module===module),authority=SA.current_actual_supplier_admissions.find(r=>r.module===module);
 ck("actual_admitted_original_object:"+scope,row&&id&&same(row.expected_object,{module,...transport.original_object})&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>id[k]===transport.original_object[k]));
 ck("actual_original_encoded_parts:"+scope,row&&same(row.parts,transport.parts.map(p=>({...p,commit:observed.admission.origin.ref}))));
 ck("actual_admission_pin:"+scope,authority&&same(pin(authority.admission),observed.admission.pin)&&same(pin(row.admission),observed.admission.pin));
 ck("actual_transport_pin:"+scope,row&&same(pin(row.provenance.transport),observed.transport.pin));
 ck("actual_source_audit_pin:"+scope,authority&&authority.source.git_blob_sha1===actual.exact_source&&authority.audit.git_blob_sha1===actual.exact_audit);
 const receipt=input.cache[authority.opaque_receipt.git_blob_sha1];ck("actual_opaque_receipt_binding:"+scope,receipt&&same(pin(authority.opaque_receipt),receipt.pin)&&same(pin(row.admission.actual_receipt),receipt.pin));
}
const target=X.ordered_targets[0];
ck("target_one_original17",X.ordered_targets.length===1&&target.module===P.target&&same(P.public_arities,[17])&&same(P.full_literal_arities,[17]));
ck("current_source_review148_21_pin",SA.current.main.git_blob_sha1==="25e8504e06f29b8bfb05b7cf9496c7281e80bcae"&&SA.current.comparisons===148&&SA.current.assessments===21&&SA.current.publication==="a387c04dc6701bd358304748fd6d324dedb8f6bf");
ck("source_and_audit_unchanged_from_early",F["source/OneEightLow111TwelveCompleteSuccessor.lean.txt"]===input.earlyBodies.source.text&&F["source/OneEightLow111TwelveCompleteSuccessorAudit.lean.txt"]===input.earlyBodies.audit.text);
ck("ordered_two_plus_two_query_inventory",same(Q.source_commands,target.source_commands)&&same(Q.audit_commands,target.audit_commands)&&Q.source_queries.length===2&&Q.audit_queries.length===2&&Q.literal_declarations===1&&Q.ordered_outputs===4);
ck("full_audit33625_query_description",Q.audit.bytes===33625&&Q.full_literal_gate.includes("33625-byte"));
ck("no_source_mathematical_credit_repeated",SA.prior_source_or_author_suites_repeated===0&&X.source_scope.old_source_suite_repeated===0&&SA.native_admission===null);
ck("actual_baseline_bindings",same(pin(BA.runner),input.earlyBodies.actual_baseline_runner.pin)&&same(pin(BA.workflow),input.earlyBodies.actual_baseline_workflow.pin)&&same(pin(BA.consumed_activation),input.earlyBodies.actual_baseline_activation.pin)&&same(pin(BA.genuine_prior_control_peer),input.earlyBodies.actual_baseline_peer.pin));
ck("baseline_actual238_success",BA.head==="d6faa49f5e4bea0f1b91eae3611e07d2fb074f16"&&BA.run_id===52602947316&&BA.admission_publication==="65dd4b56fea17432cf3a438a5934d683bee45512"&&BA.activation_reused===false);
ck("baseline_whole_charge_not_readded",BA.whole_seconds==="52.327372058"&&BA.leaf_seconds_included_not_added_again===true);
ck("resources_metadata_exact",same(X.resources,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&X.runner_budget_seconds===750&&X.final_reserve_seconds===30&&X.job_minutes===14&&X.step_minutes===13);
ck("disabled_template",A.enabled===false);
for(const key of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])ck("fresh_authority_null:"+key,A[key]===null);
ck("fresh_current_peer_gate",R.current_independent_control_peer===null&&R.designated_independent_reviewer==="/root/audit_existing"&&R.fresh_task===null&&R.fresh_fence===null&&R.fresh_expiry===null&&R.fresh_activation===null&&R.operative_ledger===null);
ck("Root797_actual_actor",same(R.actual_actor,{owner:"bowen",agentNumber:797}));
ck("operative_peer_alias",R.required_workflow_review_path==="CURRENT_CONTROL_REVIEW.json"&&D.required_review_alias==="CURRENT_CONTROL_REVIEW.json");
ck("template_live_pin_bindings",A.approved_runner_sha256===fp(F["HOSTED_RUNNER.py"]).sha256&&A.approved_workflow_sha256===fp(F["HOSTED_WORKFLOW.yml.txt"]).sha256&&same(A.closed_manifest_pin,[fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
ck("historical_custody_template",A.physical_custody_sha256===fp(F["ACCEPTED_OBJECT_IDENTITIES_55.json"]).sha256&&M.physical_custody_sha256===A.physical_custody_sha256);
ck("template39_no_provider_replay",same(A.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:39,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
ck("operative_known_lower_null",A.prior_accounting.all_column50_known_lower_bound_seconds===null&&A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null);
ck("permanent_unknown",A.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&A.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&AC.exact_total_seconds===null&&AC.unknown_remainder==="UNQUANTIFIED");
ck("frozen9965_and_late10015",AC.known_lower_bound_seconds==="9965.3236268029926"&&L.known_lower_bound_seconds==="10015.0597478219926"&&L.frozen_preparation_observation_seconds===AC.known_lower_bound_seconds&&L.operative_ledger===null&&L.added_again===false&&L.already_counted_once===true);
ck("canonical_frozen_accounting_pin",same(pin(AC.whole_canonical_accounting),input.cache["967903af5f354da8b8f2a1464c7ba7a11767c961"].pin));
ck("canonical_late_accounting_pin",same(pin(L.whole_accounting),input.cache["9c3ef8fdc2816eb730c181dfd614a41e121baae8"].pin));
ck("late236_outside_provider_cone",!M.objects.some(r=>r.module==="OneEightLow111ThirteenSevenContraction"));
ck("original240_failed_cost_separate",AC.closed_original240.whole_seconds==="629.656233649"&&AC.closed_original240.leaf_seconds_included_not_added==="600.028005673"&&AC.closed_original240.data_seconds_separate==="0.841977078"&&AC.closed_original240.added_again===false);
const hp=J("HISTORICAL_PIN_PATH_RESOLUTION.json"),pre=JSON.parse(F["history/PRE_ORIGIN_PATH_RESOLUTION/INPUT_BINDINGS.json"]),post=clone(pre);
for(const e of hp.changes){ck("prefreeze_alias_old:"+e.key,pre.pin_paths[e.key]===e.before&&same(pin(pre.pins[e.key]),pin(e.pin)));post.pin_paths[e.key]=e.after;ck("prefreeze_alias_current:"+e.key,X.pin_paths[e.key]===e.after);}
ck("prefreeze11_alias_whole_inverse",hp.changes.length===11&&same(fp(JSON.stringify(post,null,2)+"\n"),pin(hp.after))&&same(fp(F["history/PRE_ORIGIN_PATH_RESOLUTION/INPUT_BINDINGS.json"]),pin(hp.before))&&same(post.pins,pre.pins));
const gc=J("GRAPH_SCOPE_CLARIFICATION.json");
ck("prefreeze_graph_old_preserved",same(fp(F["history/PRE_GRAPH_SCOPE_CLARIFICATION/SOURCE_IMPORT_CLOSURE.json"]),pin(gc.before)));
ck("prefreeze_graph_current_exact",same(fp(F["SOURCE_IMPORT_CLOSURE.json"]),pin(gc.after))&&gc.accepted_provider_graph_count===39&&gc.full_graph_with_uncompiled_target_count===40&&gc.manifest_or_engine_changed===false);
ck("prefreeze_author_observations_preserved",J("AUTHOR_OBSERVATIONS.json").prefreeze_metadata_findings.length===2&&Object.hasOwn(F,"history/PRE_HISTORY_COVERAGE_SELECTOR/ASSEMBLE_BOUNDED_INDEX.js"));
ck("no_activation_file_in_current_carrier",!Object.keys(F).some(p=>/(^|\/)ACTIVATION\.json$/.test(p)));
ck("current_control_not_source_author_approval",D.current_control_peer===null&&D.native_admission===null&&R.source_peer_is_not_controls_review===true);
return {schema:"p196-sole239-independent-final-current-data-v1",status:checks.every(r=>r.pass)?"PASS":"FAILED",reviewer:"audit_existing",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),retained_early_comparisons:110,old331_suite_repeated:0,source148_21_suite_repeated:0,metadataEvidence,retainedBaseline,retainedSource,execution:{native:0,provider:0,helper:0,controller:0,artifact:0,probe:0,ref:0}};
