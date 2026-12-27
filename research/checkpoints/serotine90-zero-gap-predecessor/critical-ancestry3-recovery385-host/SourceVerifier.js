/* Source-only byte, inverse, custody and producer-interface gate. No I/O or runtime invocation. */
function checkAncestry3Recovery385HostSource(I,U) {
"use strict";
const rows=[];
function check(name,ok,detail){rows.push({name,status:ok?"PASS":"FAIL",detail:detail===undefined?null:detail});}
function need(name,ok,detail){check(name,ok,detail);if(!ok)throw Error("Source gate: "+name);}
function rec(v){return {bytes:v.bytes,computed_git_blob:v.computed_git_blob||v.git_blob,sha256:v.sha256};}
function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&eq(a[k],b[k]));}
function id(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
function body(ref){const r=typeof ref==="string"?ref:rec(ref).computed_git_blob;need("whole body present "+r,!!I.pool[r]&&typeof I.pool[r].body==="string");return I.pool[r].body;}
function obj(ref){return JSON.parse(body(ref));}
function has(name,text,terms){for(const t of terms)check(name+" / "+t,text.includes(t));}
function method(text,name,indent){indent=indent===undefined?"    ":indent;const p=text.indexOf(indent+"def "+name+"(");need("method "+name+" exists",p>=0);const pat=new RegExp("\\n(?:(?:"+indent+"def )|def |class )","g");pat.lastIndex=p+indent.length+5;const m=pat.exec(text);return text.slice(p,m?m.index:text.length);}
function keysRead(text,name){return [...new Set([...text.matchAll(new RegExp("\\b"+name+'\\["([^"]+)"\\]',"g"))].map(m=>m[1]))];}
need("source input schema",I.schema==="p196-critical-ancestry3-recovery385-complete-host-source-input-v1");
need("source-only operation boundary",eq(I.operations,{source_checker_invocations:1,old_source_gates:0,proof_gates:0,python_runtime:0,native:0,actual_readers:0,decoders:0,synthetic_current_fixtures:0,provider_archives:0,original_logs:0,refs:0}));
for(const [git,w]of Object.entries(I.pool))need("whole byte identity "+git,eq(rec(w.record),id(w.body))&&rec(w.record).computed_git_blob===git);
const S=obj(I.selected.spec),H=body(I.selected.host),W=body(I.selected.workflow),A=obj(I.selected.inactive);
const B=obj(I.baseline.spec),BH=body(I.baseline.host),C=obj(S.component.scope),CH=body(S.component.controller);
const OC=obj(I.baseline_component.scope),R=obj(S.parent.root_recovery_authority_record),D=obj(I.authority_draft),CR=obj(S.component.native_source_review_record);
const p=S.parent,cp=S.current_parent_producer;
check("new schema and inactive source state",S.schema==="p196-critical-ancestry3-recovery385-host-spec-v1"&&S.state==="INACTIVE_SOURCE_ONLY_GENUINE385_AND_EXACT_REPAIRED_COMPONENT_BOUND");
check("one new physical385 primary",p.artifact.id===17987990899&&p.artifact.bytes===1831189599&&p.artifact.sha256==="56caf08088701e50303cf454bbbbafc1c66286c7aebc935aa51086164da951e0");
check("exact249 plus binding250",p.primary_binding_record.computed_git_blob==="f63d2048ad17d8e24a91968ccf9eddc55b5747ae"&&p.primary_binding_record.bytes===75911&&p.payload_files===249&&p.regular_files===250);
check("final authority exactly2185",rec(p.root_recovery_authority_record).computed_git_blob==="2185c8c4624c0083b922b849e1c0d425774fa139"&&R.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION");
for(const k of Object.keys(D).filter(k=>!["state","independent_failure_review_record","originals"].includes(k)))check("draft-final retained "+k,eq(D[k],R[k]));
for(const k of Object.keys(D.originals).filter(k=>k!=="independent_failure_review"))check("draft-final retained original "+k,eq(D.originals[k],R.originals[k]));
check("only truthful peer binding added",D.independent_failure_review_record===null&&D.originals.independent_failure_review===null&&rec(R.independent_failure_review_record).computed_git_blob==="56ffbc814138899d6b5ffed90c0c5030bbaca62d");
for(const [name,w]of Object.entries(R.originals))check("whole genuine385 "+name,typeof w.body==="string"&&eq(id(w.body),rec(w.record)));
check("fourteen authority originals and13+2 output pins",Object.keys(R.originals).length===14&&Object.keys(R.native_original_records).length===13&&Object.keys(R.separate_original_records).length===2);
for(const [name,r]of Object.entries(R.native_original_records))check("native original identity "+name,eq(rec(r),p.native_original_records[name]));
for(const [name,r]of Object.entries(R.separate_original_records))check("separate original identity "+name,eq(rec(r),p.separate_original_records[name]));
const root=JSON.parse(R.originals.root_failure_review.body),peer=JSON.parse(R.originals.independent_failure_review.body);
check("Root failed-only truth",root.status==="GENUINE_FIRST_MODULE_OMEGA_FAILURE_NO_NEW_ADMISSION"&&root.native_admission===false&&eq(root.fresh_objects,[])&&root.new_endpoint_credit===0);
check("independent failed-only truth",peer.status==="INDEPENDENT_VALIDATED_ACTUAL385_FIRST_COMPILE_FAILURE_CUSTODY_ONLY_NO_NEW_ADMISSION");
check("unheld archive and body qualification",p.archive_body_held===false&&p.binding_body_held===false&&p.host_result_body_held===false&&p.native_admission===false);
check("future execution all NULL",Object.keys(S.future).length>0&&Object.values(S.future).every(v=>v===null));
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])check("inactive current "+k,A[k]===null);
check("exact inactive source pins",A.state==="INACTIVE_SOURCE_ONLY"&&A.schema==="p196-critical-ancestry3-recovery385-activation-v1"&&A.parent_artifact_id===17987990899&&A.controller_git_blob===rec(I.selected.host).computed_git_blob&&A.spec_git_blob===rec(I.selected.spec).computed_git_blob&&A.workflow_git_blob===rec(I.selected.workflow).computed_git_blob);
check("native nominal1800 limits literal",eq(C.limits,OC.limits)&&eq(S.native_limits,C.limits)&&C.limits.overall_wall_seconds===1800&&C.limits.overall_cpu_seconds===1800);
check("1200 group oneCPU8GiB",eq(C.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.native_group_caps,C.native_group_caps)&&C.limits.threads===1&&C.limits.virtual_memory_bytes===8589934592);
check("cumulative2/171/144 exact",eq(C.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144})&&eq(S.native_prior_debits,C.prior_native_costs)&&eq(R.charged_prior_native_costs,C.prior_native_costs));
check("literal old378 history separate",eq(C.retry_history,OC.retry_history)&&eq(S.retained_native_prior,OC.prior_native_costs)&&eq(C.retry_history385.previous_history,OC.retry_history));
check("old scope and handoff retained",rec(C.retry_history385.previous_scope_record).computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&rec(C.retry_history385.previous_handoff_record).computed_git_blob==="c2795ef9f8371c7f71101b61119832ff0a06740c");
check("separate old and current native receipt histories",/"prior_native_history"\s*:\s*self.scope\["retry_history"\]/.test(CH)&&/"current_retry_native_history"\s*:\s*self.scope\["retry_history385"\]/.test(CH));
function ceilDecimal(s){need("exact decimal "+s,/^\d+\.\d+$/.test(s));const parts=s.split("."),d=10n**BigInt(parts[1].length),n=BigInt(parts[0])*d+BigInt(parts[1]);return Number((n+d-1n)/d);}
check("observed wall ceiling17",ceilDecimal(R.measured_cost_lexemes.wall_seconds)===17);
check("observed CPU ceiling3",ceilDecimal(R.measured_cost_lexemes.measured_child_cpu_seconds)===3);
check("remaining1029/1056 and not measurements",eq(R.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056})&&R.charged_cost_derivation.charged_integers_are_measurements===false&&R.charged_cost_derivation.previous_failed382_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER");
const attempt=JSON.parse(R.originals.attempt_result.body),stage=JSON.parse(R.originals.first_compile_stage.body),process=JSON.parse(R.originals.first_compile_process.body);
check("failed stage post epoch unknown",stage.process===null&&stage.context_after===null&&process.returncode===1&&process.timed_out===false);
check("failed385 no fresh objects",eq(attempt.accepted_fresh_modules,{})&&eq(attempt.present_fresh_objects,{})&&attempt.last_started_stage==="01-compile");
for(const [k,v]of [["current_wall_seconds","16.754325733"],["current_measured_child_cpu_seconds","2.8510519999999997"]])check("measured original lexeme "+k,new RegExp('"'+k+'"\\s*:\\s*'+v.replace(/\./g,"\\.")+'(?=\\s*[,}])').test(R.originals.attempt_result.body));
check("native3/6/27/9 and67 contract literal",eq(C.counts,OC.counts)&&eq(C.output_contract,OC.output_contract)&&C.output_contract.success_raw_members===67);
check("all full statements and audit bytes literal",C.targets.length===3&&C.targets.every((r,i)=>r.module===OC.targets[i].module&&eq(r.full_statements,OC.targets[i].full_statements)&&eq(r.audit,OC.targets[i].audit)&&eq(r.supplemental_statements,[])));
check("only repaired first source selected",C.targets[0].source.git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3"&&C.targets.slice(1).every((r,i)=>eq(r.source,OC.targets[i+1].source)));
check("logical priors2/0/0 source priors0/0/0",eq(C.targets.map(r=>r.prior_native_attempts),[2,0,0])&&eq(C.source_control.selected_source_native_attempts,[0,0,0])&&C.targets.every(r=>r.source_native_acceptance===null));
check("only literal Foundation pair and runtime",eq(C.foundation_context,OC.foundation_context)&&Object.keys(C.foundation_context).length===2&&eq(C.runtime,OC.runtime)&&eq(C.infrastructure,[]));
check("selected component source authority",eq(CR.selected,S.component.native_source_review_selection)&&eq(CR.prior_native_costs,C.prior_native_costs)&&CR.schema===S.component.native_source_review_schema&&CR.status==="PASS_SOURCE_ONLY754_REPAIRED_FULL6_27_CURRENT_EXECUTION_UNBOUND");
check("no pending source authority",S.component.source_selection_status==="EXACT_REPAIRED_RETRY385_COMPONENT_SOURCE_AUTHORITY_BOUND"&&S.component_source_files_pending===false&&S.root_authority_source_pending===false);
check("six exact source/audit inputs",eq(C.fixed_input_files.map(r=>({input_path:r.path,record:rec(r)})),S.component.source_input_map)&&S.component.source_input_map.length===6);

check("complete unique source closure",S.source_files.length===S.source_file_count&&new Set(S.source_files.map(r=>r.path)).size===S.source_file_count&&S.source_preflight_count===S.source_file_count+3);
const sourceMap=Object.fromEntries(S.source_files.map(r=>[r.path,rec(r)]));
for(const row of S.source_files)check("source file "+row.path,eq(id(body(rec(row))),rec(row)));
for(const r of C.authority_files.concat(C.helpers))check("literal component authority/helper "+r.path,eq(sourceMap[S.component.directory+"/"+r.path],rec(r.record)));
for(const r of C.fixed_input_files)check("literal component source "+r.path,eq(sourceMap[S.component.directory+"/"+r.path],rec(r)));
for(const [role,pathKey,recordKey]of [
 [S.parent,"root_recovery_authority_file","root_recovery_authority_record"],
 [S.parent,"root_failure_review_file","root_failure_review_record"],
 [S.parent,"independent_failure_review_file","independent_failure_review_record"],
 [S.retained382,"root_recovery_authority_file","root_recovery_authority_record"],
 [S.retained378,"root_recovery_authority_file","root_recovery_authority_record"],
 [S.retained378,"root_failure_review_file","root_failure_review_record"],
 [S.retained378,"independent_failure_review_file","independent_failure_review_record"],
 [S.retained_companion,"root_runtime_authority_file","root_runtime_authority_record"]
])check("exact authority source alias "+role[pathKey],eq(sourceMap[role[pathKey]],rec(role[recordKey])));
check("old full93 source21 literal",eq(S.producer,B.producer)&&S.producer.selected_source_files===21);
check("executed parent668/587/6eaf",cp.host.computed_git_blob===rec(I.baseline.host).computed_git_blob&&cp.spec.computed_git_blob===rec(I.baseline.spec).computed_git_blob&&cp.workflow.computed_git_blob===rec(I.baseline.workflow).computed_git_blob);
const oldMap=Object.fromEntries(B.source_files.map(r=>[r.path,rec(r)]));oldMap[B.workflow.controller_path]=rec(I.baseline.host);oldMap[B.workflow.spec_path]=rec(I.baseline.spec);oldMap[B.workflow.inactive_path]=rec(I.baseline.workflow);
check("exact27 parent flattened source rows",eq(cp.source_records,oldMap)&&cp.selected_source_files===27&&cp.source_snapshot_mode==="FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE");
check("retained382 is old current parent",eq(S.retained382.artifact,B.parent.artifact)&&eq(S.retained382.primary_binding_record,B.parent.primary_binding_record)&&eq(S.retained382_producer,B.current_parent_producer));
check("retained378 and376 contracts literal",eq(S.retained378.artifact,B.retained378.artifact)&&eq(S.retained378_producer,B.retained378_producer)&&eq(S.retained_companion.artifact,B.retained_companion.artifact));
check("four distinct archive roles closed history",new Set([p.artifact.id,S.retained382.artifact.id,S.retained378.artifact.id,S.retained_companion.artifact.id]).size===4&&eq(R.retained_historical_endpoints_closed,[17985147567,17982840804,17981385223]));
const lim=S.limits;
check("new actual primary fits strict2GiB",lim.parent_max_archive_bytes===2147483648&&lim.parent_expanded_bytes===2147483648&&p.artifact.bytes<lim.parent_max_archive_bytes&&lim.parent_regular_files===250&&lim.parent_zip_entries===1024);
check("finite virtual inventory85/107/3/212",lim.retained382_regular_files===85&&lim.retained378_regular_files===107&&lim.retained_companion_regular_files===3&&lim.compact_regular_files===212);
check("whole output finite4GiB without optional design",lim.collection_total_bytes===4294967296&&lim.collection_file_limit===4096&&S.output_raw_contract.optional_output_companion===false&&S.output_raw_contract.whole_current385_primary_preserved===true);
check("finite host clocks and free space",lim.overall_host_wall_seconds===3300&&lim.prepare_wall_seconds===1800&&lim.collection_wall_seconds===300&&lim.minimum_free_bytes_before_intake===12884901888);
const current=method(H,"authenticate_current385"),retained=method(H,"authenticate_retained382");
const auth=method(H,"validate_current385_authority",""),preflight=method(H,"source_preflight",""),run=method(H,"run");
const copy=method(H,"prepare_component_binding"),close=method(H,"close"),collect=method(H,"collect",""),main=method(H,"main","");
const oldCollect=method(BH,"collect",""),oldClose=method(BH,"close");
for(const k of keysRead(current,"b"))check("collector emits read field "+k,oldCollect.includes('"'+k+'"'));
for(const k of keysRead(current,"result"))check("producer emits host-result field "+k,oldClose.includes('"'+k+'"'));
for(const [varname,actual]of Object.entries({attempt,stage,process,binding:JSON.parse(R.originals.current_binding.body),copy:JSON.parse(R.originals.foundation_copy.body)}))for(const k of keysRead(current,varname))check("genuine parent "+varname+" field "+k,Object.prototype.hasOwnProperty.call(actual,k));
has("exact full current385 archive",current,[
 'set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}',
 'for name,record in sorted(files.items())',
 'self.stream_member(archive,members[prefix+name],projected(record),destination)',
 '"source/"+relative.replace("/","__")',
 'self.authenticate_retained382(view)',
 'result["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"',
 'result["component_started"] is True and result["component_closed"] is True',
 'stage["process"] is None and stage["context_after"] is None',
 'attempt["accepted_fresh_modules"] == attempt["present_fresh_objects"] == {}',
 'b["observed_ancestry3_acceptance"] is None',
 'file_record(path,p["artifact"]["bytes"],tick=self.remaining)',
 '"receipts/current385-parent-validation.json"']);
check("new parent reader is local-only",!current.includes("subprocess")&&!current.includes("execute_component(")&&!current.includes("urlopen")&&!current.includes("download"));
has("virtual old382",retained,['p,producer = self.spec["retained382"],self.spec["retained382_producer"]','zipfile.ZipFile(view,"r")','self.authenticate_retained378(']);
check("virtual old382 never passed to physical hasher",!retained.includes("file_record(view"));
has("whole genuine authority joins",auth,['projected(value) for key,value in a["producer"].items()','projected(a["retained382_record"])','spec["retained_native_prior"]','"first_compile_stdout","first_compile_stderr"','re.fullmatch(pattern','root["fresh_objects"] == []','"charged_integers_are_measurements":False']);
check("authority schema and final state exact",auth.includes(R.schema)&&auth.includes(R.state));
has("all authority before metadata",preflight,["validate_current385_authority(spec,new_raw,new_root_raw,new_peer_raw)","validate_retained382_authority(spec,current_raw)","validate_retained378_authority(spec,authority_raw,root_raw,peer_raw)","validate_retained_companion_authority(spec,retained_raw)"]);
check("preflight before current host run",main.indexOf("source_preflight(spec,raw)")<main.indexOf("host = AncestryRuntimeHost")&&main.indexOf("host = AncestryRuntimeHost")<main.indexOf("host.run()"));
check("current acquire then authenticate then local runtime then native",run.indexOf("self.acquire(token)")<run.indexOf("self.authenticate_current385(path)")&&run.indexOf("self.authenticate_current385(path)")<run.indexOf("self.materialize_runtime()")&&run.indexOf("self.materialize_runtime()")<run.indexOf("self.execute_component()"));
has("new inactive boundary",preflight,["ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY",'("base_commit","root_host_review","fresh_carrier_clearance")','{w["active_path"]:"A",w["activation_path"]:"M"}']);
check("literal strict Foundation extraction",method(H,"extract_runtime_and_foundation_only")===method(BH,"extract_runtime_and_foundation_only"));
has("physical new385 native carrier and prior2",copy,['"current_carrier_record":native_pin(self.archive_record)','whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])','current_carrier_record=native_pin(self.archive_record)','"current_native_prior_attempts":2','current_native_prior_attempts=2']);
const copyText=copy.slice(copy.indexOf("        copy = {"),copy.indexOf("        raw = h.json_bytes(copy)"));
const copyKeys=[...copyText.matchAll(/"([^"\n]+)"\s*:/g)].map(m=>m[1]).concat(["source_commit","base_commit","run_id","job_id","attempt"]).sort();
check("43 exact copy fields",copyKeys.length===43&&new Set(copyKeys).size===43&&eq(copyKeys,I.copy_receipt_keys));
for(const k of ["retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"])check("new provenance field "+k,copyKeys.includes(k));
check("same2 separate binding frames",eq(S.host_binding_export,B.host_binding_export)&&S.host_binding_export.first_transfer_id===9100000000&&S.host_binding_export.native_raw_members_added===0);
check("67 native plus2 separate scope literal",S.output_raw_contract.native_members===67&&S.output_raw_contract.separate_host_binding_members===2&&eq(S.output_raw_contract.component_contract,C.output_contract));
has("new current custody namespace",collect,['"p196-critical-ancestry3-recovery385-complete-custody-v1"','"current385_parent_artifact"','"whole_current385_verified"','"retained382_virtual":True','"retained382_disk_copies":0','"observed_current385_validation"','"observed_retained382_validation"','"retained378_member":spec["retained382_producer"]["whole_retained378_member"]','"optional_companion_selected":False']);
has("new result namespace",close,['"p196-critical-ancestry3-recovery385-host-result-v1"','"whole_current385_record"','"current385_authenticated"','"retained382_record"','"charged_prior_native_costs":self.spec["native_prior_debits"]']);
for(const marker of ["ANCESTRY3_RECOVERY385_SOURCE","ANCESTRY3_RECOVERY385_HOST_FAILURE","ANCESTRY3_RECOVERY385_CUSTODY"])check("current marker "+marker,H.includes(marker));
has("current source writer remains flattened",method(H,"__init__"),['relative.replace("/","__")']);
check("workflow exact source pins and preflight",W.includes(rec(I.selected.host).computed_git_blob)&&W.includes(rec(I.selected.spec).computed_git_blob)&&W.includes(S.workflow.packet_directory+"/ancestry3_host.py preflight"));
check("workflow bounded runtime",W.includes("timeout --signal=TERM --kill-after=3s 3300s")&&W.includes("timeout-minutes: 90")&&W.includes("ulimit -v 8388608"));
check("workflow preserves complete primary and hidden files",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes("compression-level: 0")&&W.includes(S.paths.output_directory));
check("workflow has no optional or historical request",!W.includes("runtime-compact")&&!W.includes("17985147567")&&!W.includes("17982840804")&&!W.includes("17981385223"));
check("workflow only new385 source paths",W.includes("critical-ancestry3-retry385-component/")&&!W.includes("critical-ancestry3-recovery382-host/")&&!W.includes("critical-ancestry3-retry378-component/"));
check("final bound SPEC_GIT",H.includes('SPEC_GIT = "'+rec(I.selected.spec).computed_git_blob+'"')&&!H.includes("UNBOUND_RETRY385_SOURCE_SPEC_PENDING"));

let countedStages=0,countedPositions=0;
for(const pair of I.inverse.pairs){
 let x=body(pair.before_record),original=x;
 for(const st of pair.stages){
  const before=st.before_ref?body(st.before_ref):st.before,after=st.after_ref?body(st.after_ref):st.after;
  const positions=st.positions||[st.offset];
  need("ordered inverse positions "+pair.path+" / "+st.label,positions.length>0&&positions.every((n,i)=>Number.isInteger(n)&&n>=0&&(i===0||n>positions[i-1])));
  for(const n of positions)need("forward span "+pair.path+" / "+st.label+" / "+n,x.slice(n,n+before.length)===before);
  for(const n of positions.slice().reverse())x=x.slice(0,n)+after+x.slice(n+before.length);
  countedStages++;countedPositions+=positions.length;
 }
 check("whole forward "+pair.path,x===body(pair.after_record));
 for(const st of pair.stages.slice().reverse()){
  const before=st.before_ref?body(st.before_ref):st.before,after=st.after_ref?body(st.after_ref):st.after;
  const positions=st.positions||[st.offset],adjusted=positions.map((n,i)=>n+i*(after.length-before.length));
  for(const n of adjusted)need("backward span "+pair.path+" / "+st.label+" / "+n,x.slice(n,n+after.length)===after);
  for(const n of adjusted.slice().reverse())x=x.slice(0,n)+before+x.slice(n+after.length);
 }
 check("whole inverse "+pair.path,x===original);
}
check("full inverse counts",I.inverse.pair_count===I.inverse.pairs.length&&I.inverse.stage_count===countedStages&&I.inverse.position_count===countedPositions);
check("runtime exactly covered by complete inverse",eq(I.runtime.map(r=>r.path).sort(),I.inverse.pairs.map(r=>r.path).sort()));
for(const row of I.runtime)check("final complete runtime "+row.path,eq(id(body(row.record)),rec(row.record)));
const failed=rows.filter(r=>r.status!=="PASS");
return {schema:"p196-critical-ancestry3-recovery385-host-source-checks-v1",
status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_NO_RUNTIME_EXECUTION",
checks:rows,summary:{checks:rows.length,passed:rows.length-failed.length,failed:failed.length,inverse_pairs:I.inverse.pairs.length,inverse_stages:countedStages,inverse_positions:countedPositions},
selected:I.selected,operations:I.operations,
qualification:"Source bytes and genuine past385 data only. No Python, actual verifier, decoder, native, archive, LOG or ref invocation. Current execution remains inactive; no new proof or interoperability acceptance."};
}
