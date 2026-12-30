function checkA0Consumer25OuterIndependentSource(I,U){
"use strict";
const checks=[],ok=(v,label)=>{if(!v)throw Object.assign(new Error("Independent A0 outer source: "+label),{checks});checks.push({label,pass:true});};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b,l)=>ok(JSON.stringify(canon(a))===JSON.stringify(canon(b)),l);
const id=w=>{ok(w&&typeof w.body==="string"&&w.record,"Complete source wrapper");const r=U.rawIdentity(U.utf8Encode(w.body,33554432));U.assertIdentity(r,w.record,"source bytes");return r;};
const has=(s,f,l)=>ok(s.includes(f),l),none=(s,f,l)=>ok(!s.includes(f),l);
const pin=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const once=(s,a,b,l)=>{const n=s.indexOf(a);ok(n>=0&&s.indexOf(a,n+a.length)<0,l+" unique span");return s.slice(0,n)+b+s.slice(n+a.length);};
const jc=(s,n)=>{const m=s.match(new RegExp("^const "+n+"=(\\{[^\\n]*\\});$","m"));ok(!!m,"Exact source JSON constant "+n);return JSON.parse(m[1]);};
ok(I.schema==="p196-a0-consumer25-outer-independent-source-input-v1","Independent source-only input schema");
id(I.construction);id(I.supplement);
const V=JSON.parse(I.construction.body),S=JSON.parse(I.supplement.body),P=V.pool;
ok(V.pair_count===8&&V.stage_count===29&&V.position_count===30&&Object.keys(P).length===59,"Final complete8/29/30 construction and59 pooled bodies");
for(const [sha,w]of Object.entries(P))ok(id(w).computed_git_blob===sha,"Exact pooled source Git "+sha);
const B=sha=>{ok(!!P[sha],"Complete referenced body "+sha);return P[sha].body;};
for(const k of ["author_index","author_review","author_history","main_checks","bridge_checks","independent_finding"])id(S[k]);
const X=JSON.parse(S.author_index.body),A=JSON.parse(S.author_review.body),history=JSON.parse(S.author_history.body);
eq(X.selected,Object.fromEntries(Object.entries(V.selected).map(([k,h])=>[k,P[h].record])),"Sole final author index selects the full exact bodies");
eq(X.full_inverse,I.construction.record,"Final inverse whole identity");
eq(X.inverse_counts,{pairs:8,stages:29,positions:30,pool:59},"Final author inverse counts");
ok(X.publication_file_count_excluding_index===48&&X.publication_files_including_index===49&&X.exact_publication_rows.length===48,"48 publication rows plusIndex");
ok(new Set(X.exact_publication_rows.map(r=>r.path)).size===48,"All48 publication paths unique");
for(const [role,h]of Object.entries(V.selected))ok(X.exact_publication_rows.some(r=>r.computed_git_blob===h&&r.whole_body_saved_and_read_back===true),"Exact author readback "+role);
ok(JSON.parse(S.main_checks.body).check_count===816&&JSON.parse(S.bridge_checks.body).check_count===124,"Saved816 and124 results reused, never invoked here");
ok(history.main_source_checker_invocations_total===2&&history.focused_bridge_source_checker_invocations_total===1,"Author initial failure and selected gate history preserved");
ok(history.first_gate.reported_error.includes("untagged non-safe numeric comparison")&&history.construction_rejection_dispatched===false,"Source failure and pre-dispatch construction rejection remain explicit");
for(const k of ["actual_reader_invocations","generic_decoder_invocations","binding_decoder_invocations","native_reader_invocations","fixture_invocations","Lean_invocations","Python_invocations","provider_original_requests","archive_requests","old_gates_reexecuted","ref_mutations"])ok(history[k]===0,"Author source-only boundary "+k);
ok(S.current_execution===null&&S.current_actual_result===null&&S.current_native_admission===null,"No current actual fixture enters this source review");
let ns=0,np=0;
for(const p of V.pairs){
 let prev=p.before_ref;
 ok(p.stages.length>0,"Complete source pair "+p.role);
 for(const [i,t]of p.stages.entries()){
  ns++;ok(t.before_ref===prev,"Exact chain "+p.role+"/"+i);
  const a=t.before_ref===null?"":B(t.before_ref),b=B(t.after_ref);
  let end=0,out="",shift=0,revEnd=0,rev="";
  for(const q of t.spans){
   np++;ok(Number.isSafeInteger(q.offset)&&q.offset>=end&&q.offset+q.before.length<=a.length,"Nonoverlapping positioned span "+p.role+"/"+i);
   ok(a.slice(q.offset,q.offset+q.before.length)===q.before,"Exact before span "+p.role+"/"+i);
   out+=a.slice(end,q.offset)+q.after;end=q.offset+q.before.length;
   const at=q.offset+shift;ok(b.slice(at,at+q.after.length)===q.after,"Exact after span "+p.role+"/"+i);
   rev+=b.slice(revEnd,at)+q.before;revEnd=at+q.after.length;shift+=q.after.length-q.before.length;
  }
  ok(out+a.slice(end)===b&&rev+b.slice(revEnd)===a,"Complete forward/inverse bytes "+p.role+"/"+i);prev=t.after_ref;
 }
 ok(prev===p.after_ref,"Complete final pair endpoint "+p.role);
}
ok(ns===29&&np===30,"All29 source stages and30 positions checked");
const R=B(V.selected.reader),D=B(V.selected.binding_decoder),T=JSON.parse(B(V.selected.template)),C=JSON.parse(B(V.selected.contract)),recipe=JSON.parse(B(V.selected.recipe));
Function(R);checks.push({label:"Outer definition parses without invocation",pass:true});Function(D);checks.push({label:"Separate decoder definition parses without invocation",pass:true});
const F=jc(R,"FIXED"),Q=jc(R,"PROTOCOL"),parent=jc(R,"PARENT");
eq(F,Object.fromEntries(Object.entries(V.fixed).map(([k,h])=>[k,P[h].record])),"Nine executable frozen source identities");
ok(Object.keys(F).length===9,"Exactly nine fixed roles");
eq(T.fixed,Object.fromEntries(Object.entries(V.fixed).map(([k,h])=>[k,P[h]])),"Template embeds all complete frozen sources");
eq(T.source_verifier,P[V.selected.reader].record,"Final template selects final reader");
const selectedProtocol=Object.fromEntries(["reader","template","binding_decoder"].map(k=>[k,X.selected[k]]));
for(const k of ["generic_decoder","native_reader","native_template"])selectedProtocol[k]=P[V.dependencies[k]].record;
eq(C.selected,selectedProtocol,"Contract selects current reader/template and literal decoder/native sources");
eq(recipe.selected,selectedProtocol,"Recipe selects current reader/template and literal decoder/native sources");
for(const k of ["generic_decoder","native_reader","native_template"])eq(Q[k],P[V.dependencies[k]].record,"Closed literal protocol "+k);
eq(Q.binding_decoder,P[V.selected.binding_decoder].record,"Exact separate decoder protocol");
const H=B(V.fixed.host_source),spec=JSON.parse(B(V.fixed.host_spec)),scope=JSON.parse(B(V.fixed.native_scope)),api=JSON.parse(B(V.fixed.host_api)),inactive=JSON.parse(B(V.fixed.inactive_activation)),authority=JSON.parse(B(V.fixed.parent_authority));
const N=B(V.dependencies.native_reader),NT=JSON.parse(B(V.dependencies.native_template));
const old=B("30f40147082066924a8f7190759deb794fafb722"),mid=B("96d9f80570b768e5697fc05d2269461e7e046e58");
const a='same(scope.limits,spec.component.native_limits,"Unchanged finite native process limits");';
const b='same(U.parseLosslessJSON(JSON.stringify(scope.limits)).value,U.parseLosslessJSON(JSON.stringify(spec.component.native_limits)).value,"Unchanged finite native process limits");';
ok(once(old,a,b,"Fixed-authored limits correction")===mid,"Only fixed authored dictionaries changed in fraction correction");
const at=mid.indexOf("const bridge=nativeReady?{"),end=mid.indexOf("}:null;",at);
ok(at>0&&end>at,"Exact native bridge source interval");
const oldRole="decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),";
const newRole="decoder_record:PROTOCOL.generic_decoder,binding_decoder_record:norm(I.binding_decoder.record),";
ok(mid.slice(0,at)+once(mid.slice(at,end),oldRole,newRole,"Decoder source/result bridge correction")+mid.slice(end)===R,"Only native bridge decoder identity changed");
const ret=R.slice(R.lastIndexOf("\nreturn {")),bridge=R.slice(R.indexOf("const bridge=nativeReady?{"),R.indexOf("}:null;",R.indexOf("const bridge=nativeReady?{")));
has(ret,oldRole,"Outer result still preserves saved decoder-result identity");
has(N,'pin(e.decoder_record).computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"',"Native consumer requires literal generic decoder source");
has(R,"const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);","Original comparison remains lossless");
has(R,"const original=(w,label)=>U.parseLosslessJSON(rawText(w,label)).value;","Whole original bytes precede lossless original parse");
ok((R.match(/JSON\.stringify\(/g)||[]).length===2,"Only the two fixed source limit dictionaries are serialized");
has(R,"same(am.aggregate_active_seconds,attempt.native_costs.aggregate_active_seconds,","Genuine original duration tokens are unchanged");
has(ret,"checks,check_count:checks.length\n};","Final check_count follows all result normalization");
none(R,"native_raw_files:nativeFiles","No duplicated native raw payload output");
has(recipe.steps.join("\n"),"Object.fromEntries(decoded.files.map(f => [f.member,{record:f.record,base64:f.base64}]))","Recipe reuses exact canonical saved raw originals");
const ek=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","host_input_validation_original","physical_transport_expected","materialization_paths","raw_file_records"];
eq(api.native_external_expected_fields,ek,"Host API exact22-field bridge");eq(Object.keys(NT.external_expected),ek,"Native template exact22 fields");eq(C.native_bridge.exact_fields,ek,"Contract exact22 fields");
for(const k of ek)has(bridge,k+":","Explicit native bridge field "+k);
ok(Object.values(NT.external_expected).every(v=>v===null)&&NT.raw_files===null,"Native current data remainsNULL");
none(bridge,"foundation_copy_original","117th validation is not a Foundation-copy receipt");
for(const f of ["host_run_binding_record:norm(I.activation.record)","host_actual_output_review:null","workflow_name:spec.workflow.name,job_name:spec.workflow.job_key","physical_transport_expected:physicalTransport,materialization_paths:materialization"])has(bridge,f,"Literal bridge role "+f);
for(const k of ["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"])ok(T.execution[k]===null,"Future executionNULL "+k);
for(const k of ["runner_temp","os_defpath","terminal_run","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])ok(T[k]===null,"Future original/controlNULL "+k);
ok(T.original_log_acquisition_requests===0&&T.current_output_archive_body_requests===0&&T.current_output_archive_bodies_held===false,"Reusable template claims no acquisition");
eq(parent,spec.parent,"Executable parent is exact historical runtime-only metadata");
eq(Object.keys(authority).sort(),spec.parent_authority_contract.exact_fields.slice().sort(),"Parent authority exact literal field set");
ok(Object.keys(authority).length===19&&C.parent_authority_field_count===19,"Nineteen operative parent fields, not historical20 prose");
ok(authority.native_acceptance_claimed===false&&authority.accepted_project_objects_installed===0&&parent.current_native_credit_from177===0&&parent.all_parent_project_objects_installed===0,"No177 theorem/object admission from runtime custody");
for(const [k,w]of Object.entries(authority.originals)){id(w);ok(["jobs","artifacts","primary_custody_marker","compact_marker"].includes(k),"Four preserved historical original roles "+k);}
eq(C.source_counts,{supplied:48,preflight:51,runtime:52},"Exact48/51/52 source closure");
ok(spec.source_files.length===48&&spec.source_file_count===48&&spec.source_preflight_count===51&&spec.pending_source_files.length===0&&new Set(spec.source_files.map(r=>r.path)).size===48,"Producer complete unique supplied-source closure");
ok(api.source_closure.runtime_files===52&&api.source_closure.preflight_fixed_files===51&&api.source_closure.supplied_fixed_files===48,"Host API closure matches executable reader");
ok(inactive.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>inactive[k]===null),"Current activation remains inactive/unbound");
eq(scope.stage_order,[{name:"01_compile_consumer",kind:"compile",original_kind:"source"},{name:"02_full13_full12_audit",kind:"audit",original_kind:"audit"},{name:"03_default_official_replay",kind:"replay",original_kind:"replay"}],"Exact compile/fullaudit/official-replay order");
eq(scope.stage_order,spec.component.stage_order,"Host/native stage order agrees");
eq(scope.limits,spec.component.native_limits,"Fixed authored limit dictionaries are identical");
ok(scope.limits.aggregate_active_seconds===180&&scope.limits.overall_cpu_seconds===180&&scope.limits.sampled_rss_bytes===3221225472&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.cleanup_wall_seconds===5&&scope.limits.active_stop_headroom_seconds===0.2&&scope.limits.sample_interval_seconds===0.05,"Literal180/3GiB/8GiB/5s and0.2/0.05 source constants");
eq(scope.prior_native_costs,{attempts:0,active_seconds:0},"No prior A0 debit");
for(const k of ["extra_native_processes","compiler_version_processes","support_calls","history_calls"])ok(scope[k]===0,"No extra native/support call "+k);
ok(scope.counts.accepted_context_objects===39&&scope.counts.accepted_context_files===78&&scope.counts.initial_context_objects===39&&scope.counts.initial_context_files===80&&scope.counts.final_context_objects===40&&scope.counts.final_context_files===81&&scope.counts.new_modules===1&&scope.counts.new_endpoints===2&&scope.counts.explicit_arguments===25&&scope.counts.native_stages===3,"Exact39/78 to39/80 to40/81 with full13+12");
ok(scope.direct_input_count===117&&Object.keys(scope.accepted_context).length===78&&Object.keys(scope.accepted_sidecar_custody).length===38,"Exact116 DATA plus genuine current117th receipt");
const data=Object.fromEntries(Object.entries(scope.accepted_context).map(([k,v])=>["context/"+k,pin(v)]));
for(const [k,v]of Object.entries(scope.accepted_sidecar_custody))data["sidecars/"+k]=pin(v);
eq(Object.fromEntries(Object.entries(spec.data.exact_prevalidation_files).map(([k,v])=>[k,pin(v)])),data,"Exact116 identity map without177 objects");
eq(scope.host_input_validation,spec.component.host_validation,"Producer/native117th contract");eq(scope.host_input_validation,api.host_input_validation,"API/native117th contract");eq(scope.binding_keys,spec.component.binding_keys,"Producer/native binding contract");
ok(scope.binding_keys.length===22&&scope.host_input_validation.required_fields.length===22,"Binding and117th exact22 fields");
id(NT.fixed_target_source);id(NT.fixed_target_audit);
eq(pin(NT.fixed_target_source.record),pin(scope.targets[0].source),"Exact unchanged full25 source");eq(pin(NT.fixed_target_audit.record),pin(scope.targets[0].audit),"Exact unchanged full25 audit");
eq(scope.targets[0].full_statements.map(f=>f.explicit_arguments),[13,12],"Both complete public interfaces");
for(const f of scope.targets[0].full_statements){has(NT.fixed_target_audit.body,f.full_block,"Literal complete imported caller "+f.endpoint);ok(f.endpoint.startsWith("Direct196Overflow.AZeroTwelfthGrowingRayExclusion."),"Correct mathematical namespace without P196");}
eq(scope.runtime,spec.runtime,"Exact original runtime requirement unchanged");
ok(scope.runtime.regular_file_count===4672&&scope.runtime.required_original_core.length===3,"Original R95 manifest4672 and three pinned core binaries");
const names=spec.native_success_members;
ok(scope.output_contract.success_raw_members===24,"Native scope declares exact24-member count");
eq(names,spec.native_success_members,"Native24 producer set");eq(names,api.native_output.members,"Native24 API set");eq(names,C.native_success_members,"Native24 consumer contract");
ok(names.length===24&&new Set(names).size===24&&scope.output_contract.compiler_observation_processes===0,"24 distinct originals with no compiler-version bundle");
eq(spec.host_binding_export,api.host_binding_export,"Separate2 producer/API contract");eq(spec.host_binding_export,C.separate_export,"Separate2 producer/consumer contract");
const E=spec.host_binding_export;
eq(E.members,["receipts/current-component-binding.json","receipts/host-input-validation.original.json"],"Binding plus genuine current117th roles");
ok(E.first_transfer_id===10000000000&&E.maximum_files===2&&E.chunk_raw_bytes===12288&&E.chunk_base64_bytes===16384&&E.per_file_bytes===1048576&&E.total_original_bytes===2097152&&E.console_bytes===4194304&&E.wall_seconds===20,"Exact separate2 IDs/chunks/bounds");
for(const f of [E.schema,E.prefix,...E.members,"expected.log_record","slot=v.transfer_id-10000000000","v.run_id===String(expected.run_id)","v.attempt===String(expected.attempt)","U.decodeCanonicalBase64(v.base64)","U.assertIdentity(record,normalize(t.begin.record)","U.equalBytes(U.utf8Encode(body),raw)","U.parseLosslessJSON(body)","report.native_raw_members_added===0","expected.require_both===true","incomplete.push(","ONLY_GENUINELY_COMPLETE_BINDING_VALIDATION_ORIGINALS_RETURNED","missing_bytes_synthesized:0"])has(D,f,"Separate original-byte decoder boundary "+f);

for(const m of ["A0_CONSUMER25_SOURCE","A0_CONSUMER25_CUSTODY","A0_CONSUMER25_HOST_FAILURE"])ok(H.includes(m)&&R.includes(m),"Literal producer/reader marker "+m);
for(const f of ['"root_host_source_review":self.source["root_host_review"]','"current_host_source_review":self.source["root_host_review"]','"root_source_review":self.source["root_host_review"]'])has(H,f,"Producer uses exact shared current source approval "+f);
for(const f of [
'fields(e,["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"]',
'run.id===e.run_id&&run.run_attempt===1&&run.head_sha===e.source_commit',
'job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit',
'run.conclusion===job.conclusion',
'same(rootSourceReview.selected,FIXED',
'rootSourceReview.base_commit===e.base_commit&&rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0',
'clearance.base_commit===e.base_commit&&clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false',
'same(clearance.parent_artifact,p.artifact',
'U.assertIdentity(norm(clearance.parent_authority_record),FIXED.parent_authority',
'same(activation,{...inactive,state:"ROOT_BOUND_EXACT39_RUNTIME_FOR_A0_CONSUMER25"',
'same(I.activation_delta.parents,[e.base_commit]',
'delta.length===2&&new Set(delta.map(d=>d.path)).size===2',
'workflowDelta.before===null',
'activationDelta.before.sha===FIXED.inactive_activation.computed_git_blob',
'U.assertIdentity(norm(native.original_log),logRecord',
'U.assertIdentity(norm(bindings.original_log),logRecord'
])has(R,f,"Strict current control join "+f);
const approval=JSON.parse(B(V.source_applicability.root_source_approval)),clearance=JSON.parse(B(V.source_applicability.fresh_clearance));
eq(approval.selected,F,"Saved Root source approval nine-role applicability");eq(approval.source_counts,{supplied:48,preflight:51,runtime:52},"Saved Root approval complete closure");
ok(approval.schema===C.source_approval_contract.schema&&approval.status===C.source_approval_contract.status,"Saved Root source approval exact schema/status");
ok(clearance.schema===C.first_intake_clearance_contract.schema&&clearance.status===C.first_intake_clearance_contract.status,"Saved Root clearance exact schema/status");
eq(clearance.parent_artifact,parent.artifact,"Saved Root clearance exact runtime-parent metadata");eq(pin(clearance.parent_authority_record),F.parent_authority,"Saved Root clearance exact authority");
for(const f of [
'const raw=U.decodeCanonicalBase64(file.base64);U.assertIdentity(U.rawIdentity(raw),norm(file.record)',
'raw.length<=8388608',
'native.raw_bytes<=25165824',
'native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&empty(native.errors)&&empty(native.missing_members)&&empty(native.incomplete_transfers)',
'nativeTransportComplete&&native.files.length===24&&expectedNative.every(n=>own(nativeFiles,n))',
'same(bindings.reports,actualReports',
'U.equalBytes(reconstructed,bytes)',
'value:U.parseLosslessJSON(f.body).value',
'r.native_raw_members_added===0&&r.original_bytes_rewritten===0&&r.missing_originals_synthesized===0',
'same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort()',
'same(v.current_execution,exec5(e)',
'v.root_host_source_review===norm(I.root_source_review.record).computed_git_blob',
'same(byteMap(v.accepted_context_identity),byteMap(scope.accepted_context)',
'same(byteMap(v.accepted_sidecar_identity),byteMap(scope.accepted_sidecar_custody)',
'same(v.protected_custody_files,custodyFiles',
'same(b,expected,',
'materialization.custody_files.length===7',
'const nativeReady=haveBoth&&completeBindingExport&&source!==null&&physicalTransport!==null&&materialization!==null&&actualPathsObserved'
])has(R,f,"Original transport/materialization boundary "+f);
const roles=["WHOLE_GENUINE_RUNTIME_COMPACT_PROVIDER_ARTIFACT","EXACT_ORIGINAL_R95_ZIP","COMPLETE_SELECTED38_DATA_REASSEMBLY","COMPLETE_ACCEPTED_RAY_TRANSPORT","GENUINE_COMPACT_CREATION_ORIGINAL","GENUINE_COMPLETE_COMPACT_BINDING","GENUINE_COMPLETE_PRIMARY_BINDING"];
for(const role of roles)ok(H.includes(role)&&R.includes(role),"Exact protected custody role "+role);
const start=R.indexOf("if(fullHostCandidate){"),stop=R.indexOf("\n\n\nconst bridge=",start);ok(start>0&&stop>start,"Exact current success branch interval");const full=R.slice(start,stop);
for(const f of ['source!==null&&hostFailure===null&&primary!==null&&completeCustody','c.whole_current_runtime_artifact_verified===true&&c.exact_runtime_archive_verified===true','nativeReady&&completeNative24&&parentNative!==null&&runtimeNative!==null&&attempt!==null&&acceptance!==null','attempt.completed_stage_records.length===3&&attempt.completed_stage_records.every(s=>s.status==="PASS")&&empty(attempt.raw_export_errors)'])has(full,f,"Full-success prerequisite "+f);
for(const f of ['OBSERVED_PARTIAL_OR_FAILED_NO_NEW_A0_ADMISSION','missing_success_native_members:expectedNative.filter(n=>!own(nativeFiles,n))','missing_separate_originals:exportCfg.members.filter(n=>!own(originalBindings,n))','incomplete_separate_transfers:bindings.incomplete','current_output_archive_body_requests:0,current_output_archive_bodies_held:false','mathematical_admission:false,current_project_object_admission:false,canonical_ledger_entries_added:0','actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,missing_original_bytes_synthesized:0','zero native-attempt count from missing frames'])has(ret,f,"Honest missing-original/custody/admission boundary "+f);
for(const f of ["U.parseLosslessJSON(JSON.stringify(attempt","U.parseLosslessJSON(JSON.stringify(native","U.parseLosslessJSON(JSON.stringify(am."])none(R,f,"No genuine-original numeric reserialization "+f);
ok(!/\b(?:fetch|spawn|execFile|readFileSync|writeFileSync)\s*\(/.test(R+D),"Pure source readers contain no provider/native/filesystem calls");
return {schema:"p196-a0-consumer25-outer-independent-source-checks-v1",
status:"PASS_INDEPENDENT_SOURCE_ONLY_FINAL_A0_OUTER_24_PLUS2",selected:X.selected,fixed:F,
source_construction:I.construction.record,source_supplement:I.supplement.record,
scope:{modules:1,full_endpoints:2,explicit_arguments:25,full_arities:[13,12],native_stages:3,native_originals:24,separate_originals:2,direct_inputs:117,accepted_context:[39,78],initial_context:[39,80],final_context:[40,81],protected_custody_files:7,native_bridge_fields:22},
source_counts:{supplied:48,preflight:51,runtime:52},parent_authority_fields:19,
inverse:{pairs:8,stages:ns,positions:np,pool:59},
resolved_source_defects:["FIXED_AUTHORED_FRACTION_COMPARISON_ONLY","NATIVE_BRIDGE_GENERIC_DECODER_SOURCE_DISTINCT_FROM_RESULT"],
current_execution:null,current_actual_result:null,current_native_admission:null,
actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,provider_original_requests:0,old_gate_invocations:0,
qualification:"Independent complete new outer/decoder source inspection, with reused host/native/provenance authorship disclosed. No actual result or proof admission is produced.",checks,check_count:checks.length};
}
