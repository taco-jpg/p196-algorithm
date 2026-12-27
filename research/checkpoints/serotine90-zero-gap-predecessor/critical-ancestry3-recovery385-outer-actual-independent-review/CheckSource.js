function reviewRecovery385OuterActualControlsSource(I,U){
  "use strict";
  const checks=[],need=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const eq=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
  const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const ident=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const auth=(w,p,label)=>{need(w&&typeof w.body==="string",label+" complete body");const r=ident(w.body);eq(r,norm(w.record),label+" exact bytes/Git/SHA");if(p)need(r.computed_git_blob===p,label+" fixed pin");return r;};
  const val=w=>JSON.parse(w.body);
  const has=(s,x,m)=>need(s.includes(x),m);
  const segment=(s,a,b,m)=>{const p=s.indexOf(a),q=s.indexOf(b,p+a.length);need(p>=0&&q>p,m+" exact boundaries");return s.slice(p,q);};
  auth(I.author_input,"97bc21230c4a64b27319b10364b0b06749612dac","complete author source input");
  auth(I.author_index,"9b23a3450f2e9f6f45dd43de4394428d0a71912e","author index");
  auth(I.author_review,"dbe5b5a8f1ab439f81586455c94f1102f568adff","author source review");
  auth(I.author_checks,"790b672e1e7107fc433b14aa21f11acce514e7ca","author235 result without invocation");
  auth(I.builder,"33196ec17b1e16e5f24c7c0e96c1e0b4fc229b39","source construction builder, not invoked");
  auth(I.current_authority_block,"b7eb02a39990c3af1a95fd4ee925b2b2cdde1e0a","new literal385 authority source");
  auth(I.native_reader,"effccb8c08c099b07098a923531e3070ae9e0e5b","matching native reader authored by reviewer, not invoked");
  auth(I.native_template,"7baabd80ed7cef6b4b970cef42b3cfacd9d93b2a","matching native22 NULL template");
  const A=val(I.author_input);auth(A.construction,"e150c84677e1b9bbd6b67f82f9858389ffc67f58","complete construction and inverse");
  auth(A.contract,"1745578485eab4d3f1c3f4585cc1d0dfb4834bc3","final contract");
  auth(A.recipe,"b7aed10523fbf5365de159fff115eaa3dd79c4c5","final Markdown input recipe");
  const K=val(A.construction),C=val(A.contract),AR=val(I.author_review),AC=val(I.author_checks);
  need(K.status==="SOURCE_CONSTRUCTED_ONLY_ACTUAL_UNINVOKED"&&K.actual_invocations===0&&K.native_invocations===0&&K.provider_requests===0,"source construction made no actual/native/provider invocation");
  need(AR.source_checks_count===235&&AR.source_checker_invocations===1&&AR.actual_reader_invocations===0&&AR.decoder_invocations===0&&AR.native_invocations===0,"author235 is recorded, not reproduced");
  need(AC.check_count===235&&AC.status==="PASS_SOURCE_ONLY_ACTUAL_UNINVOKED","exact saved source235 result");
  auth(K.reader,"2de452d3b26c957db890f26f3f7183e70613f10d","selected outer reader");
  auth(K.template,"7e05ecc0ca8e8ab949c5787a19e2114ead757303","selected outer NULL template");
  const rp=K.reader_pair,tp=K.template_pair;
  auth(rp.before,"3187507f0daa94a16346f004d53f301c4b65ce14","reviewed old outer reader");
  auth(rp.after,"2de452d3b26c957db890f26f3f7183e70613f10d","new reader inverse after");
  auth(tp.before,"3ca96385e256da77028b518a10cda12ad8814899","reviewed old NULL template");
  auth(tp.after,"7e05ecc0ca8e8ab949c5787a19e2114ead757303","new template inverse after");
  eq(rp.after,K.reader,"complete reader pair matches selected");
  eq(tp.after,K.template,"complete template pair matches selected");
  need(rp.stages.length===39,"39 bounded reader transformation stages");
  let s=rp.before.body,positions=0;
  for(const [i,st]of rp.stages.entries()){
    eq(ident(s),norm(st.before_record),"stage"+i+" exact before record");
    const ps=[...st.positions].sort((a,b)=>b.offset_utf16-a.offset_utf16);
    need(ps.length>0&&ps.every(p=>Number.isSafeInteger(p.offset_utf16)&&p.offset_utf16>=0),"stage"+i+" finite original UTF16 positions");
    for(const [j,p]of ps.entries()){
      need(s.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before,"stage"+i+" exact original span"+j);
      s=s.slice(0,p.offset_utf16)+p.after+s.slice(p.offset_utf16+p.before.length);positions++;
    }
    eq(ident(s),norm(st.after_record),"stage"+i+" exact after record");
  }
  eq(s,rp.after.body,"complete39-stage forward equality");
  need(positions===41,"all41 original reader positions");
  for(const [i,st]of [...rp.stages].reverse().entries()){
    const ps=[...st.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);
    let delta=0;const reversed=ps.map(p=>{const q={...p,current_position:p.offset_utf16+delta};delta+=p.after.length-p.before.length;return q;}).reverse();
    for(const [j,p]of reversed.entries()){
      need(s.slice(p.current_position,p.current_position+p.after.length)===p.after,"reverse"+i+" exact current span"+j);
      s=s.slice(0,p.current_position)+p.before+s.slice(p.current_position+p.after.length);
    }
    eq(ident(s),norm(st.before_record),"reverse"+i+" original stage record");
  }
  eq(s,rp.before.body,"complete inverse restores entire donor reader");
  const v=K.reader.body,ov=rp.before.body,t=val(K.template),ot=val(tp.before),nt=val(I.native_template);
  Function(v);need(true,"syntax constructed without invoking outer function");
  eq(Object.keys(t),Object.keys(ot),"same complete top-level template key set");
  const nulls=Object.keys(t).filter(k=>t[k]===null);
  eq(nulls,["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"],"all15 genuine future outer inputs NULL");
  need(Object.values(nt.external_expected).every(x=>x===null)&&Object.keys(nt.external_expected).length===22&&Object.keys(nt.raw_files).length===0,"matching native22 NULL/raw{} contract");
  eq(norm(t.source_verifier),norm(K.reader.record),"template pins current outer reader");
  need(t.schema==="p196-critical-ancestry3-recovery385-actual-host-input-v1"&&t.source_entry==="verifyCriticalAncestry3Recovery385ActualHostBoundary(input,U)","current schema/entry");
  eq(Object.keys(t.fixed).sort(),[...Object.keys(ot.fixed),"retained382_recovery_authority"].sort(),"fixed roles add only retained382 authority");
  const changed=["host_source","host_spec","host_workflow","inactive_activation","component_source","component_scope","component_binding_template","current_recovery_authority","retained382_recovery_authority"];
  for(const role of Object.keys(t.fixed)){
    auth(t.fixed[role],null,"complete fixed source "+role);
    eq(norm(t.fixed[role].record),norm(K.selected[role]),"construction fixed selection "+role);
    if(!changed.includes(role))eq(t.fixed[role],ot.fixed[role],"unchanged full original source "+role);
  }
  eq(t.fixed.retained382_recovery_authority,ot.fixed.current_recovery_authority,"old382 whole authority retained byte-for-byte");
  const fixedLine=v.split("\n").find(l=>l.startsWith("const FIXED="));
  need(!!fixedLine,"closed exact current source pin table");
  const fixedPins=JSON.parse(fixedLine.slice("const FIXED=".length,-1));
  eq(fixedPins,K.selected,"reader fixed pin table exact construction");
  const spec=val(t.fixed.host_spec),scope=val(t.fixed.component_scope),oldscope=val(ot.fixed.component_scope),inactive=val(t.fixed.inactive_activation);
  for(const role of ["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"])
    eq(t[role],t.fixed[role],"top/fixed exact body role "+role);
  eq(norm(t.fixed.host_source.record),{bytes:177206,computed_git_blob:"c9a8b6cac8558a1b8db63ea93bd0ee7b9808f591",sha256:"cb7a209d340457a04cb2a5c7712f2b499a93b8d33b7aea921c7759c900ab01a0"},"literal final reviewed producer");
  eq(norm(t.fixed.host_spec.record),{bytes:107474,computed_git_blob:"f106f1009d1858429f966a94dc1cfb92195ca54f",sha256:"45e3158e4d144a1cccd5ce7e596fb381c5f1073a3762bb51c72efb437fbce97d"},"literal final producer spec");
  eq(scope.counts,oldscope.counts,"unchanged3/6/27/9 and1/2→1/8→4/11 native scope");
  eq(scope.runtime,oldscope.runtime,"same R95 runtime");
  eq(scope.limits,oldscope.limits,"same strict native resource limits");
  eq(scope.retry_history,oldscope.retry_history,"whole historical378 scope retained");
  eq(scope.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},"new cumulative prior exact2/171/144");
  eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"same1200 group caps");
  eq(spec.native_prior_debits,scope.prior_native_costs,"outer/native cumulative debit");
  eq(spec.source_files.length,29,"29 supplied source files");
  eq(spec.source_preflight_count,32,"32 exact preflight files");
  need(Object.values(spec.future).every(x=>x===null),"host current future identity remains NULL");
  eq(inactive.parent_artifact_id,17987990899,"inactive binds only new385 parent artifact");
  need(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"inactive execution authorization unbound");
  const authority=val(t.fixed.current_recovery_authority),old382=val(t.fixed.retained382_recovery_authority);
  eq(authority.execution,{source_commit:"afa7084c7d15263648989f1bfa33cac1fe71ca31",base_commit:"e80406cae33ab1d325c892db9ed9522a3578b4cd",run_id:52138890328,job_id:161222895195,attempt:1,terminal_outcome:"FAILURE"},"literal genuine385 failed execution");
  eq(norm(t.fixed.current_recovery_authority.record),norm(scope.retry_history385.authority_record),"new history selects exact2185 authority");
  eq(authority.artifact,{...spec.parent.artifact,name:spec.parent.artifact_name},"physical385 descriptor is exact authority");
  eq(spec.parent.artifact,{id:17987990899,bytes:1831189599,sha256:"56caf08088701e50303cf454bbbbafc1c66286c7aebc935aa51086164da951e0"},"sole new physical input identity");
  eq(spec.retained382.artifact,{id:17985147567,bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"},"closed382 virtual identity");
  need(spec.retained378.artifact.id===17982840804&&spec.retained_companion.artifact.id===17981385223,"old378/376 retain distinct roles");
  eq(authority.retained_historical_endpoints_closed,[17985147567,17982840804,17981385223],"all three old endpoints closed");
  eq(norm(authority.retained382_authority),norm(t.fixed.retained382_recovery_authority.record),"retained382 exact separate authority");
  eq(norm(authority.retained378_authority_record),norm(t.fixed.prior_failure_authority.record),"retained378 exact native-cost authority");
  need(authority.native_admission===false&&authority.new_proof_credit===0&&authority.new_project_object_credit===0,"385 failure gives no admission");
  need(authority.current_primary_body_held===false&&authority.primary_binding_body_held===false&&authority.host_result_body_held===false,"fixed385 metadata does not invent later payload custody");
  const names=["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review","attempt_result","first_compile_stage","first_compile_process","first_compile_stdout","first_compile_stderr","current_binding","foundation_copy"];
  eq(Object.keys(authority.originals).sort(),names.slice().sort(),"14 complete fixed385 observations");
  for(const name of names)auth(authority.originals[name],null,"exact fixed385 historical body "+name);
  const root385=JSON.parse(authority.originals.root_failure_review.body),peer385=JSON.parse(authority.originals.independent_failure_review.body);
  eq(root385.execution,authority.execution,"historical Root385 genuine execution");
  eq(peer385.execution,authority.execution,"historical peer385 genuine execution");
  eq(root385.costs.next_cumulative,scope.prior_native_costs,"Root385 current cumulative original field exists");
  eq(peer385.charged_cumulative_native_costs,scope.prior_native_costs,"Peer385 current cumulative original field exists");
  need(root385.native_admission===false&&peer385.native_admission===false,"both historical385 authorities reject failed source");
  eq(authority.previous_charged_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"old378 debit retained");
  eq(authority.current_charged_native_costs,{attempts:1,wall_seconds:17,cpu_seconds:3},"genuine385 additional ceilings");
  eq(authority.charged_prior_native_costs,scope.prior_native_costs,"cumulative two attempts");
  eq(authority.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056},"finite remaining budget");
  eq(authority.measured_cost_lexemes,{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"},"original385 tokens remain strings");
  need(old382.new_native_attempts===0&&old382.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","382 zero is still source-order only");
  eq(old382.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"382 did not add or reset native costs");
  has(v,I.current_authority_block.body,"new source block inserted completely");
  const oldMarker="/* RECOVERY382_CURRENT_AUTHORITY */",endMarker="/* END_RECOVERY382_CURRENT_AUTHORITY */";
  const oldBlock=segment(ov,oldMarker,endMarker,"old382 block")+endMarker;
  const expected=oldBlock.replaceAll("I.fixed.current_recovery_authority","I.fixed.retained382_recovery_authority").replaceAll("spec.current_parent_producer","spec.retained382_producer").replaceAll("spec.limits.parent_regular_files","spec.limits.retained382_regular_files").replaceAll('spec.paths.archive==="original/current382-primary.zip"','spec.current_parent_producer.whole_retained382_member==="original/current382-primary.zip"').replaceAll("spec.paths.current_primary_binding","spec.paths.retained382_primary_binding").replaceAll("scope.prior_native_costs","{attempts:1,wall_seconds:154,cpu_seconds:141}");
  eq(segment(v,oldMarker,endMarker,"new historical382 block")+endMarker,expected,"whole382 history changes only explicit virtual-role projections");
  has(v,"{\nconst p=spec.retained382;\n"+expected+"\n}","382 p binding remains in its own lexical block");
  const old378=segment(ov,"const p=spec.retained378;","const p=spec.retained_companion;","old378 block");
  const new378=segment(v,"const p=spec.retained378;","const p=spec.retained_companion;","new378 block");
  eq(new378,old378.replace("same(failureAuthority.charged_prior_native_costs,scope.prior_native_costs,","same(failureAuthority.charged_prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},").replace("same(scope.retry_history.charged_prior_native_costs,scope.prior_native_costs,","same(scope.retry_history.charged_prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},").replace("spec.current_parent_producer.whole_retained378_member","spec.retained382_producer.whole_retained378_member"),"complete378 history retains1/154/141 with only the nested route update");
  const decStart='const native=text(I.native_decoder,',decEnd='const materialization=safeAbs(I.runner_temp)?{';
  eq(segment(v,decStart,decEnd,"new original transport reader"),segment(ov,decStart,decEnd,"old original transport reader"),"complete native67 and two-original transport reconstruction remains literal");
  for(const guard of [
    '(actualPathsObserved||e.terminal_outcome==="FAILURE")',
    'const materialization=safeAbs(I.runner_temp)?{',
    'req(materialization!==null,"Present native binding has an observed original runner root")',
    'const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;',
    'req(nativeReady&&completeNative67&&parentNative!==null&&acceptance!==null&&attempt!==null&&attemptMarker!==null,',
    'req(source!==null&&hostFailure===null&&completeCustody&&primary!==null,',
    'c.whole_current385_verified===true&&c.exact_runtime_archive_verified===true',
    'same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},'
  ])has(v,guard,"strict success/failure guard "+guard);
  has(v,'same(attempt.current_retry_native_history,scope.retry_history385,',"attempt exact additive385 history");
  has(v,'same(acceptance.current_retry_native_history,scope.retry_history385,',"acceptance exact additive385 history");
  has(v,'same(attempt.prior_native_history,scope.retry_history,',"attempt exact old378 history");
  has(v,'same(acceptance.prior_native_history,scope.retry_history,',"acceptance exact old378 history");
  has(v,'same(attempt.prior_native_costs,scope.prior_native_costs,',"attempt current cumulative prior");
  has(v,'same(acceptance.prior_native_costs,scope.prior_native_costs,',"acceptance current cumulative prior");
  const copy=JSON.parse(v.split("\n").find(l=>l.startsWith(" const keys=[")).trim().slice("const keys=".length,-1));
  const nativeCopy=/keys\(copy,(\[[^\n]+\]),"Literal recovery385 Foundation-copy fields"\)/.exec(I.native_reader.body);
  need(nativeCopy!==null,"closed matching native copy-field guard");
  eq(copy.slice().sort(),JSON.parse(nativeCopy[1]).sort(),"native and outer exact43-field bijection");
  need(copy.length===43&&new Set(copy).size===43,"exact43 unique copy fields");
  const host=t.fixed.host_source.body,pa=host.indexOf('        copy = {"schema":'),pz=host.indexOf('"native_acceptance_claimed":False}',pa);
  need(pa>=0&&pz>pa,"literal producer copy constructor");
  const producerKeys=[...host.slice(pa,pz+'"native_acceptance_claimed":False}'.length).matchAll(/"([^"]+)"\s*:/g)].map(m=>m[1]);
  eq([...producerKeys,"source_commit","base_commit","run_id","attempt","job_id"].sort(),copy.slice().sort(),"literal producer/outer43 fields exactly");
  for(const k of ["retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"])has(v,"r."+k,"new closed382 copy role "+k);
  has(v,"current_native_prior_attempts:2","current binding expected cumulative2");
  has(v,"r.current_native_prior_attempts===2","current copy cumulative2");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])has(v,'for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(r[k],e[k]',"copy exact current execution role "+k);
  for(const x of ["ANCESTRY3_RECOVERY385_SOURCE","ANCESTRY3_RECOVERY385_CUSTODY","ANCESTRY3_RECOVERY385_HOST_FAILURE"]){has(v,'marker("'+x+'")',"current reader marker "+x);has(host,'"'+x+' ',"literal current writer marker "+x);}
  has(v,"s.selected_files===32","exact current source32 comparison");
  has(v,"spec.source_files.length===29&&spec.source_preflight_count===32","exact29+3 source closure");
  has(v,'primary.name==="critical-ancestry3-recovery385-"+e.run_id+"-"+e.attempt',"current output artifact namespace");
  has(v,"primary.id!==p.artifact.id&&primary.id!==spec.retained382.artifact.id&&primary.id!==spec.retained378.artifact.id","current output differs from physical and virtual parents");
  has(v,'mathematical_admission:false,current_project_object_admission:false',"outer cannot award mathematical credit");
  has(v,'native_full_originals_require_separate_verifier:"effccb8c08c099b07098a923531e3070ae9e0e5b"',"bridge names matching uninvoked native verifier");
  has(v,'host_actual_output_review:null',"outer result avoids self-referential actual review hash");
  has(A.recipe.body,"Git blob SHA STRING, not a record object","recipe requires saved outer-review SHA string");
  has(A.recipe.body,"Unobserved fields on pre-native FAILURE remainNULL","recipe prohibits synthetic paths");
  eq(C.charged_prior,scope.prior_native_costs,"contract new cumulative prior");
  eq(C.scope,{modules:3,full_endpoints:6,arguments:27,native_stages:9,native_originals:67,separate_originals:2,source_preflight:32,copy_fields:43,initial_context:[1,8],final_context:[4,11]},"contract exact unchanged native scope and new transport shape");
  eq(C.physical_input,17987990899,"contract physical385");
  eq(C.virtual_closed_inputs,[17985147567,17982840804,17981385223],"contract virtual ancestry");
  eq(norm(C.reader),norm(K.reader.record),"contract current reader");
  eq(norm(C.template),norm(K.template.record),"contract current template");
  eq(norm(C.native_reader),norm(I.native_reader.record),"contract matching native reader");
  eq(norm(C.native_template),norm(I.native_template.record),"contract matching native template");
  need(C.actual_invocations===0&&C.native_invocations===0&&C.decoder_invocations===0&&C.mathematical_admission===false,"contract source-only operation boundary");
  eq(C.unchanged_decoders,{generic:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",separate:"065a09909b05da35a0b5f8e36ac347858bde07e8"},"both exact existing decoders unchanged");
  return {schema:"p196-strip-recovery385-outer-actual-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_NO_SELECTED_CORRECTION",check_count:checks.length,checks,
    reader:norm(K.reader.record),template:norm(K.template.record),contract:norm(A.contract.record),recipe:norm(A.recipe.record),
    construction:norm(A.construction.record),full_pairs:2,reader_stages:39,reader_positions:41,
    physical_artifact:17987990899,virtual_artifacts:[17985147567,17982840804,17981385223],charged_prior:{attempts:2,wall_seconds:171,cpu_seconds:144},native_originals:67,separate_originals:2,current_null_slots:15,
    native_reader_authorship_disclosed:true,nonoperative_labels:"Several inherited check descriptions still name older counts or382, while their semantic comparisons select current29/32 and2/171/144. No effect on acceptance conditions.",
    operations:{author235_reproductions:0,builder_invocations:0,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,provider_original_requests:0,archive_requests:0,ref_mutations:0,synthetic_actual_fixtures:0}};
}