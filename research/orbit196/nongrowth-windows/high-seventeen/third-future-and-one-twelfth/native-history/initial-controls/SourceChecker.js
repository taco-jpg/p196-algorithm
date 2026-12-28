"use strict";
function checkFoundation222ActualControlsSource(I,U){
 const checks=[],need=(v,m)=>{if(!v)throw Error("Foundation222 native controls source: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const hash=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const auth=(w,m)=>{need(w&&typeof w.body==="string","Complete body "+m);U.assertIdentity(hash(w.body),norm(w.record),m);checks.push("Exact identity "+m);return w.body;};
 need(I.schema==="p196-foundation222-native-actual-source-input-v1","Exact complete source input");
 const inv=JSON.parse(auth(I.inverse,"Whole source inverse")),pool={...inv.pool,...I.support_pool};
 for(const[g,w]of Object.entries(pool)){auth(w,"Pooled "+g);need(hash(w.body).computed_git_blob===g,"Exact pooled key "+g);}
 const get=k=>{const r=I.roles[k],w=pool[norm(r).computed_git_blob];need(!!w,"Role exists "+k);U.assertIdentity(hash(w.body),norm(r),k);return w.body;};
 const V=get("reader"),T=JSON.parse(get("template")),C=JSON.parse(get("contract")),R=JSON.parse(get("recipe"));
 const D=get("donor_reader"),DT=JSON.parse(get("donor_template"));
 const H=get("controller"),S=JSON.parse(get("scope")),B=JSON.parse(get("inactive")),A=JSON.parse(get("api")),O=JSON.parse(get("outputContract")),PI=JSON.parse(get("producerIndex")),PR=JSON.parse(get("producerAuthorReview"));
 Function(V);need(true,"Actual reader definition parses without entry invocation");
 need(V.includes("function verifyFoundation222Actual(input, U)"),"Exact new native entry");
 let ns=0,np=0;
 for(const p of inv.pairs){
  let current=pool[norm(p.before).computed_git_blob].body;
  for(const s of p.stages){
   U.assertIdentity(hash(current),norm(s.before),p.role+" before "+s.stage);
   const after=pool[norm(s.after).computed_git_blob].body;let forward=current,backward=after;
   for(const x of [...s.positions].sort((a,b)=>b.before_offset-a.before_offset)){need(forward.slice(x.before_offset,x.before_offset+x.removed.length)===x.removed,"Removed span "+p.role+"/"+s.stage);forward=forward.slice(0,x.before_offset)+x.inserted+forward.slice(x.before_offset+x.removed.length);}
   for(const x of [...s.positions].sort((a,b)=>b.after_offset-a.after_offset)){need(backward.slice(x.after_offset,x.after_offset+x.inserted.length)===x.inserted,"Inverse span "+p.role+"/"+s.stage);backward=backward.slice(0,x.after_offset)+x.removed+backward.slice(x.after_offset+x.inserted.length);}
   need(forward===after&&backward===current,"Complete two-way stage "+p.role+"/"+s.stage);
   for(const x of s.positions){need(U.utf8Encode(current.slice(0,x.before_offset)).length===x.before_utf8_offset,"Before UTF8 coordinate "+p.role);need(U.utf8Encode(after.slice(0,x.after_offset)).length===x.after_utf8_offset,"After UTF8 coordinate "+p.role);}
   current=after;ns++;np+=s.positions.length;
  }
  U.assertIdentity(hash(current),norm(p.after),p.role+" final");same(norm(p.after),norm(I.roles[p.role]),"Selected inverse result "+p.role);
 }
 same(inv.counts,{pairs:4,stages:ns,positions:np,complete_pooled_bodies:Object.keys(inv.pool).length},"Complete inverse totals");
 need(ns===59&&np===92,"Exact 59 stages and92 positioned edits");
 need(inv.construction_history.reader.ordinal===1&&inv.construction_history.reader.status==="SOURCE_CONSTRUCTION_COMPLETE_UNINVOKED","First reader construction retained");
 need(inv.construction_history.assembly_attempts===2&&inv.construction_history.construction_errors.length===1&&inv.construction_history.construction_errors[0].phase==="JAVASCRIPT_DEFINITION_PARSE_BEFORE_BODY_EXECUTION","Original assembly parse error preserved honestly");
 for(const row of I.unchanged_reader_segments){U.assertIdentity(hash(row.body),row.record,row.name);need(D.includes(row.body)&&V.includes(row.body),"Literal retained generic source segment "+row.name);}
 need(I.unchanged_reader_segments.length===6,"Six closed generic process/byte/axiom segments reused");
 need(!/Foundation177|foundation177|NG7|ng7_|RELAXED_WITNESS/.test(V),"No operative donor-specific cohort selector remains");
 for(const[k,v]of Object.entries(I.operations))need(v===0,"Zero authorized source-only operation "+k);
 for(const w of I.runtime_files){const p=pool[norm(w.record).computed_git_blob];need(p&&hash(p.body).computed_git_blob===norm(w.record).computed_git_blob,"Whole selected runtime file "+w.path);}
 need(I.runtime_files.length===19&&new Set(I.runtime_files.map(w=>w.path)).size===19,"Exact complete19 runtime files");
 for(const role of ["controller","scope","inactive"]){same(norm(A.selected[role]),norm(I.roles[role]),"API selected "+role);same(norm(PI.selected[role]),norm(I.roles[role]),"Final source index "+role);same(norm(PR.selected[role]),norm(I.roles[role]),"Sealed author source "+role);}
 need(PI.status==="SEALED_SOURCE_ONLY_AUTHOR857_EXACT_NINE_ENDPOINTS_222_NATIVE_UNRUN"&&PR.status==="AUTHOR857_SOURCE_DATA_INVERSE_PASS_NATIVE_UNRUN","Final producer is sealed; author857 is authenticated without replay");
 need(S.schema==="p196-foundation222-strict-foundation-spec-v1"&&T.schema==="p196-foundation222-actual-input-v1","Exact component and native input schemas");
 same(T.fixed_scope,{body:get("scope"),record:I.roles.scope},"Complete fixed selected scope");
 same(T.fixed_binding_template,{body:get("inactive"),record:I.roles.inactive},"Complete fixed inactive template");
 same(T.source_verifier,I.roles.reader,"Exact template selected native reader");
 need(T.source_entry==="verifyFoundation222Actual(input,U)"&&C.entry===T.source_entry&&R.entry===T.source_entry,"Exact shared actual entry");
 same(C.native_reader,I.roles.reader,"Contract reader pin");same(C.input_template,I.roles.template,"Contract template pin");
 same(R.reader,I.roles.reader,"Recipe reader pin");same(R.template,I.roles.template,"Recipe template pin");same(R.contract,I.roles.contract,"Recipe contract pin");
 for(const key of ["fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer"])same(T[key],DT[key],"Complete historical authority remains literal "+key);
 same(Object.keys(T.external_expected),Object.keys(DT.external_expected),"Exact unchanged22 external bridge fields");
 need(Object.keys(T.external_expected).length===22&&Object.values(T.external_expected).every(x=>x===null)&&T.raw_files===null,"All current original/execution fields remain NULL");
 same(C.external_expected.required_fields,Object.keys(T.external_expected),"Contract complete external bridge");
 same(R.external_expected_required,Object.keys(T.external_expected),"Recipe complete external bridge");
 for(const k of ["current_execution","current_originals","current_host_source","current_carrier","current_admission"])need(C[k]===null,"Current contract field NULL "+k);
 for(const k of ["future_host_framing","future_separate_decoder","current_execution","current_input","current_result"])need(R[k]===null,"Future recipe field NULL "+k);
 same(C.targets,S.targets,"All full source/audit/type records included literally");
 same(C.scope.full_argument_arities,[[32,15,19,29,30,20,20],[29,28]],"Exact222 complete argument rows");
 need(S.targets.length===2&&S.targets.reduce((n,t)=>n+t.endpoints.length,0)===9&&S.targets.reduce((n,t)=>n+t.primary_explicit_arguments,0)===222,"Two modules nine full endpoints222");
 same(S.targets.map(t=>t.primary_explicit_arguments),[165,57],"Exact per-module argument sums");
 same(S.targets.map(t=>t.module),A.target_order.map(t=>t.module),"Frozen module order");
 const byPath=Object.fromEntries(I.runtime_files.map(w=>[w.path,pool[norm(w.record).computed_git_blob].body]));
 let endpoints=0,args=0;
 for(const [ti,t]of S.targets.entries()){
  const source=byPath[t.source.path],audit=byPath[t.audit.path];need(typeof source==="string"&&typeof audit==="string","Full selected texts "+t.module);
  U.assertIdentity(hash(source),norm(t.source),"Literal proof source "+t.module);U.assertIdentity(hash(audit),norm(t.audit),"Literal imported audit "+t.module);
  same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[S.foundation.module],"Foundation-only source import "+t.module);
  same([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module],"Full imported-audit dependency "+t.module);
  same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.source_query_tokens,"Exact source query text "+t.module);
  same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.audit_axiom_endpoints,"Exact full audit query text "+t.module);
  same(t.source_query_tokens.map(q=>t.module+"."+q),t.endpoints,"Every source query resolves to its public endpoint "+t.module);
  same(t.source_axiom_endpoints,t.endpoints,"Complete source map "+t.module);same(t.audit_axiom_endpoints,t.endpoints,"Complete audit map "+t.module);
  need(t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&t.source_query_tokens.length===[7,2][ti],"All-public source query status "+t.module);
  need(t.prior_native_attempts===0&&t.source_native_acceptance===null,"No current target native history "+t.module);
  same(t.audit_example_arities,t.full_statements.map(s=>s.explicit_arguments),"Full audit caller arities "+t.module);
  for(const s of t.full_statements){
   need(source.split(s.public_header+" := by").length===2,"One exact public full header "+s.endpoint);
   need(audit.split(s.full_block).length===2&&audit.split(s.full_header+s.header_delimiter).length===2,"One complete imported caller "+s.endpoint);
   need(s.argument_names.length===s.explicit_arguments&&s.arguments.length===s.explicit_arguments,"Complete explicit binder count "+s.endpoint);
   same(s.arguments.map(a=>a.name),s.argument_names,"Exact binder ordering "+s.endpoint);
   need(s.full_call===s.endpoint+" "+s.argument_names.join(" "),"All explicit caller arguments "+s.endpoint);
   need(s.full_call_resolved_endpoint===s.endpoint&&s.audit_git_blob===norm(t.audit).computed_git_blob,"Full caller target/audit identity "+s.endpoint);
   endpoints++;args+=s.explicit_arguments;
  }
 }
 need(endpoints===9&&args===222,"All nine literal caller interfaces total222");
 same(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Current cohort prior0");
 same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Strict1200 cumulative native group");
 need(S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.one_cpu===true&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3,"Literal finite native resource limits");
 same(S.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Standard permitted axiom set");
 same(C.scope.native_group_caps,S.native_group_caps,"Contract exact group");same(C.scope.prior_native_costs,S.prior_native_costs,"Contract exact prior");same(C.scope.limits,S.limits,"Contract full limits");
 same([S.counts.retained_parent_objects,S.counts.retained_parent_context_files,S.counts.initial_context_objects,S.counts.initial_context_files,S.counts.final_context_objects,S.counts.final_context_files],[1,2,1,6,3,8],"Strict1/2 to1/6 to3/8");
 same(T.qualification.context_progression,[[1,2],[1,6],[3,8]],"NULL template context progression");
 same(Object.keys(B),A.binding.keys,"Exact23 binding field contract");
 need(A.binding.keys.length===23&&A.copy_contract.required_fields.length===30,"Exact binding23 copy30");
 same(C.separate_host_originals.binding_fields,A.binding.keys,"Contract binding keys");same(C.separate_host_originals.copy_contract,A.copy_contract,"Contract copy30");
 same(C.runtime_and_foundation.exact_copied_pair,JSON.parse(get("donor_contract")).runtime_and_foundation.exact_copied_pair,"Only accepted Foundation pair is retained");
 const names=[];for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+f);names.push(n+".json");}
 const stages=[];for(let i=1;i<=6;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];stages.push(n);for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+f);names.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
 names.push(A.output.validation_member,A.output.acceptance_member,A.output.attempt_member);
 need(names.length===49&&new Set(names).size===49,"Derived six triples and two compiler bundles give49");
 same(A.output.native_raw_members,names,"API complete native49 map");same(C.native_output.success_members,names,"Contract complete native49 map");same(O.native_output.native_raw_members,names,"Producer output complete native49 map");
 same(S.output_contract.native_stage_prefixes,stages,"Literal six fresh stage names");
 same(A.output.separate_host_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two separate genuine originals");
 need(C.separate_host_originals.count===2&&C.separate_host_originals.native_raw_members_added===0,"No host originals inserted into native49");
 for(const k of ["host_producer_record","host_binding_export_prefix","host_binding_export_schema","transfer_ids","separate_decoder_record"])need(C.separate_host_originals[k]===null,"Future outer framing remains NULL "+k);
 for(const token of [A.output.validation_member,A.output.acceptance_member,A.output.validation_schema,A.output.acceptance_schema,A.output.acceptance_status,A.output.attempt_schema,A.output.failure_status,A.copy_contract.schema,A.binding.schema,A.binding.active_state,A.binding.supplier_mode])need(V.includes(token)&&H.includes(token),"Exact reader/producer schema or state "+token);
 need(V.includes("expectedSuccess.length===49")&&V.includes("Object.keys(raw).length<=49")&&V.includes("attempted.length===6"),"Native raw/stage gates updated exactly");
 const expectedCounts={fresh_module_count:2,fresh_full_endpoint_count:9,fresh_explicit_arguments:222,fresh_primary_explicit_arguments:222,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:9,fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,final_context_objects:3,final_context_files:8,canonical_ledger_entries_added:0,provider_requests_by_component:0};
 const block=V.slice(V.indexOf("const expectedCounts="),V.indexOf("};",V.indexOf("const expectedCounts="))+2),parsed=Object.fromEntries([...block.matchAll(/([a-z_]+):(\d+)/g)].map(m=>[m[1],Number(m[2])]));
 same(parsed,expectedCounts,"Complete exact acceptance count table");
 for(const[k,v]of Object.entries(expectedCounts))need(H.includes('"'+k+'": '+v),"Literal producer emits acceptance count "+k);
 need(V.includes('r.process===null&&r.context_after===null')&&V.includes('full_component_admission:false')&&V.includes('completed_prefix_requires_separate_root_and_peer_admission===(attempt.failure!==null)'),"Partial native failures retain NULLs and grant no automatic prefix credit");
 need(V.includes("checkAcceptedSourceObservations(f,row,")&&V.includes("checkAcceptedSourceObservations(fresh,row,"),"Both diagnostic and successful accepted maps verify original source/audit observations");
 need(V.includes('source_axiom_query_statuses:targets.map')&&V.includes('source_axiom_query_counts:targets.map'),"Actual result reports all queried sources");
 need(V.includes('only the accepted Foundation')||V.includes('other24 objects and historical epochs are not restored'),"Accepted Foundation-only restoration is explicit");
 need(V.includes('"Both exact compiler observations"')&&V.includes('["before-native","after-native"]'),"Success requires both genuine compiler observations");
 need(V.includes('if(e.terminal_outcome==="FAILURE")')&&V.indexOf('full_component_admission:false')<V.indexOf('Incomplete successful two-module native scope'),"Partial result remains distinct from successful full scope");
 const oldPeer=JSON.parse(get("donor_independent_review"));need(norm(I.roles.donor_independent_review).computed_git_blob==="c5abf0c9d697d33c04a09998bfe75ccc5203a7e5","Closed donor773 source review authenticated without execution");
 need(V.includes('"p196-root179-critical-ancestry3-foundation-authority-v1"'),"Historical Foundation authority schema remains literal");
 need(V.includes("7dd6d64787eaf1dd2145ed4c94cbb958a04af35d")&&V.includes("c79193d7aaa5681b74a0cbef9e34150d2c6cf479"),"Closed source authority and peer successor are selected");
 need(R.invocation_counts.actual===0&&R.invocation_counts.fixture===0&&R.invocation_counts.native===0&&R.invocation_counts.old_source_gate===0,"Recipe has no current or old invocation");
 return{schema:"p196-foundation222-native-actual-source-check-v1",status:"PASS_SOURCE_DATA_FULL_INVERSE_AND_LITERAL_PRODUCER_INTERFACE",selected:{reader:I.roles.reader,template:I.roles.template,contract:I.roles.contract,recipe:I.roles.recipe},counts:{modules:2,full_endpoints:9,explicit_arguments:222,native_stages:6,native_originals:49,separate_originals:2,inverse_pairs:4,inverse_stages:ns,inverse_positions:np},checks,check_count:checks.length,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,provider_original_requests:0,old_source_or_mathematical_gate_invocations:0};
}
