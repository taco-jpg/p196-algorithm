
"use strict";
function checkCritical385RetryComponentSource(I,U){
 const checks=[],req=(ok,label,detail)=>{checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Object.assign(Error(label),{checks});};
 const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k),id=r=>r.computed_git_blob||r.git_blob;
 const pin=r=>({bytes:r.bytes,computed_git_blob:id(r),sha256:r.sha256});
 const canon=x=>JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(y=>JSON.parse(canon(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])));
 const eq=(a,b,label)=>req(canon(a)===canon(b),label);
 const hash=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const whole=(w,label)=>{req(w&&typeof w.body==="string"&&w.record,label+" whole body");if(own(w.record,"git_blob")&&own(w.record,"computed_git_blob"))req(w.record.git_blob===w.record.computed_git_blob,label+" identity aliases agree");U.assertIdentity(hash(w.body),pin(w.record),label);req(true,label+" exact bytes/Git/SHA");return w.body;};
 whole(I.utility,"byte utility");req(id(I.utility.record)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Literal established byte utility");
 const CI=JSON.parse(whole(I.construction_input,"Complete source-construction input")),R=JSON.parse(whole(I.construction_result,"Complete source-construction result")),builder=whole(I.builder,"Complete source builder");
 req(R.status==="SOURCE_ONLY_COMPLETE_UNBOUND_NATIVE_COMPONENT","Construction remains source-only");
 eq(R.operations,{source_construction:1,old_source_gate_invocations:0,proof_gate_reexecutions:0,native_runs:0,provider_requests:0,original_acquisitions:0,actual_verifier_invocations:0,synthetic_observed_fixtures:0,ref_changes:0},"No runtime or old-gate execution claimed");
 const inv=R.inverse,P=inv.pool,body=r=>{const w=P[id(r)];req(!!w,"Complete pooled body "+id(r));return w.body;};
 for(const [k,w]of Object.entries(P)){whole(w,"Inverse pool "+k);req(id(w.record)===k,"Pool key "+k);}
 req(inv.pair_count===22&&inv.stage_count===14&&inv.position_count===14,"Exact22-pair14-stage14-position inverse");
 req(inv.pairs.length===22&&new Set(inv.pairs.map(p=>p.path)).size===22,"Unique complete runtime pairs");
 let stages=0,positions=0;
 for(const p of inv.pairs){
  let current=body(p.before_record);
  for(const st of p.stages){stages++;U.assertIdentity(hash(current),pin(st.before_record),"stage input");req(current===body(st.before_record),"Whole prior stage "+p.path+"/"+st.label);
   let rebuilt=current,last=-1;
   for(const pos of st.positions){positions++;req(Number.isSafeInteger(pos.offset_utf16)&&pos.offset_utf16>=0&&pos.offset_utf16>=last,"Ordered offset "+p.path+"/"+st.label);eq(U.utf8Encode(current.slice(0,pos.offset_utf16),33554432).length,pos.offset_utf8,"Exact UTF8 position "+p.path+"/"+st.label);req(current.slice(pos.offset_utf16,pos.offset_utf16+pos.before.length)===pos.before,"Exact before span "+p.path+"/"+st.label);last=pos.offset_utf16+pos.before.length;}
   for(const pos of [...st.positions].reverse())rebuilt=rebuilt.slice(0,pos.offset_utf16)+pos.after+rebuilt.slice(pos.offset_utf16+pos.before.length);
   U.assertIdentity(hash(rebuilt),pin(st.after_record),"stage output");req(rebuilt===body(st.after_record),"Whole after stage "+p.path+"/"+st.label);
   let reversed=rebuilt,shift=0;const post=[];for(const pos of st.positions){post.push({...pos,after_offset:pos.offset_utf16+shift});shift+=pos.after.length-pos.before.length;}
   for(const pos of post.reverse()){req(reversed.slice(pos.after_offset,pos.after_offset+pos.after.length)===pos.after,"Exact reverse span "+p.path+"/"+st.label);reversed=reversed.slice(0,pos.after_offset)+pos.before+reversed.slice(pos.after_offset+pos.after.length);}
   req(reversed===current,"Lossless inverse "+p.path+"/"+st.label);current=rebuilt;
  }
  U.assertIdentity(hash(current),pin(p.after_record),"pair result");req(current===body(p.after_record),"Whole pair result "+p.path);
 }
 eq(stages,14,"Every positioned stage counted");eq(positions,14,"Every position counted");
 eq(R.runtime,inv.selected,"Construction/runtime inverse exact bijection");req(R.runtime.length===22&&new Set(R.runtime.map(r=>r.path)).size===22,"Runtime22 exact unique paths");
 const rows=Object.fromEntries(R.runtime.map(r=>[r.path,r])),get=p=>body(rows[p].record);
 for(const row of R.runtime){const p=inv.pairs.find(p=>p.path===row.path);eq(pin(p.after_record),pin(row.record),"Publication/runtime pin "+row.path);}
 const oldC=CI.old_runtime["critical_ancestry3.py"],oldS=CI.old_runtime["scope.json"],oldB=CI.old_runtime["run-binding.inactive.json"];
 for(const [p,w]of Object.entries(CI.old_runtime)){whole(w,"Original runtime "+p);const pair=inv.pairs.find(x=>x.path===p);eq(pin(pair.before_record),pin(w.record),"Original inverse binding "+p);}
 req(Object.keys(CI.old_runtime).length===19,"Original19 runtime files complete");
 const C=get("critical_ancestry3.py"),S=JSON.parse(get("scope.json")),B=JSON.parse(get("run-binding.inactive.json")),S0=JSON.parse(oldS.body),B0=JSON.parse(oldB.body);
 eq(pin(R.selected.controller),pin(rows["critical_ancestry3.py"].record),"Selected controller pin");eq(pin(R.selected.scope),pin(rows["scope.json"].record),"Selected scope pin");eq(pin(R.selected.inactive),pin(rows["run-binding.inactive.json"].record),"Selected inactive pin");
 const authorityFile="authority/failed385-retry-authority.original.json",priorScopeFile="authority/ancestry3-retry378-scope.original.json",handoffFile="authority/ancestry3-retry385-handoff.json";
 const A=JSON.parse(get(authorityFile)),H=JSON.parse(get(handoffFile)),H0=JSON.parse(CI.old_runtime["authority/ancestry3-retry378-handoff.json"].body);
 eq(pin(rows[authorityFile].record),pin(CI.current_authority.record),"Whole final385 authority selected");req(id(rows[authorityFile].record)==="2185c8c4624c0083b922b849e1c0d425774fa139","Fixed final Root/peer authority");
 req(get(priorScopeFile)===oldS.body,"Original378 scope body retained literally");
 eq(S.retry_history,S0.retry_history,"Historical378 retry_history literal");eq(S.retry_history385.previous_history,S0.retry_history,"Separate385 history retains old history");
 const prior={attempts:2,wall_seconds:171,cpu_seconds:144},prev={attempts:1,wall_seconds:154,cpu_seconds:141},cur={attempts:1,wall_seconds:17,cpu_seconds:3};
 eq(S.prior_native_costs,prior,"New cumulative conservative2/171/144");eq(S.retry_history.charged_prior_native_costs,prev,"Old history charged1/154/141");eq(S.retry_history385.charged_prior_native_costs,prior,"New history charged2/171/144");eq(S.retry_history385.previous_charged_native_costs,prev,"Previous charge separate");eq(S.retry_history385.current_charged_native_costs,cur,"Current385 charge separate");
 for(const k of Object.keys(prior))eq(prior[k],prev[k]+cur[k],"Additive integer charge "+k);
 eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged finite1200 group");eq(S.retry_history385.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056},"Remaining1029/1056");
 for(const k of ["counts","foundation","foundation_context","foundation_authority","runtime","limits","exporter_limits","output_contract","dependency_closure","paths","helpers","infrastructure"])eq(S[k],S0[k],"Literal fixed native field "+k);
 for(const k of ["future_current_execution","future_carrier_authority","future_foundation_copy"])req(S[k]===null,"Future "+k+" NULL");
 eq(S.targets.map(r=>r.prior_native_attempts),[2,0,0],"Logical row priors2/0/0");eq(S.source_control.selected_source_native_attempts,[0,0,0],"Exact selected bytes unattempted");
 for(let i=0;i<3;i++){if(own(S0.targets[i],"selected_source_native_attempts"))eq(S.targets[i].selected_source_native_attempts,S0.targets[i].selected_source_native_attempts,"Literal explicit selected-byte attempt field "+i);else req(!own(S.targets[i],"selected_source_native_attempts"),"Literal absence of third-row selected-byte field; source_control binds0");}
 req(S.targets.every(r=>r.source_native_acceptance===null),"All native source acceptances absent");
 req(id(S.targets[0].source)==="70753793a21b5387db94a3e9893a549d782b6ec3","Exact finite-case source selected");
 for(let i=0;i<3;i++){
  const r=S.targets[i],old=S0.targets[i],src=get(r.source.path),audit=get(r.audit.path);
  U.assertIdentity(hash(src),pin(r.source),"selected Lean source"+i);req(true,"Complete selected source"+i);
  U.assertIdentity(hash(audit),pin(r.audit),"unchanged audit"+i);req(true,"Complete exact audit"+i);
  for(const k of ["module","audit","imports","endpoints","source_axiom_endpoints","source_print_names","source_axiom_query_status","audit_axiom_endpoints","full_statements","supplemental_statements","audit_examples","audit_example_arities","primary_explicit_arguments","supplemental_explicit_arguments","audit_explicit_arguments","context_source","context_object","context_audit","prior_native_attempts_semantics"])eq(r[k],old[k],"Literal public/interface "+i+"/"+k);
  for(const st of r.full_statements){req(src.split(st.public_header+" := by").length===2,"Unique full public header "+st.endpoint);req(audit.includes(st.full_block)&&audit.includes(st.full_header+st.header_delimiter)&&audit.includes(st.full_call),"Complete unchanged imported caller "+st.endpoint);}
  if(i>0)eq(r,old,"Unchanged later target row"+i);
  eq(H.modules[i].endpoints,H0.modules[i].endpoints,"Handoff full endpoints"+i);eq(H.modules[i].imported_audit,H0.modules[i].imported_audit,"Handoff imported audit"+i);
  req(H.modules[i].source.raw===src,"Handoff/source literal "+i);
  if(i>0)eq(H.modules[i],H0.modules[i],"Unchanged later handoff module"+i);
 }
 req(get(S.targets[0].source.path)===CI.new_source.body,"Literal approved707537 source body");whole(CI.proof_index,"Reused completed proof index");whole(CI.proof_review,"Reused proof source review");whole(CI.proof_inverse,"Reused complete proof inverse");
 const proof=JSON.parse(CI.proof_inverse.body);req(proof.pairs.length===1&&proof.pairs[0].stages.length===1&&proof.pairs[0].stages[0].positions.length===1,"Already sealed one-site proof delta only");
 eq(inv.pairs.find(p=>p.path===S.targets[0].source.path).stages[0].positions[0].before,proof.pairs[0].stages[0].positions[0].before,"Same one-site before");eq(inv.pairs.find(p=>p.path===S.targets[0].source.path).stages[0].positions[0].after,proof.pairs[0].stages[0].positions[0].after,"Same one-site after");
 req(proof.private_hypothesis_changes===0&&proof.public_statement_changes===0&&proof.caller_changes===0,"No private premise/public/caller changes claimed");
 eq(H.modules[0].previous_source,H0.modules[0].source,"Previous failed385 source whole preserved");eq(H.modules[0].original_source,H0.modules[0].original_source,"Original failed378 source whole preserved");
 for(const st of H.stage_plan){const old=H0.stage_plan.find(x=>x.ordinal===st.ordinal);if(st.operation==="strict_source_compile_once"){eq(pin(st.input_source),pin(H.modules.find(r=>r.module===st.module).source.pin),"Compile-plan source pin aligned "+st.ordinal);const a={...st},b={...old};delete a.input_source;delete b.input_source;eq(a,b,"No other compile-plan change "+st.ordinal);}else eq(st,old,"Literal replay/audit plan "+st.ordinal);}
 const firstPath=S.targets[0].source.path;
 for(const row of S.fixed_input_files){const orig=S0.fixed_input_files.find(x=>x.path===row.path);if(row.path===firstPath)eq(pin(row),pin(S.targets[0].source),"Fixed first-source input updated");else eq(row,orig,"Literal fixed input "+row.path);}

 for(const row of S.authority_files){req(own(rows,row.path),"Closed authority path "+row.path);eq(pin(rows[row.path].record),pin(row.record),"Exact authority path pin "+row.path);}
 eq(S.authority_files.slice(0,8),S0.authority_files,"All eight original authority rows literal");eq(S.authority_files.map(x=>x.path).slice(8),[priorScopeFile,handoffFile,authorityFile],"Only three additional authority files");
 req(new Set(S.authority_files.map(x=>x.path.split("/").pop())).size===11,"Original-authority output basenames cannot collide");
 for(const row of S.helpers)eq(pin(rows[row.path].record),pin(row.record),"Literal helper path "+row.path);
 eq(pin(S.source_control.handoff_record),pin(rows[handoffFile].record),"New scope/handoff identity");eq(pin(S.retry_history385.previous_scope_record),pin(rows[priorScopeFile].record),"Historical scope identity");eq(pin(S.retry_history385.authority_record),pin(rows[authorityFile].record),"Current385 authority identity");
 for(const [k,v]of Object.entries(B0))if(v===null)req(B[k]===null,"Current binding external remains NULL "+k);
 req(B.current_native_prior_attempts===2,"Current binding honest prior2");eq(pin(B.controller_record),pin(R.selected.controller),"Inactive controller pin");eq(pin(B.scope_record),pin(R.selected.scope),"Inactive scope pin");
 eq(B.provider_requests_by_component,0,"Component provider requests0");eq(B.accepted_dependency_native_runs,0,"No accepted native repeats");
 eq(B.foundation_authority,B0.foundation_authority,"Same accepted Foundation authority");req(B.state==="INACTIVE_SOURCE_ONLY_REPAIRED_RETRY385_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION","Explicit inactive retry385 state");
 req(A.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&A.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Final genuine385 authority state");
 eq(A.execution,{source_commit:"afa7084c7d15263648989f1bfa33cac1fe71ca31",base_commit:"e80406cae33ab1d325c892db9ed9522a3578b4cd",run_id:52138890328,job_id:161222895195,attempt:1,terminal_outcome:"FAILURE"},"Exact original385 execution");
 eq(A.execution,S.retry_history385.execution,"Scope preserves original385 execution");eq(A.previous_charged_native_costs,prev,"Authority prior charge");eq(A.current_charged_native_costs,cur,"Authority current charge");eq(A.charged_prior_native_costs,prior,"Authority cumulative charge");
 eq(A.measured_cost_lexemes,{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"},"Exact original decimal cost strings");
 eq(A.measured_cost_lexemes,S.retry_history385.measured_cost_lexemes,"Scope exact measured strings");
 const ceil=s=>{req(/^[0-9]+(?:\.[0-9]+)?$/.test(s),"Nonnegative exact decimal "+s);const [n,d=""]=s.split(".");return BigInt(n)+(d&&/[1-9]/.test(d)?1n:0n);};
 eq(String(ceil(A.measured_cost_lexemes.wall_seconds)),"17","Exact integer wall ceiling17");eq(String(ceil(A.measured_cost_lexemes.measured_child_cpu_seconds)),"3","Exact integer CPU ceiling3");
 req(A.charged_cost_derivation.charged_integers_are_measurements===false,"Conservative integer charges never measurements");eq(A.charged_cost_derivation,S.retry_history385.charged_cost_derivation,"Whole derivation preserved");
 req(A.charged_cost_derivation.previous_failed382_added_native_attempts===0&&A.charged_cost_derivation.previous_failed382_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","Pre-native382 qualification retained");
 req(A.native_admission===false&&A.new_proof_credit===0&&A.new_project_object_credit===0,"No failed385 admission or new credit");
 const names=["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review","attempt_result","first_compile_stage","first_compile_process","first_compile_stdout","first_compile_stderr","current_binding","foundation_copy"];
 eq(Object.keys(A.originals).sort(),names.slice().sort(),"All14 complete original wrappers");
 for(const n of names)whole(A.originals[n],"Original385 "+n);
 for(const [name,key,group]of [["attempt_result","attempt-result.json","native_original_records"],["first_compile_stage","stage-results/01-compile.json","native_original_records"],["first_compile_process","stages/01-compile/process-result.json","native_original_records"],["first_compile_stdout","stages/01-compile/stdout.bin","native_original_records"],["first_compile_stderr","stages/01-compile/stderr.bin","native_original_records"],["current_binding","receipts/current-component-binding.json","separate_original_records"],["foundation_copy","receipts/foundation-copy.original.json","separate_original_records"]])eq(pin(A.originals[name].record),pin(A[group][key]),"Original wrapper/index join "+name);
 eq(pin(A.originals.root_failure_review.record),pin(A.root_failure_review_record),"Root review wrapper join");eq(pin(A.originals.independent_failure_review.record),pin(A.independent_failure_review_record),"Independent review wrapper join");
 const root=JSON.parse(A.originals.root_failure_review.body),peer=JSON.parse(A.originals.independent_failure_review.body);
 for(const [name,v]of [["root",root],["peer",peer]]){eq(v.execution,A.execution,"Original "+name+" execution");req(v.native_admission===false&&v.new_endpoint_credit===0,"Original "+name+" denies new admission");eq(v.schema,S.retry_history385[name+"_review_schema"],"Selected "+name+" schema");eq(v.status,S.retry_history385[name+"_review_status"],"Selected "+name+" status");}
 const AP=U.parseLosslessJSON(A.originals.attempt_result.body),attempt=AP.value,stage=U.parseLosslessJSON(A.originals.first_compile_stage.body).value,process=U.parseLosslessJSON(A.originals.first_compile_process.body).value,oldBinding=JSON.parse(A.originals.current_binding.body),oldCopy=JSON.parse(A.originals.foundation_copy.body);
 const lex=v=>typeof v==="object"&&v!==null&&typeof v.source==="string"?v.source:String(v);
 req(AP.source_text===A.originals.attempt_result.body,"Original attempt text unchanged by lossless inspection");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"]){eq(attempt[k],A.execution[k],"Original attempt execution "+k);eq(oldBinding[k],A.execution[k],"Original binding execution "+k);eq(oldCopy[k],A.execution[k],"Original copy execution "+k);}
 eq(attempt.prior_native_costs,prev,"Original385 attempted with prior1/154/141");eq(attempt.prior_native_history,S0.retry_history,"Original385 old378 history literal");
 req(attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&attempt.last_started_stage==="01-compile","Only failed first compile");
 eq(attempt.accepted_fresh_modules,{},"No accepted385 modules");eq(attempt.present_fresh_objects,{},"No present385 objects");
 req(attempt.completed_stage_records.length===1&&attempt.completed_stage_records[0].status==="FAILED","Exactly one failed stage record");
 eq(pin(attempt.completed_stage_records[0].record),pin(A.originals.first_compile_stage.record),"Attempt/stage identity");
 eq(lex(attempt.native_costs.current_wall_seconds),A.measured_cost_lexemes.wall_seconds,"Original exact wall token");
 eq(lex(attempt.native_costs.current_measured_child_cpu_seconds),A.measured_cost_lexemes.measured_child_cpu_seconds,"Original exact CPU token");
 eq(attempt.native_costs.prior_wall_seconds,154,"Original attempt prior wall154");eq(attempt.native_costs.prior_cpu_seconds,141,"Original attempt prior CPU141");
 req(stage.status==="FAILED"&&stage.kind==="compile"&&stage.module===S.targets[0].module,"Original failed compile module");
 req(stage.process===null&&stage.context_after===null&&stage.observed_axioms===null,"Original failed embedded process/context/axioms remain NULL");
 req(process.name==="01-compile"&&process.status==="FAILED"&&process.returncode===1&&process.timed_out===false&&process.raw_streams_complete===true,"Separate original process failure is complete, no timeout");
 eq(pin(oldBinding.controller_record),pin(oldC.record),"Original385 controller23171");eq(pin(oldBinding.scope_record),pin(oldS.record),"Original385 scope2954");
 eq(oldBinding.current_native_prior_attempts,1,"Original binding prior1 retained");eq(oldCopy.current_native_prior_attempts,1,"Original copy prior1 retained");
 eq(pin(oldBinding.foundation_copy_receipt_record),pin(A.originals.foundation_copy.record),"Original binding/copy identity");
 eq(pin(oldBinding.current_carrier_record),pin(A.retained382_record),"Original385 carrier is historical382");eq(pin(oldCopy.current_carrier_record),pin(A.retained382_record),"Original copy carrier is historical382");
 req(id(A.retained382_record)!==id(A.primary_binding_record),"Do not relabel historical382 as new385 output");
 req(A.originals.first_compile_stdout.body.includes("omega could not prove the goal")&&A.originals.first_compile_stdout.body.includes("sorryAx"),"Failed stdout remains diagnostic including sorryAx");
 req(A.originals.first_compile_stderr.body==="","Exact original empty stderr");
 const extract=(t,name,indent)=>{const lines=t.split("\n"),prefix=" ".repeat(indent)+"def "+name+"(",at=lines.findIndex(x=>x.startsWith(prefix));if(at<0)throw Error("Missing Python definition "+name);let end=at+1;while(end<lines.length){const line=lines[end];if(line.trim()&&line.match(/^\s*/)[0].length<=indent&&(/^\s*(?:def|class) /.test(line)))break;end++;}return lines.slice(at,end).join("\n");};
 for(const n of ["local_module","pin","valid_pin","sha_record","exact_paths","validate_prior378","main"])eq(extract(C,n,0),extract(oldC.body,n,0),"Literal retained top-level "+n);
 for(const n of ["__init__","remaining","export","measured_costs","observed_compiler"])eq(extract(C,n,4),extract(oldC.body,n,4),"Literal inherited native method "+n);
 eq(extract(C,"run",4).replace('            "current_retry_native_history": self.scope["retry_history385"],\n',""),extract(oldC.body,"run",4),"Native run unchanged except distinct385 receipt field");
 eq(extract(C,"close_receipt",4).replace('                  "current_retry_native_history": self.scope["retry_history385"],\n',""),extract(oldC.body,"close_receipt",4),"Attempt closure unchanged except distinct385 receipt field");
 req((C.match(/"current_retry_native_history": self\.scope\["retry_history385"\]/g)||[]).length===2,"Both new receipt history fields present exactly once");
 req((C.match(/"prior_native_history": self\.scope\["retry_history"\]/g)||[]).length===2,"Both old receipt history fields literal");
 req(C.includes('validate_prior378(previous_scope, authorities, historical_handoff, previous_handoff)\n        validate_prior385(s, authorities, previous_scope, previous_handoff, handoff)'),"Historical validator then additive385 validator");
 req(C.includes('history = spec["retry_history385"]')&&C.includes('and spec["retry_history"] == history["previous_history"] == previous_scope["retry_history"]'),"Explicit separate history roles enforced");
 req(C.includes(CI.new_validation.body),"Complete selected new validator exact");
 const prep=extract(C,"prepare",4);req(prep.indexOf("validate_prior378(")<prep.indexOf("validate_prior385(")&&prep.indexOf("validate_prior385(")<prep.indexOf("copy_raw ="),"Both histories validated before current copy/native preparation");
 req(C.includes('binding["current_native_prior_attempts"] == 2,')&&C.includes('copy["current_native_prior_attempts"] == s["prior_native_costs"]["attempts"]'),"Current binding and copy prior2 join");
 const specLiteral=C.match(/^SPEC = (.+)$/m);eq(JSON.parse(specLiteral[1]),{bytes:R.selected.scope.bytes,sha256:R.selected.scope.sha256,git_blob:id(R.selected.scope)},"Controller binds exact selected scope");
 req(C.includes('spec["prior_native_costs"] == {"attempts": 2, "wall_seconds": 171, "cpu_seconds": 144}'),"Hard cumulative prior selected");
 req(C.includes('len(self.raw_exporter.completed) == 67')&&S.output_contract.success_raw_members===67,"Native67 export unchanged");
 const success=[];for(const phase of ["before-native","after-native"]){success.push("compiler-"+phase+".json");for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])success.push("stages/compiler-"+phase+"/"+f);}
 for(const n of S.output_contract.native_stage_prefixes){success.push("stage-inputs/"+n+".json","stage-results/"+n+".json");for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])success.push("stages/"+n+"/"+f);}
 success.push(...S.output_contract.extra_native_members);req(success.length===67&&new Set(success).size===67,"Exact native67 success set remains distinct from two host originals");
 req(S.counts.fresh_modules===3&&S.counts.new_full_endpoints===6&&S.counts.explicit_arguments===27&&S.counts.native_stages===9,"Literal3/6/27/9 scope");
 req(S.counts.retained_parent_objects===1&&S.counts.retained_parent_context_files===2&&S.counts.initial_context_objects===1&&S.counts.initial_context_files===8&&S.counts.final_context_objects===4&&S.counts.final_context_files===11,"Strict1/2 to1/8 to4/11 context");
 eq(R.history_roles,{retry_history:"LITERAL_HISTORICAL378_1_154_141",retry_history385:"GENUINE_CURRENT385_ADDITIVE_2_171_144",receipt_prior_native_history:"LITERAL_HISTORICAL378",receipt_current_retry_native_history:"GENUINE_CURRENT385"},"Published output-history contract");
 return {schema:"p196-critical-ancestry3-retry385-component-source-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND",check_count:checks.length,checks,selected:R.selected,counts:S.counts,prior_native_costs:S.prior_native_costs,remaining_native_budget:S.retry_history385.remaining_native_budget,history_roles:R.history_roles,success_native_members:success,extra_host_originals:2,source_native_acceptance:null,current_execution:null,operations:{author_source_gate_invocations:1,source_builder_reexecutions:0,old_proof_gate_reexecutions:0,old_component_gate_reexecutions:0,Python_Lean_native_invocations:0,actual_output_verifier_invocations:0,decoder_invocations:0,provider_or_original_requests:0,synthetic_observed_fixtures:0,ref_changes:0}};
}
