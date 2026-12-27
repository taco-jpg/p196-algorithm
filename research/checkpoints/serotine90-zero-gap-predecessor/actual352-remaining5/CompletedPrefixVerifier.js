function verifyActual352CompletedPrefix(I,U){
const checks=[],need=(v,m)=>{if(!v)throw Error(m);checks.push(m);},same=(a,b,m)=>need(U.equalLosslessValues(a,b),m),pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const whole=(p,label)=>{U.assertIdentity(U.rawIdentity(U.utf8Encode(p.body,U.LIMITS.logical_record_bytes)),pin(p.record),label);checks.push(label+" whole original/authored bytes");return JSON.parse(p.body);};
const input=whole(I.actual_input,"genuine bound actual input"),verified=whole(I.actual_result,"saved frozen verifier result"),host=whole(I.host_result,"saved current host boundary result"),scope=U.parseLosslessJSON(input.fixed_scope.body).value,e=input.external_expected;
need(verified.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"&&verified.full_component_admission===false&&verified.check_count===13,"Whole five-module attempt stays failed after13 verified groups");
need(host.status==="PASS_GENUINE_CURRENT_REMAINING5_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&host.check_count===65,"Separate current host custody boundary passed");
same(verified.execution,host.execution&&Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,host.execution[k]])),"One current execution across native and host");
need(e.source_commit==="982838f2e35315ffa940f575189b468228e1fdfc"&&e.run_id===52084367990&&e.job_id===161048305610&&e.attempt===1&&e.terminal_outcome==="FAILURE","Exact failed current execution");
const raw=name=>{const f=input.raw_files[name];need(!!f,"Genuine original exists: "+name);const bytes=U.decodeCanonicalBase64(f.base64);U.assertIdentity(U.rawIdentity(bytes),pin(f.record),name);U.assertIdentity(pin(f.record),pin(verified.raw_records[name]),name+" frozen actual result join");return U.utf8Decode(bytes);};
const val=name=>U.parseLosslessJSON(raw(name)).value;
const attempt=val("attempt-result.json"),before=val("compiler-before-native.json");
need(before.status==="EXACT_VERSION_PASSED"&&before.version===scope.runtime.expected_version,"Strict current R95 compiler observation before accepted prefix");
need(attempt.status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"&&attempt.last_started_stage==="07-compile"&&attempt.completed_stage_records.length===7,"Exactly two completed triples then failed third compilation");
need(attempt.raw_export_errors.length===0&&!Object.hasOwn(input.raw_files,"compiler-after-native.json")&&!Object.hasOwn(input.raw_files,"original18-remaining5-acceptance.json"),"Missing after-compiler and whole-scope acceptance are not fabricated");
const selected=scope.targets.slice(0,2),modules=selected.map(r=>r.module);
same(Object.keys(attempt.accepted_fresh_modules),modules,"Exactly the two completed prefix modules");
need(selected.every(r=>r.endpoints.length===1&&r.full_statements.length===1&&r.full_statements[0].explicit_arguments===18),"Two full18 endpoints,36 explicit arguments");
const accepted={};let lastEpoch=null;
for(let i=0;i<2;i++){
 const row=selected[i],f=attempt.accepted_fresh_modules[row.module],names=["compile","replay","audit"].map((k,j)=>String(3*i+j+1).padStart(2,"0")+"-"+k);
 const stages=names.map(n=>val("stage-results/"+n+".json"));
 for(let j=0;j<3;j++){
  const name=names[j],stage=stages[j],process=val("stages/"+name+"/process-result.json");
  need(stage.status==="PASS"&&stage.module===row.module&&stage.kind===["compile","replay","audit"][j]&&stage.classification==="NEW_SOURCE"&&stage.error===null,"Completed original prefix stage "+name);
  need(process.status==="PASS"&&process.returncode===0&&process.timed_out===false&&process.raw_streams_complete===true&&process.failure===null&&process.warning_seen===false,"Clean actual process "+name);
  same(stage.process,process,"Embedded/separate original process "+name);
  if(lastEpoch!==null)same(stage.context_before,lastEpoch,"Exact current accepted-prefix context chain "+name);
  if(j===0){for(const[p,r]of Object.entries(stage.context_before))same(stage.context_after[p],r,"Compile preserves prior entry "+name+" "+p);need(Object.keys(stage.context_after).length===Object.keys(stage.context_before).length+1,"One new object at "+name);}
  else same(stage.context_after,stage.context_before,"Same entire context through replay/audit "+name);
  lastEpoch=stage.context_after;
  const out=raw("stages/"+name+"/stdout.bin"),err=raw("stages/"+name+"/stderr.bin");
  need(!out.includes("sorryAx")&&!err.includes("sorryAx")&&!/\bwarning\s*:/i.test(out+"\n"+err),"No holes or warnings in accepted prefix "+name);
 }
 need(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Qualified prefix module "+row.module);
 U.assertIdentity(pin(f.source),pin(row.source),"Exact repaired/unchanged source "+row.module);
 same(f.full_statements,row.full_statements,"Complete full18 type and call "+row.module);same(f.endpoints,row.endpoints,"Exact qualified endpoint "+row.module);
 same(f.object,stages[0].context_after[row.context_object],"One freshly compiled object "+row.module);
 same(f.object,stages[1].context_after[row.context_object],"Same kernel-replayed object "+row.module);
 same(f.object,stages[2].context_after[row.context_object],"Same fully audited object "+row.module);
 same(f.observed_axioms,stages[2].observed_axioms,"Complete audited axiom set "+row.module);
 for(const list of Object.values(f.observed_axioms))need(list.every(a=>scope.allowed_axioms.includes(a)),"Only allowed axioms "+row.module);
 same(f,verified.diagnostic_accepted_fresh_modules[row.module],"Independent raw/saved-verifier prefix record "+row.module);
 accepted[row.module]={...f,compile_original:pin(input.raw_files["stage-results/"+names[0]+".json"].record),replay_original:pin(input.raw_files["stage-results/"+names[1]+".json"].record),audit_original:pin(input.raw_files["stage-results/"+names[2]+".json"].record)};
}
need(Object.keys(lastEpoch).length===86&&Object.keys(lastEpoch).filter(p=>p.endsWith(".olean")).length===31,"Genuine complete successful stage06 epoch31/86");
const excluded=scope.targets.slice(2).flatMap(r=>[r.context_source,r.context_audit]),parent={...lastEpoch};
for(const path of excluded){need(Object.hasOwn(parent,path)&&!path.endsWith(".olean"),"Remove only uncompiled target source/audit "+path);delete parent[path];}
need(Object.keys(parent).length===80&&Object.keys(parent).filter(p=>p.endsWith(".olean")).length===31,"Derived accepted-only31/80 subset, no object removed or invented");
const failure=val("stages/07-compile/process-result.json");
need(failure.status==="FAILED"&&failure.returncode===1&&failure.timed_out===false,"Original seventh-stage elaboration failure");
const failText=raw("stages/07-compile/stdout.bin");
need(failText.includes("failed to synthesize")&&failText.includes("Decidable (EarlyHeadFourWordCertificate earlyDigits)")&&failText.includes("sorryAx"),"Exact failed finite-certificate diagnostic quarantined");
need(!Object.hasOwn(accepted,scope.targets[2].module),"Failed certificate module receives no admission");
const cost=attempt.retry_cumulative_costs,lex=x=>typeof x==="number"?String(x):x.source;
const ceil=x=>{const s=lex(x),m=/^(\d+)(?:\.(\d+))?$/.exec(s);need(!!m,"Exact positive decimal budget token "+s);const d=10n**BigInt((m[2]||"").length),n=BigInt(m[1]+(m[2]||""));return Number((n+d-1n)/d);};
need(lex(cost.cumulative_charged_wall_seconds)==="661.508569941"&&lex(cost.cumulative_charged_cpu_seconds)==="604.387132","Original cumulative wall and measured-child CPU decimal lexemes");
const wall=ceil(cost.cumulative_charged_wall_seconds),cpu=ceil(cost.cumulative_charged_cpu_seconds);
need(wall===662&&cpu===605&&scope.retry_budget.cumulative_native_group_caps.wall_seconds===1200&&scope.retry_budget.cumulative_native_group_caps.cpu_seconds===1200,"Ceil662/605 retained against original1200 group cap");
return{schema:"p196-root179-actual352-completed-prefix-checks-v1",status:"TWO_COMPLETED_FULL18_TRIPLES_MATCHED_PENDING_INDEPENDENT_REVIEW",execution:verified.execution,checks,check_count:checks.length,accepted_modules:accepted,full_endpoints:selected.flatMap(r=>r.endpoints),full_statements:selected.flatMap(r=>r.full_statements),explicit_arguments:36,completed_native_stages:6,full_five_module_admission:false,failed_stage:"07-compile",failed_certificate_admitted:false,original_stage06_full_epoch:lastEpoch,derived_accepted_only_parent_epoch:parent,derived_parent_qualification:"Exact31/80 subset of genuine stage06 full31/86; omitted six not-yet-compiled target source/audit files remain in original evidence.",excluded_uncompiled_source_audit_paths:excluded,prior_costs_original:cost,next_conservative_debit:{wall_seconds:wall,cpu_seconds:cpu},remaining_same_group_budget:{wall_seconds:1200-wall,cpu_seconds:1200-cpu},current_measured_child_cpu_original_lexeme:lex(cost.current_measured_child_cpu_seconds),current_attempt_wall_original_lexeme:lex(cost.current_attempt_wall_seconds),output_object_payloads:"ARTIFACT_ONLY_NOT_ACQUIRED",new_native_or_old_proof_runs:0,p196:"UNRESOLVED"};
}