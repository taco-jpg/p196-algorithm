function verifyActual356CompletedPrefix(I,U){
 const checks=[],req=(v,m)=>{if(!v)throw Error("Actual356 scoped prefix: "+m);checks.push(m);};
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const pair=(x,label)=>{req(x&&typeof x.body==="string",label+" complete body");U.assertIdentity(U.rawIdentity(U.utf8Encode(x.body,33554432)),norm(x.record),label);checks.push(label+" exact whole bytes");return U.parseLosslessJSON(x.body).value;};
 const a=pair(I.actual_input,"reviewed actual input"),r=pair(I.actual_result,"completed actual result"),h=pair(I.host_result,"genuine host review");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(I.actual_verifier.body)),norm(I.actual_verifier.record),"literal actual verifier");
 req(norm(I.actual_verifier.record).computed_git_blob==="94b84f5b76c5e43b653a4d0c45723ee695cc0bb1","Reuses exact independently reviewed native verifier");
 req(I.actual_verifier_invocations===1&&I.reinvoke_actual_verifier===false,"Completed verifier result is reused without another invocation");
 req(norm(I.actual_input.record).computed_git_blob==="29ad7443debdfd7a4d66c607304ad6e477288ee5"&&norm(I.actual_result.record).computed_git_blob==="1eacb94b71f603213dcb3d11f81951818201d9b4","Exact current input/result pair");
 req(norm(I.host_result.record).computed_git_blob==="7ad0c84911f7266675344394022a8c05720c9058","Exact successful current host review");
 req(r.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"&&r.full_component_admission===false,"Whole three-module failure is not relabelled");
 req(h.status==="PASS_GENUINE_CURRENT_REMAINING3_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&h.native_admission===false,"Host authentication is separate from mathematical admission");
 const e=a.external_expected;
 for(const [k,v]of Object.entries({source_commit:"6e03a9fe4ce0df4ab5305b6d099558fea7a935a1",base_commit:"f8936d759fe30c5eb492009b4cd2d69f56abbeb4",run_id:52091623705,job_id:161071555573,attempt:1}))req(e[k]===v&&r.execution[k]===v&&h.execution[k]===v,"Exact original execution "+k);
 req(e.terminal_outcome==="FAILURE"&&h.execution.terminal_outcome==="FAILURE","Original terminal failure retained");
 req(e.host_actual_output_review===norm(I.host_result.record).computed_git_blob,"Native verification bound to actual host review");
 req(r.raw_file_count===64&&Object.keys(a.raw_files).length===64,"Only64 genuine native members");
 same(norm(r.original_log_record),norm(h.original_log),"Same original LOG across completed reviews");
 const s=pair(a.fixed_scope,"literal original scope");
 req(norm(a.fixed_scope.record).computed_git_blob==="4ef858ad7e38f75c9e71d2b817b686a5e106c863","Literal remaining3 source scope");
 const ts=s.targets;
 req(ts.length===3,"Three original targets preserved");
 const names=["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate","P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn"];
 same(ts.slice(0,2).map(x=>x.module),names,"Exactly first two completed targets");
 same(Object.keys(r.diagnostic_accepted_fresh_modules).sort(),names.slice().sort(),"Diagnostic accepted map has only two completed modules");
 const originals={};
 function original(name){
  req(a.raw_files[name]&&e.raw_file_records[name],"Genuine original exists "+name);
  const f=a.raw_files[name],b=U.decodeCanonicalBase64(f.base64);
  U.assertIdentity(U.rawIdentity(b),norm(f.record),name);
  same(norm(f.record),norm(e.raw_file_records[name]),"External raw record "+name);
  same(norm(f.record),norm(r.raw_records[name]),"Completed verifier original "+name);
  const raw=U.utf8Decode(b);originals[name]={record:norm(f.record),body:raw};return name.endsWith(".json")?U.parseLosslessJSON(raw).value:raw;
 }
 const stages={},objects={},endpoints=[],statements=[],axioms={};
 for(let n=1;n<=9;n++){const kind=["compile","replay","audit"][(n-1)%3],key=String(n).padStart(2,"0")+"-"+kind;stages[key]=original("stage-results/"+key+".json");}
 const attempt=original("attempt-result.json");
 for(let i=0;i<2;i++){
  const t=ts[i],native=r.diagnostic_accepted_fresh_modules[t.module];
  const seq=["compile","replay","audit"].map((k,j)=>String(3*i+j+1).padStart(2,"0")+"-"+k),triple=seq.map(k=>stages[k]);
  same(native.full_statements,t.full_statements,"All exact full statements "+t.module);
  same(native.endpoints,t.endpoints,"All full endpoints "+t.module);
  same(norm(native.source),norm(t.source),"Exact mathematical source "+t.module);
  for(let j=0;j<3;j++){
   const q=triple[j],p=original("stages/"+seq[j]+"/process-result.json");
   req(q.status==="PASS"&&q.kind===["compile","replay","audit"][j]&&q.module===t.module,"Complete stage "+seq[j]);
   same(q.process,p,"Exact process original "+seq[j]);
   req(p.returncode===0&&p.status==="PASS"&&p.timed_out===false&&p.warning_seen===false&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true,"Clean strict process "+seq[j]);
   req(p.cleanup_error===null&&p.failure===null&&p.interrupted_signal===null,"No cleanup failure or interrupt "+seq[j]);
   req(q.canonical_replay_key===null&&q.ledger_written===false&&q.trace_synthesized===false,"No synthetic canonical record "+seq[j]);
   if(j>0)same(q.context_before,triple[j-1].context_after,"Same complete epoch "+seq[j]);
   if(j>0)same(q.context_before,q.context_after,"Replay/audit preserves complete context "+seq[j]);
   same(norm(q.context_before[t.context_source]),norm(t.source),"Exact source in stage "+seq[j]);
   same(norm(q.context_before[t.context_audit]),norm(t.audit),"Exact audit in stage "+seq[j]);
  }
  const c=triple[0],rp=triple[1],au=triple[2];
  req(!Object.prototype.hasOwnProperty.call(c.context_before,t.context_object),"New source object absent before its compile");
  const added=Object.keys(c.context_after).filter(k=>!Object.prototype.hasOwnProperty.call(c.context_before,k));
  same(added,[t.context_object],"Compile adds only exact new object "+t.module);
  for(const k of Object.keys(c.context_before))same(c.context_before[k],c.context_after[k],"Compile preserves "+t.module+" "+k);
  same(c.context_after[t.context_object],rp.context_before[t.context_object],"Official replay uses exact compiled object "+t.module);
  same(native.object,au.context_after[t.context_object],"Full imported audit uses accepted same object "+t.module);
  same(c.observed_axioms,au.observed_axioms,"Source and full audit exact axiom maps "+t.module);
  same(native.observed_axioms,au.observed_axioms,"Accepted diagnostic axiom map "+t.module);
  same(Object.keys(au.observed_axioms).sort(),t.endpoints.slice().sort(),"All endpoints audited "+t.module);
  for(const ep of t.endpoints)req(au.observed_axioms[ep].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"Only allowed axioms "+ep);
  objects[t.module]=norm(native.object);axioms[t.module]=native.observed_axioms;
  endpoints.push(...native.endpoints);statements.push(...native.full_statements);
 }
 req(endpoints.length===4&&statements.length===4&&statements.reduce((n,x)=>n+x.explicit_arguments,0)===42,"Exact two modules four endpoints42 arguments");
 const pending=ts[2],seven=stages["07-compile"],eight=stages["08-replay"],nine=stages["09-audit"],six=stages["06-audit"];
 req(seven.status==="PASS"&&eight.status==="PASS"&&nine.status==="FAILED","Third source/replay passed and imported audit failed");
 same(seven.context_before,six.context_after,"Third compile starts after completed prefix");
 same(seven.context_after,eight.context_before,"Pending object exact compiled/replay epoch");
 same(eight.context_before,eight.context_after,"Pending replay changes no context file");
 same(nine.context_before,eight.context_after,"Failed audit starts with exact replayed context");
 req(nine.context_after===null&&nine.process===null,"No missing failed audit outcome synthesized");
 const rawError=original("stages/09-audit/stdout.bin"),failureProcess=original("stages/09-audit/process-result.json");
 req(rawError.includes("unknown namespace 'ZeroGapGrowingNineCorridorFirstDeparture'")&&rawError.includes("unknown namespace 'ZeroGapGrowingNineMirrorTailForcesHighCut'"),"Original two namespace errors retained");
 req(failureProcess.returncode===1&&failureProcess.timed_out===false,"Concrete audit elaboration failure without timeout");
 req(!Object.prototype.hasOwnProperty.call(attempt.accepted_fresh_modules,pending.module),"Pending third module not admitted");
 same(attempt.accepted_fresh_modules,r.diagnostic_accepted_fresh_modules,"Original attempt retains the exact completed map");
 const before=six.context_after,excluded=[pending.context_source,pending.context_audit],projected=Object.fromEntries(Object.entries(before).filter(([k])=>!excluded.includes(k)));
 req(Object.keys(before).length===88&&Object.keys(before).filter(k=>k.endsWith(".olean")).length===33,"Genuine post-six epoch33/88");
 req(excluded.every(k=>Object.prototype.hasOwnProperty.call(before,k)),"Only pending source/audit are projection omissions");
 req(Object.keys(projected).length===86&&Object.keys(projected).filter(k=>k.endsWith(".olean")).length===33,"Accepted-only projection33/86");
 req(Object.keys(eight.context_after).length===89&&Object.keys(eight.context_after).filter(k=>k.endsWith(".olean")).length===34,"Separate provisional full epoch34/89");
 same(norm(eight.context_after[pending.context_object]),{bytes:14029144,computed_git_blob:"3840a85245f47c491d7218bfc60d121015e8277a",sha256:"e37d7de92af25f4703a2261b21eab0428302fb06152f4930b630b048c680a16f"},"Exact replayed candidate for audit-only repair");
 same(attempt.retry_cumulative_costs,r.retry_cumulative_costs,"All original cumulative debits retained");
 const lex=x=>x&&typeof x==="object"&&x.$p196_json_number?x.source:String(x);
 req(lex(attempt.retry_cumulative_costs.cumulative_charged_wall_seconds)==="999.463269979"&&lex(attempt.retry_cumulative_costs.cumulative_charged_cpu_seconds)==="893.140388","Exact original cumulative wall/CPU lexemes");
 req(I.next_conservative_debit.wall_seconds===1000&&I.next_conservative_debit.cpu_seconds===894,"No retry budget refund or reset");
 req(I.original_log_requests===1&&I.original_output_archive_requests===0,"One closed LOG request and no output archive acquisition");
 return {schema:"p196-root179-actual356-completed-prefix-review-v1",status:"PASS_ROOT_COMPLETED_PREFIX_PENDING_INDEPENDENT",execution:r.execution,whole_three_module_batch:"FAILED",independent_actual_review:null,accepted_endpoint_counter_before:296,candidate_endpoint_counter_after:300,new_modules:names,full_endpoints:endpoints,full_statements:statements,explicit_arguments:42,native_stages:6,objects,observed_axioms:axioms,original_post_six_context:before,accepted_context_projection:projected,projection_omissions:excluded.map(path=>({path,record:before[path]})),original_provisional_post_eight_context:eight.context_after,provisional_object:{module:pending.module,record:norm(eight.context_after[pending.context_object]),source:pending.source,audit:pending.audit,full_statements:pending.full_statements,status:"SOURCE_AND_OFFICIAL_SAME_OBJECT_REPLAY_PASS_FULL_AUDIT_PENDING",source_replay_reruns_required:0},original_records:Object.fromEntries(Object.entries(originals).map(([k,v])=>[k,v.record])),prior_native_costs:attempt.retry_cumulative_costs,next_conservative_debit:I.next_conservative_debit,current_group_limit:{wall_seconds:1200,cpu_seconds:1200},host_review:I.host_result.record,actual_verifier:I.actual_verifier.record,actual_verifier_input:I.actual_input.record,actual_verifier_result:I.actual_result.record,raw_originals_index:I.raw_originals_index,checks,check_count:checks.length,original_log_requests:1,original_log_status:"CLOSED",current_output_archive_requests:0,binary_objects_custody:"ARTIFACT_ONLY",native_processes_by_this_review:0,repeated_old_verification_suites:0,canonical_ledger_entries_added:0,p196:"UNRESOLVED"};
}
