function reviewActual395CompletedGenericModule(input,U){
 const checks=[];const need=(v,m)=>{if(!v)throw Error("Actual395 completed generic module: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const data=(role,json=true)=>{const p=input[role];need(p&&typeof p.body==="string","Complete body "+role);U.assertIdentity(U.rawIdentity(U.utf8Encode(p.body,33554432)),norm(p.record),role);return json?(["outer","native"].includes(role)?JSON.parse(p.body):U.parseLosslessJSON(p.body).value):p.body;};
 const outer=data("outer"),native=data("native"),attempt=data("attempt"),scope=data("scope"),source=data("source",false),audit=data("audit",false);
 const execution={source_commit:"272c83055083a19e0302ecfdd218ac70cd1200e1",base_commit:"be86617ba671ac9cda272478a66f5ad9c30fbb6a",run_id:52152918145,job_id:161267797124,attempt:1,terminal_outcome:"FAILURE"};
 same(outer.execution,execution,"Exact completed failure execution");const {terminal_outcome,...nativeExecution}=execution;same(native.execution,nativeExecution,"Native evidence exact five-field execution");
 need(outer.native_verifier_ready===true&&outer.complete_custody===true,"Complete current custody and original bridge");
 need(outer.original_log_acquisition_requests===1&&outer.current_output_archive_body_requests===0&&outer.current_output_archive_bodies_held===false,"One saved original LOG; current artifact body remains unrequested");
 need(native.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"&&native.full_component_admission===false,"Whole failed batch has no admission");
 same(native.attempted_native_stages,["01-compile","02-replay","03-audit","04-compile"],"Exactly first successful triple then second failed compile");
 const module="P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction",row=scope.targets[0],accepted=attempt.accepted_fresh_modules[module];
 need(row.module===module&&Object.keys(attempt.accepted_fresh_modules).join()===module,"One completed fresh module only");
 same(norm(input.source.record),norm(row.source),"Exact compiled selected sourcee1d7");
 need(norm(input.source.record).computed_git_blob==="e1d7e71578482e4251fc76b3af336f5c704f2ded","Exact repaired generic source");
 same(norm(input.audit.record),norm(row.audit),"Exact unchanged full audit");
 const s1=data("compile"),s2=data("replay"),s3=data("audit_result"),s4=data("failed_result"),p4=data("failed_process");
 for(const [name,s]of [["compile",s1],["replay",s2],["audit",s3]]){
  need(s.status==="PASS"&&s.process.status==="PASS"&&s.process.returncode===0&&s.error===null,"Genuine successful "+name);
  need(s.process.raw_streams_complete===true&&s.process.warning_seen===false&&s.process.timed_out===false&&s.process.cleanup_error===null,"Complete clean process "+name);
  need(s.module===module&&s.canonical_replay_key===null&&s.ledger_written===false&&s.trace_synthesized===false,"Exact module and zero synthesized data "+name);
 }
 same(s1.context_after,s2.context_before,"Compile object is replay input");same(s2.context_before,s2.context_after,"Replay preserves entire context");
 same(s2.context_after,s3.context_before,"Audited context is replay output");same(s3.context_before,s3.context_after,"Audit preserves entire context");
 need(Object.keys(s3.context_after).length===10&&Object.keys(s3.context_after).filter(p=>p.endsWith(".olean")).length===3,"Actual completed epoch3 objects10 files");
 same(accepted.object,s3.context_after[row.context_object],"One exact compile/replay/audit object");
 same(accepted.full_statements,row.full_statements,"Every public statement retains all explicit inputs");
 need(accepted.full_statements.length===3&&accepted.primary_explicit_arguments===10&&accepted.supplemental_explicit_arguments===0,"Exactly3 full endpoints10 arguments");
 for(const [index,statement] of accepted.full_statements.entries()){need(source.includes(statement.public_header),"Literal source public header "+statement.endpoint);need(audit.includes(statement.full_block),"Literal full imported audit "+statement.endpoint);need(statement.explicit_arguments===[5,5,0][index],"Exact full explicit arguments "+statement.endpoint);}
 const axioms=["Classical.choice","Quot.sound","propext"];
 for(const endpoint of accepted.endpoints){same(accepted.observed_axioms[endpoint],axioms,"Allowed audited axioms "+endpoint);same(accepted.source_observed_axioms[endpoint],axioms,"Allowed source axioms "+endpoint);}
 same(accepted.observed_axioms,s3.observed_axioms,"Whole accepted axiom map matches genuine audit");
 need(s4.status==="FAILED"&&s4.process===null&&s4.context_after===null&&s4.observed_axioms===null,"Failed second result preserves its missing acceptance fields");
 need(p4.status==="FAILED"&&p4.returncode!==0,"Second original process genuinely failed");
 need(attempt.last_started_stage==="04-compile"&&attempt.completed_prefix_requires_separate_root_and_peer_admission===true,"Explicit separate completed-prefix admission requirement");
 need(Object.keys(attempt.present_fresh_objects).join()===module,"No failed actual196 wrapper object credit");
 const costs=attempt.native_costs;
 same(attempt.prior_native_costs,{attempts:3,cpu_seconds:152,wall_seconds:201},"Prior failed attempts remain charged");
 const lex=x=>{need(x&&x[U.NUMBER_TAG]==="decimal-or-exponent"&&/^[0-9]+\.[0-9]+$/.test(x.source),"Exact positive decimal lexeme");return x.source;};
 const wall=lex(costs.current_wall_seconds),cpu=lex(costs.current_measured_child_cpu_seconds);
 const ceil=s=>{const [a,b]=s.split(".");return Number(BigInt(a)+(/[1-9]/.test(b)?1n:0n));};
 const current={attempts:1,wall_seconds:ceil(wall),cpu_seconds:ceil(cpu)},cumulative={attempts:4,wall_seconds:201+current.wall_seconds,cpu_seconds:152+current.cpu_seconds};
 same(current,{attempts:1,wall_seconds:30,cpu_seconds:5},"Exact positive ceilings of current original measurements");
 same(cumulative,{attempts:4,wall_seconds:231,cpu_seconds:157},"Cumulative native history without reset");
 same(attempt.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Original finite native group unchanged");
 const paths=[...Object.keys(scope.parent391.accepted_context),row.context_source,row.context_object,row.context_audit];
 need(paths.length===8&&new Set(paths).size===8&&paths.every(p=>Object.prototype.hasOwnProperty.call(s3.context_after,p)),"Exact accepted391 five files plus completed generic source/object/audit projection");
 const context=Object.fromEntries(paths.map(p=>[p,norm(s3.context_after[p])]));
 return {schema:"p196-root179-actual395-completed-generic-module-checks-v1",status:"PASS_EXACT_COMPLETED_GENERIC_MODULE_ONLY",checks,check_count:checks.length,execution,module,full_endpoints:accepted.endpoints,full_statements:accepted.full_statements,source:norm(accepted.source),audit:norm(row.audit),object:norm(accepted.object),original_completed_context:s3.context_after,accepted_context:context,accepted_context_files:8,accepted_context_objects:3,observed_axioms:accepted.observed_axioms,current_measured_cost_lexemes:{wall_seconds:wall,measured_child_cpu_seconds:cpu},current_conservative_debit:current,cumulative_conservative_debit:cumulative,remaining_native_budget:{wall_seconds:1200-cumulative.wall_seconds,cpu_seconds:1200-cumulative.cpu_seconds},failed_stage:"04-compile",failed_source:scope.targets[1].source,full_component_admission:false,global_p196_proof:false,new_endpoint_credit:3,new_project_object_credit:1,prior_accepted_endpoints:308,resulting_accepted_endpoints:311,independent_peer_review_pending:true,additional_native_processes:0,additional_original_requests:0};
}