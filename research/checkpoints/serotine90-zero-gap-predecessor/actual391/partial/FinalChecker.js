function reviewActual391CompletedFirstModule(input,U){
 const checks=[];const need=(v,m)=>{if(!v)throw Error("Actual391 first module: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const data=(role,json=true)=>{const p=input[role];need(p&&typeof p.body==="string","Complete body "+role);U.assertIdentity(U.rawIdentity(U.utf8Encode(p.body,33554432)),norm(p.record),role);return json?(["outer","native"].includes(role)?JSON.parse(p.body):U.parseLosslessJSON(p.body).value):p.body;};
 const outer=data("outer"),native=data("native"),attempt=data("attempt"),scope=data("scope"),source=data("source",false),audit=data("audit",false);
 const execution={source_commit:"8eeec09affc1ce6e3ba23b691bc885a7693ae6a0",base_commit:"1144aeb486e74ad46c410db23f5b4f935ec59fb4",run_id:52146486255,job_id:161247227159,attempt:1,terminal_outcome:"FAILURE"};
 same(outer.execution,execution,"Exact completed failure execution");const {terminal_outcome,...nativeExecution}=execution;same(native.execution,nativeExecution,"Native evidence exact five-field execution");
 need(outer.native_verifier_ready===true&&outer.complete_custody===true,"Complete current custody and original bridge");
 need(outer.original_log_acquisition_requests===1&&outer.current_output_archive_body_requests===0&&outer.current_output_archive_bodies_held===false,"One saved original LOG; current artifact body remains unrequested");
 need(native.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"&&native.full_component_admission===false,"Whole failed batch has no admission");
 same(native.attempted_native_stages,["01-compile","02-replay","03-audit","04-compile"],"Exactly first successful triple then second failed compile");
 const module="P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor",row=scope.targets[0],accepted=attempt.accepted_fresh_modules[module];
 need(row.module===module&&Object.keys(attempt.accepted_fresh_modules).join()===module,"One completed fresh module only");
 same(norm(input.source.record),norm(row.source),"Exact compiled selected source707537");
 need(norm(input.source.record).computed_git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3","Exact repaired first source");
 same(norm(input.audit.record),norm(row.audit),"Exact unchanged full audit");
 const s1=data("compile"),s2=data("replay"),s3=data("audit_result"),s4=data("failed_result"),p4=data("failed_process");
 for(const [name,s]of [["compile",s1],["replay",s2],["audit",s3]]){
  need(s.status==="PASS"&&s.process.status==="PASS"&&s.process.returncode===0&&s.error===null,"Genuine successful "+name);
  need(s.process.raw_streams_complete===true&&s.process.warning_seen===false&&s.process.timed_out===false&&s.process.cleanup_error===null,"Complete clean process "+name);
  need(s.module===module&&s.canonical_replay_key===null&&s.ledger_written===false&&s.trace_synthesized===false,"Exact module and zero synthesized data "+name);
 }
 same(s1.context_after,s2.context_before,"Compile object is replay input");same(s2.context_before,s2.context_after,"Replay preserves entire context");
 same(s2.context_after,s3.context_before,"Audited context is replay output");same(s3.context_before,s3.context_after,"Audit preserves entire context");
 need(Object.keys(s3.context_after).length===9&&Object.keys(s3.context_after).filter(p=>p.endsWith(".olean")).length===2,"Actual completed epoch2 objects9 files");
 same(accepted.object,s3.context_after[row.context_object],"One exact compile/replay/audit object");
 same(accepted.full_statements,row.full_statements,"Every public statement retains all explicit inputs");
 need(accepted.full_statements.length===2&&accepted.primary_explicit_arguments===12&&accepted.supplemental_explicit_arguments===0,"Exactly2 full endpoints12 arguments");
 for(const statement of accepted.full_statements){need(source.includes(statement.public_header),"Literal source public header "+statement.endpoint);need(audit.includes(statement.full_block),"Literal full imported audit "+statement.endpoint);need(statement.explicit_arguments===6,"Complete six explicit arguments "+statement.endpoint);}
 const axioms=["Classical.choice","Quot.sound","propext"];
 for(const endpoint of accepted.endpoints){same(accepted.observed_axioms[endpoint],axioms,"Allowed audited axioms "+endpoint);same(accepted.source_observed_axioms[endpoint],axioms,"Allowed source axioms "+endpoint);}
 same(accepted.observed_axioms,s3.observed_axioms,"Whole accepted axiom map matches genuine audit");
 need(s4.status==="FAILED"&&s4.process===null&&s4.context_after===null&&s4.observed_axioms===null,"Failed second result preserves its missing acceptance fields");
 need(p4.status==="FAILED"&&p4.returncode!==0,"Second original process genuinely failed");
 need(attempt.last_started_stage==="04-compile"&&attempt.completed_prefix_requires_separate_root_and_peer_admission===true,"Explicit separate completed-prefix admission requirement");
 need(Object.keys(attempt.present_fresh_objects).join()===module,"No failed second or dependent third object credit");
 const costs=attempt.native_costs;
 same(attempt.prior_native_costs,{attempts:2,cpu_seconds:144,wall_seconds:171},"Prior failed attempts remain charged");
 const lex=x=>{need(x&&x[U.NUMBER_TAG]==="decimal-or-exponent"&&/^[0-9]+\.[0-9]+$/.test(x.source),"Exact positive decimal lexeme");return x.source;};
 const wall=lex(costs.current_wall_seconds),cpu=lex(costs.current_measured_child_cpu_seconds);
 const ceil=s=>{const [a,b]=s.split(".");return Number(BigInt(a)+(/[1-9]/.test(b)?1n:0n));};
 const current={attempts:1,wall_seconds:ceil(wall),cpu_seconds:ceil(cpu)},cumulative={attempts:3,wall_seconds:171+current.wall_seconds,cpu_seconds:144+current.cpu_seconds};
 same(current,{attempts:1,wall_seconds:30,cpu_seconds:8},"Exact positive ceilings of current original measurements");
 same(cumulative,{attempts:3,wall_seconds:201,cpu_seconds:152},"Cumulative native history without reset");
 same(attempt.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Original finite native group unchanged");
 const paths=["P196/Foundations/LychrelDigitSums.lean","P196/Foundations/LychrelDigitSums.olean",row.context_source,row.context_object,row.context_audit];
 need(paths.length===5&&new Set(paths).size===5&&paths.every(p=>Object.prototype.hasOwnProperty.call(s3.context_after,p)),"Exact accepted Foundation plus completed first-module source/object/audit projection");
 const context=Object.fromEntries(paths.map(p=>[p,norm(s3.context_after[p])]));
 return {schema:"p196-root179-actual391-completed-first-module-checks-v1",status:"PASS_EXACT_COMPLETED_FIRST_MODULE_ONLY",checks,check_count:checks.length,execution,module,full_endpoints:accepted.endpoints,full_statements:accepted.full_statements,source:norm(accepted.source),audit:norm(row.audit),object:norm(accepted.object),original_completed_context:s3.context_after,accepted_context:context,accepted_context_files:5,accepted_context_objects:2,observed_axioms:accepted.observed_axioms,current_measured_cost_lexemes:{wall_seconds:wall,measured_child_cpu_seconds:cpu},current_conservative_debit:current,cumulative_conservative_debit:cumulative,remaining_native_budget:{wall_seconds:1200-cumulative.wall_seconds,cpu_seconds:1200-cumulative.cpu_seconds},failed_stage:"04-compile",failed_source:scope.targets[1].source,full_component_admission:false,global_p196_proof:false,new_endpoint_credit:2,new_project_object_credit:1,prior_accepted_endpoints:306,resulting_accepted_endpoints:308,independent_peer_review_pending:true,additional_native_processes:0,additional_original_requests:0};
}