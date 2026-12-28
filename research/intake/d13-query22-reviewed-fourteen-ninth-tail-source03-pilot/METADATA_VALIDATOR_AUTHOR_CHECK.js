function checkPilotIntakeMetadata(I,hash){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>{checks.push({name,pass:!!pass});};
 ck("baseline exact SHA and bytes",eq(hash(I.baseline.text),{sha256:I.baseline.pin.sha256,bytes:I.baseline.pin.bytes}));
 ck("current exact SHA and bytes",eq(hash(I.current.text),{sha256:I.current.pin.sha256,bytes:I.current.pin.bytes}));
 let f=I.baseline.text;for(const e of I.delta.edits){ck("forward exact region "+e.label,f.slice(e.index,e.index+e.old.length)===e.old);f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}
 ck("whole forward exact",f===I.current.text);
 let r=I.current.text;for(const e of [...I.delta.edits].reverse()){ck("inverse exact region "+e.label,r.slice(e.index,e.index+e.new.length)===e.new);r=r.slice(0,e.index)+e.old+r.slice(e.index+e.new.length);}
 ck("whole inverse exact",r===I.baseline.text);
 const target=s=>s.slice(s.indexOf(" for(let i=0;i<completed.length;i++){"),s.indexOf(" return{schema:")-1),allowed=s=>s.slice(s.indexOf(" const allowed=new Set"),s.indexOf(" return{schema:"));
 ck("strict replay audit loop literal",target(I.current.text)===target(I.baseline.text));
 ck("allowed axioms and loop literal",allowed(I.current.text)===allowed(I.baseline.text));
 ck("2928 byte protected slice",eq(hash(target(I.current.text)),{sha256:I.protected.target_loop.sha256,bytes:2928}));
 ck("2998 byte protected slice",eq(hash(allowed(I.current.text)),{sha256:I.protected.allowed_set_and_loop.sha256,bytes:2998}));
 Function("return ("+I.current.text+")");ck("parse only without validator invocation",true);
 const p=I.plan,c=I.current_contract,rt=I.runtime;
 ck("one target three endpoints",p.targets.length===1&&p.endpoint_audit_count===3&&p.targets[0].endpoints.length===3);
 ck("exact current source",eq(p.targets[0].source,c.target.source));
 ck("exact imported audit",eq(p.targets[0].audit,c.target.audit));
 ck("exact current endpoints",eq(p.targets[0].endpoints,c.target.endpoints));
 ck("candidate and tree bound",p.candidate===c.candidate.commit&&p.tree===c.candidate.tree);
 ck("caller full identity dictionary",eq(p.caller,rt.controls.caller));
 ck("selected full identity dictionary",eq(p.selected_context,rt.context));
 ck("exact1/3 native plan and fresh guard",rt.counts.targets===1&&rt.counts.audits===3&&p.guard_label===rt.guard_label_only);
 ck("420 accepted 1020 files 1021 staged 228 imports",rt.counts.accepted_modules===420&&rt.counts.accepted_files===1020&&rt.counts.staged_files===1021&&rt.counts.accepted_imports===228);
 ck("fresh dual operation twice",(I.current.text.split(I.selected_dual_plan.copy_operation_id).length-1)===2&&I.selected_dual_plan.native_guard===p.guard_label);
 ck("fresh adjacent operation twice",(I.current.text.split(I.selected_adjacent_plan.copy_operation_id).length-1)===2&&I.selected_adjacent_plan.native_guard===p.guard_label);
 ck("fresh guard once",(I.current.text.split(p.guard_label).length-1)===1);
 ck("current exact envelope",I.envelope.target_order.length===1&&I.envelope.endpoint_audit_count===3&&I.envelope.status==="BOUND_EXACT_NINTH_TAIL_SOURCE03_PILOT_CALLER");
 ck("native unknown until Root transfer",p.run_id===null&&p.job_id===null&&p.run_bound===false&&p.root_transfer===null&&p.guard_consumed===false);
 ck("three fresh entries unentered",I.state.counts.log===0&&I.state.counts.carrier===0&&I.state.counts.decode===0&&I.state.slots.targets.length===1&&I.state.original_authority===false);
 ck("one log carrier decode ceiling",p.original_budget.terminal_job_log===1&&p.original_budget.maximum_new_carriers===1&&p.original_budget.maximum_new_decodes===1);
 ck("decoder exact unchanged bytes",eq(hash(I.decoder.text),{sha256:I.decoder.pin.sha256,bytes:I.decoder.pin.bytes})&&I.decoder.pin.bytes===6704);
 ck("fixed resource limits",p.strict_controls.cpu_seconds===1200&&p.strict_controls.wall_seconds===1210&&p.strict_controls.address_space_bytes===8589934592&&p.strict_controls.threads===1&&p.strict_controls.object_limit_bytes===33554432);
 ck("old originals remain closed",p.prior_closed_original.all_slots_closed===true&&p.prior_closed_original.original_counts.logs===1&&p.prior_closed_original.original_counts.carriers===0&&p.prior_closed_original.original_counts.decodes===0);
 return {schema:"p196.pilot-intake-author-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,validator_body_invocations:0,decoder_body_invocations:0,original_requests:0,native_calls:0,ref_calls:0};
}
