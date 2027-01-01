function checkNative5FinalBinding(D,H){
 const rows=[],ok=(name,v)=>rows.push({name,pass:!!v}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 for(const[k,v]of Object.entries(D))eq("whole pin "+k,H.textPin(v.raw),v.pin);
 const old=JSON.parse(D.oldPlan.raw),p=JSON.parse(D.plan.raw),sc=JSON.parse(D.schema.raw),a=JSON.parse(D.activation.raw),peer=JSON.parse(D.peer.raw),release=JSON.parse(D.release.raw),si=JSON.parse(D.sourceInverse.raw),pi=JSON.parse(D.planInverse.raw),ci=JSON.parse(D.schemaInverse.raw);
 eq("source inverse before",si.before,D.oldSource.pin);eq("source inverse after",si.after,D.source.pin);
 eq("source inverse full before",si.before_full_utf8,D.oldSource.raw);eq("source inverse full after",si.after_full_utf8,D.source.raw);
 eq("source edit count",si.regions.length,1);
 let f=si.before_full_utf8;for(const r of si.regions){eq("exact source old slice",f.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}eq("source forward",f,D.source.raw);
 for(const r of [...si.regions].reverse()){eq("exact source new slice",f.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);f=f.slice(0,r.offset_utf16)+r.before+f.slice(r.offset_utf16+r.after.length);}eq("source reverse",f,D.oldSource.raw);
 const from="const EXPECTED_PLAN="+JSON.stringify(D.oldPlan.pin)+";",to="const EXPECTED_PLAN="+JSON.stringify(D.plan.pin)+";";
 eq("unique old plan literal",D.oldSource.raw.split(from).length,2);eq("exact only plan literal",D.oldSource.raw.replace(from,to),D.source.raw);
 Function(D.source.raw);ok("syntax without invoking observer",true);
 eq("plan inverse before",pi.before,D.oldPlan.pin);eq("plan inverse after",pi.after,D.plan.pin);
 eq("plan inverse full before",pi.before_full_utf8,D.oldPlan.raw);eq("plan inverse full after",pi.after_full_utf8,D.plan.raw);
 eq("only five plan fields",pi.regions.map(r=>r.key),["status","frozen","original_activation","expected_run","qualification"]);
 const q=JSON.parse(D.oldPlan.raw);for(const r of pi.regions){eq("plan prior "+r.key,q[r.key],r.before);q[r.key]=r.after;}eq("plan exact forward",JSON.stringify(q,null,2)+"\n",D.plan.raw);
 for(const r of [...pi.regions].reverse()){eq("plan current "+r.key,q[r.key],r.after);q[r.key]=r.before;}eq("plan exact reverse",JSON.stringify(q,null,2)+"\n",D.oldPlan.raw);
 const changed=new Set(pi.regions.map(r=>r.key));for(const k of Object.keys(old))if(!changed.has(k))eq("literal plan "+k,p[k],old[k]);
 for(const k of ["controller","manifest","workflow"]){eq("frozen unchanged "+k,p.frozen[k],old.frozen[k]);eq("activation "+k,a[k],p.frozen[k]);eq("peer "+k,peer.subject[k],p.frozen[k]);eq("release "+k,release[k],p.frozen[k]);}
 eq("control peer pin",p.frozen.control_peer,D.peer.pin);eq("release pin",p.frozen.release,D.release.pin);eq("activation pin",p.frozen.activation,D.activation.pin);
 eq("whole original activation",p.original_activation,a);eq("activation peer",a.peer,D.peer.pin);eq("activation release",a.release,D.release.pin);eq("release peer",release.peer,D.peer.pin);
 eq("control peer status",peer.status,"CLOSED_COMPACT_FINITE196_NATIVE5_CONTROL");eq("control findings",peer.findings,[]);eq("release status",release.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 eq("run",p.expected_run.id,53134764104);eq("job",p.expected_run.job_id,164539022262);eq("head",p.expected_run.head,"bbc8400f2ddbc92389ec300e5debf5a8ee0044ac");eq("stage",p.expected_run.stage,"272d9b64bdb2514897a52ddcb1010dc5196ca5f0");eq("activation stage",a.stage_commit,p.expected_run.stage);
 eq("attempt",p.expected_run.attempt,1);eq("run number",p.expected_run.run_number,1);eq("source count",a.source_count,4);eq("full type count",a.full_public_type_count,22);eq("audit count",a.ordered_audit_count,11);eq("no retry",a.automatic_retry_allowed,false);eq("no old providers",a.prior_provider_compiler_invocations_authorized,0);
 eq("schema source",sc.source,D.source.pin);eq("schema plan",sc.plan,D.plan.pin);eq("schema run",sc.root_custody.run_id,p.expected_run.id);eq("schema job",sc.root_custody.job_id,p.expected_run.job_id);eq("schema head",sc.root_custody.head,p.expected_run.head);
 eq("schema inverse before",ci.before,D.oldSchema.pin);eq("schema inverse after",ci.after,D.schema.pin);eq("schema inverse full before",ci.before_full_utf8,D.oldSchema.raw);eq("schema inverse full after",ci.after_full_utf8,D.schema.raw);
 const c=JSON.parse(D.oldSchema.raw);c.source=D.source.pin;c.plan=D.plan.pin;c.root_custody.run_id=p.expected_run.id;c.root_custody.job_id=p.expected_run.job_id;c.root_custody.head=p.expected_run.head;c.readiness=sc.readiness;eq("schema exact forward",JSON.stringify(c,null,2)+"\n",D.schema.raw);
 const prior=JSON.parse(D.oldSchema.raw);c.source=prior.source;c.plan=prior.plan;c.root_custody.run_id=prior.root_custody.run_id;c.root_custody.job_id=prior.root_custody.job_id;c.root_custody.head=prior.root_custody.head;c.readiness=prior.readiness;eq("schema exact reverse",JSON.stringify(c,null,2)+"\n",D.oldSchema.raw);
 return{schema:"P196_FINITE196_NATIVE5_OBSERVER_FINAL_BINDING_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),records:rows,execution:{observer_invocations:0,native:0,endpoints:0,old_suite_replays:0}};
}
