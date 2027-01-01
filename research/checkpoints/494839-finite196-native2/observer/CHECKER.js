function checkNative2Observer(input,H){
 const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),EQ=(n,a,b)=>C(n,H.equal(a,b));
 const p=input.plan.data,m=input.manifest.data,d=input.source_inverse.data,pi=input.plan_inverse.data;
 for(const role of ["source","plan","schema","manifest","controller","workflow","activation","release","actual91","source_inverse","plan_inverse","schema_inverse"]){
  EQ(role+" exact raw identity",H.textPin(input[role].raw),input[role].pin);
 }
 EQ("source inverse prior pin",d.prior.source,input.prior_source.pin);
 EQ("source inverse current pin",d.current.source,input.source.pin);
 C("source old whole",d.old_whole_utf8===input.prior_source.raw);
 C("source current whole",d.new_whole_utf8===input.source.raw);
 C("twelve exact source regions",d.ordered_edits.length===12);
 let f=d.old_whole_utf8;
 for(const [i,e]of d.ordered_edits.entries()){C("source forward occurrence "+i,f.split(e.before).length-1===e.occurrences);f=f.split(e.before).join(e.after);}
 C("whole source forward",f===input.source.raw);
 for(const [i,e]of [...d.ordered_edits.entries()].reverse()){C("source reverse occurrence "+i,f.split(e.after).length-1===e.occurrences);f=f.split(e.after).join(e.before);}
 C("whole source reverse",f===input.prior_source.raw);
 EQ("source immutable plan literal",JSON.parse(input.source.raw.match(/const EXPECTED_PLAN=(.+);/)[1]),input.plan.pin);
 EQ("plan inverse prior",pi.prior,input.prior_plan.pin);
 EQ("plan inverse current",pi.current,input.plan.pin);
 C("plan old whole",pi.old_whole_utf8===input.prior_plan.raw);
 C("plan current whole",pi.new_whole_utf8===input.plan.raw);
 C("fourteen changed plan fields",pi.changed_top_level_fields.length===14);
 const pj=JSON.parse(input.prior_plan.raw);
 for(const c of pi.changed_top_level_fields){EQ("plan old field "+c.field,pj[c.field],c.before);pj[c.field]=c.after;}
 EQ("whole plan forward",pj,p);
 for(const c of [...pi.changed_top_level_fields].reverse()){EQ("plan reverse field "+c.field,pj[c.field],c.after);pj[c.field]=c.before;}
 EQ("whole plan reverse",pj,input.prior_plan.data);
 for(const name of pi.unchanged_fields)EQ("literal plan field "+name,p[name],input.prior_plan.data[name]);
 const a=input.prior_source.raw.indexOf("   for(const t of plan.targets){"),b=input.prior_source.raw.indexOf('   eq("all six identities');
 const c=input.source.raw.indexOf("   for(const t of plan.targets){"),e=input.source.raw.indexOf('   eq("all five identities');
 C("all source type axiom and object gates literal",input.prior_source.raw.slice(a,b)===input.source.raw.slice(c,e));
 C("complete hash and UTF8 helpers literal",input.prior_source.raw.slice(0,input.prior_source.raw.indexOf("const EXPECTED_PLAN="))===input.source.raw.slice(0,input.source.raw.indexOf("const EXPECTED_PLAN=")));
 C("optional jobs wrapper preserved",input.source.raw.includes('if(jobs.total_count!==undefined)eq("reported native job count",jobs.total_count,1);')&&input.source.raw.includes('if(job.head_sha!==undefined)eq("reported native job head",job.head_sha,run.head_sha)'));
 C("all original object bytes remain mandatory",input.source.raw.includes('eq("whole original member "+row.path,bytesPin(copy),row.pin)'));
 EQ("exact frozen controller",p.frozen.controller,input.controller.pin);
 EQ("exact frozen manifest",p.frozen.manifest,input.manifest.pin);
 EQ("exact frozen workflow",p.frozen.workflow,input.workflow.pin);
 EQ("exact activation pin",p.frozen.activation,input.activation.pin);
 EQ("exact release pin",p.frozen.release,input.release.pin);
 EQ("exact whole original activation",p.original_activation,input.activation.data);
 EQ("exact controller peer",p.frozen.control_peer,input.activation.data.peer);
 EQ("all original activation subject pins",[p.frozen.controller,p.frozen.manifest,p.frozen.workflow,p.frozen.control_peer,p.frozen.release],[input.activation.data.controller,input.activation.data.manifest,input.activation.data.workflow,input.activation.data.peer,input.activation.data.release]);
 C("exact expected run",p.expected_run.id===53124408448&&p.expected_run.head==="69bf91f46febd7aa508bd853b2594c746ec9004c");
 EQ("exact expected stage",p.expected_run.stage,input.activation.data.stage_commit);
 C("expected first attempt and run",p.expected_run.attempt===1&&p.expected_run.run_number===1);
 C("exact source step",p.expected_run.source_step==="Copy91 qualified objects and verify five fresh Lean sources");
 EQ("all frozen target rows",p.targets,m.build_order);
 EQ("all frozen counts",p.counts,m.counts);
 C("current996 count",p.excluded_source_count===996);
 EQ("exact baseline",p.baseline,m.baseline);
 EQ("exact actual91 locator",p.baseline.actual91,input.actual91.pin);
 EQ("same runtime",p.expected_runtime,input.prior_plan.data.expected_runtime);
 EQ("same allowed standard axioms",p.allowed_axioms,input.prior_plan.data.allowed_axioms);
 const expectedInputs={manifest:input.manifest.pin,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:996,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0};
 EQ("whole exact native inputs record",p.expected_inputs_verified,expectedInputs);
 EQ("restore authority",p.expected_restore.authority,m.baseline);
 C("ninety-one restore rows",p.expected_restore.providers.length===91&&p.expected_restore.provider_count===91);
 C("complete copied object bytes",p.expected_restore.object_bytes===52603848&&p.expected_restore.providers.reduce((n,r)=>n+r.object.bytes,0)===52603848);
 for(const [i,r]of input.actual91.data.providers.entries()){
  const expected={module:r.module,source:r.source,object:r.object,imports:r.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in r).map(k=>[k,r[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0};
  EQ("complete provider scope "+i,p.expected_restore.providers[i],expected);
 }
 for(const k of ["provider_compiler_invocations","prior_type_reexecutions","old_original_endpoint_requests","old_archive_downloads"])C("restore zero "+k,p.expected_restore[k]===0);
 EQ("schema source",input.schema.data.source,input.source.pin);EQ("schema plan",input.schema.data.plan,input.plan.pin);
 C("schema entry point",input.schema.data.entry_point==="await observeFinite196Native2(planRaw,input,readMember)");
 EQ("schema expected run",input.schema.data.root_custody.run_id,p.expected_run.id);EQ("schema expected head",input.schema.data.root_custody.head,p.expected_run.head);
 C("all five fresh targets",p.targets.length===5&&new Set(p.targets.map(t=>t.source.git_blob)).size===5);
 C("sixteen full types",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0)===16);
 C("sixteen ordered audits",p.targets.reduce((n,t)=>n+t.audits.length,0)===16);
 C("source byte total",p.targets.reduce((n,t)=>n+t.source.bytes,0)===44705);
 C("driver byte total",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0)===17802);
 return{schema:"P196_NATIVE2_OBSERVER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,source_type_gate_identity:H.textPin(input.source.raw.slice(c,e)),actual_observer_invocations:0,native_invocations:0,original_endpoints:0};
}