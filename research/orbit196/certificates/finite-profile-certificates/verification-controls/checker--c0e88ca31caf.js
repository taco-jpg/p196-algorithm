function checkFinite196Native3Observer(x,H){
 const checks=[],findings=[];
 const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({check:name});};
 const eq=(name,a,b)=>check(name,H.equal(a,b));
 for(const k of ["oldSource","source","oldPlan","plan","manifest","table","current","activation","release","schema"])eq(k+" whole UTF8 pin",H.textPin(x[k].raw),x[k].pin);
 const old=JSON.parse(x.oldPlan.raw),p=JSON.parse(x.plan.raw),m=JSON.parse(x.manifest.raw),table=JSON.parse(x.table.raw),current=JSON.parse(x.current.raw),activation=JSON.parse(x.activation.raw),schema=JSON.parse(x.schema.raw);
 let text=x.oldSource.raw;
 for(const [i,e] of x.sourceInverse.ordered_edits.entries()){eq("source forward slice "+i,text.slice(e.offset,e.offset+e.before.length),e.before);text=text.slice(0,e.offset)+e.after+text.slice(e.offset+e.before.length);}
 eq("whole source forward",text,x.source.raw);
 for(const [i,e] of [...x.sourceInverse.ordered_edits].reverse().entries()){eq("source reverse slice "+i,text.slice(e.offset,e.offset+e.after.length),e.after);text=text.slice(0,e.offset)+e.before+text.slice(e.offset+e.after.length);}
 eq("whole source reverse",text,x.oldSource.raw);
 function patch(v,reverse){const y=JSON.parse(JSON.stringify(v));for(const [i,e] of (reverse?[...x.planInverse.ordered_field_edits].reverse():x.planInverse.ordered_field_edits).entries()){let o=y;for(const k of e.path.slice(0,-1))o=o[k];const k=e.path.at(-1);if(e.kind==="replace"){eq("plan "+(reverse?"reverse":"forward")+" field "+i,o[k],reverse?e.after:e.before);o[k]=JSON.parse(JSON.stringify(reverse?e.before:e.after));}else{eq("plan append length "+reverse+" "+i,o[k].length,reverse?e.after_length:e.before_length);o[k]=reverse?o[k].slice(0,e.before_length):[...o[k],...e.appended];}}return y;}
 eq("whole plan forward",JSON.stringify(patch(old,false),null,2)+"\n",x.plan.raw);
 eq("whole plan reverse",JSON.stringify(patch(p,true),null,2)+"\n",x.oldPlan.raw);
 function gate(raw,label){const a=raw.indexOf("for(const t of plan.targets){"),b=raw.indexOf(label);check("nonempty gate bounds "+label,a>=0&&b>a);return raw.slice(a,b);}
 const oldGate=gate(x.oldSource.raw,'eq("all five identities'),newGate=gate(x.source.raw,'eq("all four identities');
 eq("whole source/type/disposition loop literal",newGate,oldGate);check("whole gate extent",newGate.length===8879);
 eq("whole UTF8/hash helper prefix literal",x.source.raw.split("const EXPECTED_PLAN=")[0],x.oldSource.raw.split("const EXPECTED_PLAN=")[0]);
 check("exact immutable plan literal",x.source.raw.includes("const EXPECTED_PLAN="+JSON.stringify(x.plan.pin)+";"));
 check("current namespaces only",!x.source.raw.includes("FINITE196_NATIVE2")&&!x.source.raw.includes("finite196-native2")&&!x.source.raw.includes("observeFinite196Native2"));
 eq("plan schema",p.schema,"P196_FINITE196_NATIVE3_OBSERVER_PLAN_V1");
 eq("plan frozen controller",p.frozen.controller,x.controllerPin);eq("plan frozen manifest",p.frozen.manifest,x.manifest.pin);eq("plan frozen workflow",p.frozen.workflow,x.workflowPin);
 eq("plan frozen activation",p.frozen.activation,x.activation.pin);eq("plan frozen release",p.frozen.release,x.release.pin);eq("plan control peer",p.frozen.control_peer,x.controlPeerPin);
 eq("original activation whole object",p.original_activation,activation);eq("activation controller",activation.controller,x.controllerPin);eq("activation manifest",activation.manifest,x.manifest.pin);eq("activation workflow",activation.workflow,x.workflowPin);eq("activation stage",activation.stage_commit,p.expected_run.stage);
 eq("activation source count",activation.source_count,4);eq("activation type count",activation.full_public_type_count,16);eq("activation audit count",activation.ordered_audit_count,15);
 eq("exact counts",p.counts,{copied_providers:94,copied_object_bytes:53232992,new_sources:4,source_bytes:36968,drivers:4,driver_bytes:16178,public_types:16,ordered_audits:15});
 eq("manifest count identity",p.counts,m.counts);eq("exact baseline",p.baseline,m.baseline);eq("current94 authority",p.baseline.actual94,x.table.pin);eq("current1000 authority",p.baseline.current1000,x.current.pin);
 eq("current ledger length",current.excluded_source_ids.length,1000);eq("current ledger unique",new Set(current.excluded_source_ids).size,1000);eq("current order literal",m.current_consumption.excluded_source_ids,current.excluded_source_ids);eq("observer exclusion count",p.excluded_source_count,1000);
 eq("targets literal frozen manifest",p.targets,m.build_order);eq("target count",p.targets.length,4);
 const expectedVerified=p.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer}));
 eq("exact INPUTS_VERIFIED output",p.expected_inputs_verified,{manifest:x.manifest.pin,baseline:m.baseline,verified:expectedVerified,counts:m.counts,excluded_source_count:1000,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 const projected=table.providers.map(t=>({module:t.module,source:t.source,object:t.object,imports:t.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in t).map(k=>[k,t[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("94 provider count",projected.length,94);eq("94 object bytes",projected.reduce((n,t)=>n+t.object.bytes,0),53232992);
 for(let i=0;i<94;i++)eq("exact admitted source/object/scope projection "+i,p.expected_restore.providers[i],projected[i]);
 eq("inherited91 metadata unchanged",p.expected_restore.providers.slice(0,91),old.expected_restore.providers);
 eq("exact RESTORED_QUALIFIED output",p.expected_restore,{authority:m.baseline,providers:projected,provider_count:94,object_bytes:53232992,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0});
 eq("runtime unchanged",p.expected_runtime,old.expected_runtime);eq("limits unchanged",p.limits,old.limits);eq("allowed standard axioms unchanged",p.allowed_axioms,old.allowed_axioms);
 for(const t of p.targets){check("fresh current identity "+t.index,!current.excluded_source_ids.includes(t.source.git_blob));eq("one full driver "+t.index,t.public_type_audit,m.public_type_audits_by_module[t.module]);eq("source/type audit order "+t.index,t.audits,t.public_type_audit.audits);}
 eq("source byte total",p.targets.reduce((n,t)=>n+t.source.bytes,0),36968);eq("driver byte total",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),16178);eq("public type total",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),16);eq("ordered audit total",p.targets.reduce((n,t)=>n+t.audits.length,0),15);
 eq("schema source",schema.source,x.source.pin);eq("schema plan",schema.plan,x.plan.pin);eq("schema run",schema.root_custody.run_id,p.expected_run.id);eq("schema head",schema.root_custody.head,p.expected_run.head);eq("schema input namespace",schema.input.schema,p.input_contract.schema);
 eq("new focused case count",x.focused.cases,3);eq("new focused cases pass",x.focused.passed,3);eq("focused observer pin",x.focused.observer,x.source.pin);eq("no old case reruns",x.focused.old_native2_cases_reexecuted,0);eq("no actual observation",x.focused.actual_observer_invocations,0);eq("no endpoint requests",x.focused.endpoint_requests,0);
 return{schema:"P196_NATIVE3_OBSERVER_STATIC_CHECKS_V1",comparisons:checks.length,findings,checks,source:x.source.pin,plan:x.plan.pin,source_edits:x.sourceInverse.ordered_edits.length,plan_field_edits:x.planInverse.ordered_field_edits.length,gate:H.textPin(newGate),execution:{actual_observer_invocations:0,native_invocations:0,endpoint_requests:0}};
}
