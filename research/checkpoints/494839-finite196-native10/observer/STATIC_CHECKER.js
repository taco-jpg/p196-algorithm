function checkNative10ObserverStatic(x,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,b)=>checks.push({label,pass:!!b});
 const pin=(label,d)=>eq(label,H.textPin(d.raw),d.pin);
 for(const k of ["source","plan","schema","prior_source","prior_plan","manifest","activation","peer","release","providers"])pin("whole "+k,x[k]);
 const p=JSON.parse(x.plan.raw),m=JSON.parse(x.manifest.raw),s=JSON.parse(x.schema.raw),a=JSON.parse(x.activation.raw),pp=JSON.parse(x.prior_plan.raw);
 const walk=(label,inv)=>{
  pin(label+" before",{raw:inv.before.whole_utf8,pin:inv.before.pin});
  pin(label+" after",{raw:inv.after.whole_utf8,pin:inv.after.pin});
  if(inv.regions){
   let v=inv.before.whole_utf8;
   for(const e of inv.regions){eq(label+" region "+(e.index??0),v.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);v=v.slice(0,e.start_utf16)+e.after+v.slice(e.start_utf16+e.before.length);}
   eq(label+" whole forward",v,inv.after.whole_utf8);
   for(const e of [...inv.regions].reverse()){eq(label+" reverse region "+(e.index??0),v.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);v=v.slice(0,e.start_utf16)+e.before+v.slice(e.start_utf16+e.after.length);}
   eq(label+" whole reverse",v,inv.before.whole_utf8);
  }else{
   let v=JSON.parse(inv.before.whole_utf8);
   for(const e of inv.fields){eq(label+" field before "+e.key,v[e.key],e.before);v[e.key]=e.after;}
   eq(label+" whole forward",v,JSON.parse(inv.after.whole_utf8));
   for(const e of [...inv.fields].reverse()){eq(label+" field reverse "+e.key,v[e.key],e.after);v[e.key]=e.before;}
   eq(label+" whole reverse",v,JSON.parse(inv.before.whole_utf8));
  }
 };
 for(const k of ["source_inverse","plan_inverse","schema_inverse"]){pin("whole "+k,x[k]);walk(k,JSON.parse(x[k].raw));}
 pin("whole final binding inverse",x.binding_inverse);for(const d of JSON.parse(x.binding_inverse.raw).documents)walk("final binding "+d.kind,d);
 const maskPlan=v=>v.replace(/const EXPECTED_PLAN=\{[^\n]*\};/,"const EXPECTED_PLAN=IMMUTABLE;");
 eq("inherited verification body literal",maskPlan(x.source.raw).replaceAll("Native10","Native9").replaceAll("NATIVE10","NATIVE9").replaceAll("finite196-native10","finite196-native9"),maskPlan(x.prior_source.raw));
 ok("dynamic structure-field gate retained",x.source.raw.includes("structure_field_count:t.public_type_audit.structure_field_count"));
 ok("source syntax only",!!Function(x.source.raw));
 eq("exact source plan literal",x.source.raw.match(/const EXPECTED_PLAN=(\{[^\n]*\});/)[1],JSON.stringify(x.plan.pin));
 eq("schema source",s.source,x.source.pin);eq("schema plan",s.plan,x.plan.pin);
 eq("exact original activation object",p.original_activation,a);eq("exact original activation pin",p.frozen.activation,x.activation.pin);
 for(const k of ["controller","manifest","workflow"])eq("activation frozen "+k,p.frozen[k],a[k]);
 eq("control peer",p.frozen.control_peer,x.peer.pin);eq("release",p.frozen.release,x.release.pin);
 eq("activation peer",a.peer,x.peer.pin);eq("activation release",a.release,x.release.pin);
 eq("actual sole run binding",p.expected_run,{id:53154469552,head:"bf868c0064642985caad38a1dc341cecb90770ba",stage:"7fe384304a0c3e32a24107d44a259794840c0b7c",attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy124 exact existing objects and verify frozen fresh Lean sources",job_id:164600849323});
 eq("activation stage",a.stage_commit,p.expected_run.stage);
 for(const [k,v]of Object.entries({run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head}))eq("custody binding "+k,s.root_custody[k],v);
 eq("source/type/audit activation counts",[a.source_count,a.full_public_type_count,a.ordered_audit_count],[4,26,22]);
 eq("manifest counts",p.counts,m.counts);eq("schema counts",s.counts,m.counts);
 eq("exact counts",p.counts,{copied_providers:124,copied_object_bytes:69517216,new_sources:4,source_bytes:30823,drivers:4,driver_bytes:10822,public_types:26,ordered_audits:22});
 eq("current consumption count",p.excluded_source_count,1029);eq("manifest baseline",p.baseline,m.baseline);
 eq("manifest target order",p.targets,m.build_order);
 eq("structure field order",p.targets.map(t=>t.public_type_audit.structure_field_count),[0,0,0,0]);
 const providers=JSON.parse(x.providers.raw).providers;
 const projected=providers.map(r=>({module:r.module,source:r.source,object:r.object,imports:r.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in r).map(k=>[k,r[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("first121 inherited restore projections literal",p.expected_restore.providers.slice(0,121),pp.expected_restore.providers);
 eq("all124 exact current restore projections",p.expected_restore.providers,projected);
 eq("restore authority exact",p.expected_restore.authority,m.baseline);
 eq("complete current input verification",p.expected_inputs_verified,{manifest:p.frozen.manifest,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1029,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 const peer=JSON.parse(x.peer.raw),release=JSON.parse(x.release.raw);
 eq("closed current control peer",[peer.status,peer.findings,peer.subject.controller,peer.subject.manifest,peer.subject.workflow],["CLOSED_COMPACT_FINITE196_NATIVE10_CONTROL",[],p.frozen.controller,p.frozen.manifest,p.frozen.workflow]);
 eq("Root release exact controls",[release.status,release.controller,release.manifest,release.workflow,release.peer],["ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH",p.frozen.controller,p.frozen.manifest,p.frozen.workflow,p.frozen.control_peer]);
 eq("source type byte totals",p.targets.reduce((v,t)=>[v[0]+t.source.bytes,v[1]+t.public_type_audit.source.bytes],[0,0]),[30823,10822]);
 eq("type audit totals",p.targets.reduce((v,t)=>[v[0]+t.public_type_audit.public_type_count,v[1]+t.audits.length],[0,0]),[26,22]);
 eq("old provider count",p.expected_restore.provider_count,124);
 eq("old provider objects bytes",p.expected_restore.object_bytes,69517216);
 eq("restore rows count",p.expected_restore.providers.length,124);
 eq("restore bytes sum",p.expected_restore.providers.reduce((n,r)=>n+r.object.bytes,0),69517216);
 ok("held BaseSafety is not provider",p.expected_restore.providers.every(r=>r.module!=="P196.OriginalMotifBaseSafety"));
 ok("held BaseSafety is not fresh",p.targets.every(r=>r.module!=="P196.OriginalMotifBaseSafety"));
 eq("allowed axioms preserved",p.allowed_axioms,pp.allowed_axioms);eq("SDK preserved",p.official_sdk_modules,pp.official_sdk_modules);
 eq("limits preserved",p.limits,pp.limits);eq("runtime preserved",p.expected_runtime,pp.expected_runtime);
 eq("no observer invocation",p.execution.actual_observer_invocations,0);
 eq("no native invocation",p.execution.native_invocations,0);
 return{schema:"P196_FINITE196_NATIVE10_OBSERVER_STATIC_CHECKS_V1",status:checks.every(r=>r.pass)?"CLOSED_STATIC_BINDINGS_ONLY":"FINDINGS",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,actual_observer_invocations:0,native_invocations:0,endpoint_requests:0};
}