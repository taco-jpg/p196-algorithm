function checkNative12ObserverStatic(x,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,b)=>checks.push({label,pass:!!b}),pin=(label,w)=>eq(label,H.textPin(w.raw),w.pin);
 for(const k of ["source","plan","schema","prior_source","prior_plan","manifest","providers"])pin("whole "+k,x[k]);
 const p=JSON.parse(x.plan.raw),m=JSON.parse(x.manifest.raw),s=JSON.parse(x.schema.raw),pp=JSON.parse(x.prior_plan.raw);
 function walk(label,d){pin(label+" before",{raw:d.before.whole_utf8,pin:d.before.pin});pin(label+" after",{raw:d.after.whole_utf8,pin:d.after.pin});
  if(d.regions){let v=d.before.whole_utf8;for(const e of d.regions){eq(label+" region "+e.index,v.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);v=v.slice(0,e.start_utf16)+e.after+v.slice(e.start_utf16+e.before.length);}eq(label+" full forward",v,d.after.whole_utf8);for(const e of [...d.regions].reverse()){eq(label+" reverse "+e.index,v.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);v=v.slice(0,e.start_utf16)+e.before+v.slice(e.start_utf16+e.after.length);}eq(label+" full reverse",v,d.before.whole_utf8);}
  else{let v=JSON.parse(d.before.whole_utf8);for(const e of d.fields){eq(label+" field "+e.key,v[e.key],e.before);v[e.key]=e.after;}eq(label+" full forward",v,JSON.parse(d.after.whole_utf8));for(const e of [...d.fields].reverse()){eq(label+" field reverse "+e.key,v[e.key],e.after);if(e.before===undefined)delete v[e.key];else v[e.key]=e.before;}eq(label+" full reverse",v,JSON.parse(d.before.whole_utf8));}}
 for(const k of ["source_inverse","plan_inverse","schema_inverse"]){pin("whole "+k,x[k]);walk(k,JSON.parse(x[k].raw));}
 if(x.binding_inverse){pin("whole final binding inverse",x.binding_inverse);for(const d of JSON.parse(x.binding_inverse.raw).documents)walk("final "+d.kind,d);}
 const mask=v=>v.replace(/const EXPECTED_PLAN=\{[^\n]*\};/,"const EXPECTED_PLAN=IMMUTABLE;");
 eq("whole inherited source/type/object/axiom/partial gate",mask(x.source.raw).replaceAll("Native12","Native10").replaceAll("NATIVE12","NATIVE10").replaceAll("finite196-native12","finite196-native10"),mask(x.prior_source.raw));
 ok("dynamic frozen structure count",x.source.raw.includes("structure_field_count:t.public_type_audit.structure_field_count"));
 ok("JavaScript syntax only",!!Function(x.source.raw));
 eq("exact plan literal",x.source.raw.match(/const EXPECTED_PLAN=(\{[^\n]*\});/)[1],JSON.stringify(x.plan.pin));
 eq("schema source",s.source,x.source.pin);eq("schema plan",s.plan,x.plan.pin);
 eq("current observer plan schema",p.schema,"P196_FINITE196_NATIVE12_OBSERVER_PLAN_V1");
 eq("current observer input schema",[p.input_contract.schema,s.input.schema],["P196_FINITE196_NATIVE12_OBSERVER_INPUT_V1","P196_FINITE196_NATIVE12_OBSERVER_INPUT_V1"]);
 eq("manifest counts",p.counts,m.counts);eq("schema counts",s.counts,m.counts);
 eq("fixed three-source counts",p.counts,{copied_providers:127,copied_object_bytes:70841304,new_sources:3,source_bytes:28022,drivers:3,driver_bytes:7159,public_types:13,ordered_audits:13});
 eq("current1033",p.excluded_source_count,1033);eq("baseline literal",p.baseline,m.baseline);eq("selected exact targets",p.targets,m.build_order);
 eq("exact current manifest pin",p.frozen.manifest,x.manifest.pin);eq("workflow path",p.workflow_path,m.workflow_path);eq("checkpoint root",p.checkpoint_root,m.checkpoint_root);
 eq("frozen current structure counts",p.targets.map(t=>t.public_type_audit.structure_field_count),[0,0,0]);
 const projected=JSON.parse(x.providers.raw).providers.map(r=>({module:r.module,source:r.source,object:r.object,imports:r.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in r).map(k=>[k,r[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("first124 restore rows literal",p.expected_restore.providers.slice(0,124),pp.expected_restore.providers);eq("all127 exact rows",p.expected_restore.providers,projected);eq("restore exact authority",p.expected_restore.authority,m.baseline);
 eq("complete verified input contract",p.expected_inputs_verified,{manifest:p.frozen.manifest,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1033,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 eq("source/driver bytes",p.targets.reduce((v,t)=>[v[0]+t.source.bytes,v[1]+t.public_type_audit.source.bytes],[0,0]),[28022,7159]);eq("types/audits",p.targets.reduce((v,t)=>[v[0]+t.public_type_audit.public_type_count,v[1]+t.audits.length],[0,0]),[13,13]);
 eq("restore counts",[p.expected_restore.provider_count,p.expected_restore.providers.length,p.expected_restore.object_bytes,p.expected_restore.providers.reduce((n,r)=>n+r.object.bytes,0)],[127,127,70841304,70841304]);
 ok("held BaseSafety excluded",!p.expected_restore.providers.some(r=>r.module==="P196.OriginalMotifBaseSafety")&&!p.targets.some(r=>r.module==="P196.OriginalMotifBaseSafety"));
 for(const k of ["allowed_axioms","official_sdk_modules","limits","expected_runtime","original_hash_utf8_helpers"])eq("literal inherited "+k,p[k],pp[k]);
 eq("old actual observation retained only as history",p.prior_actual_authority.adoption,m.baseline.native10_adoption);
 eq("author invocation counters",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});
 if(x.mode==="FINAL"){
  for(const k of ["activation","peer","release"])pin("whole Root "+k,x[k]);
  const a=JSON.parse(x.activation.raw),peer=JSON.parse(x.peer.raw),release=JSON.parse(x.release.raw);
  eq("original activation full semantic object",p.original_activation,a);eq("original activation pin",p.frozen.activation,x.activation.pin);
  for(const k of ["controller","manifest","workflow"])eq("activation exact "+k,p.frozen[k],a[k]);
  eq("Root control and release",[p.frozen.control_peer,p.frozen.release,a.peer,a.release],[x.peer.pin,x.release.pin,x.peer.pin,x.release.pin]);
  eq("Root supplied exact actual run",p.expected_run,x.actual_run);eq("original stage",a.stage_commit,p.expected_run.stage);
  for(const [k,v]of Object.entries({run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head}))eq("custody "+k,s.root_custody[k],v);
  eq("activation counts",[a.source_count,a.full_public_type_count,a.ordered_audit_count],[3,13,13]);
  eq("closed Root control peer",[peer.status,peer.findings,peer.subject.controller,peer.subject.manifest,peer.subject.workflow],["CLOSED_COMPACT_FINITE196_NATIVE12_CONTROL",[],p.frozen.controller,p.frozen.manifest,p.frozen.workflow]);
  eq("exact Root release",[release.status,release.controller,release.manifest,release.workflow,release.peer],["ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH",p.frozen.controller,p.frozen.manifest,p.frozen.workflow,p.frozen.control_peer]);
 }else{
  eq("explicit preparatory mode",x.mode,"PREPARATORY");
  eq("future Root bindings absent",[p.frozen.control_peer,p.frozen.release,p.frozen.activation,p.original_activation.stage_commit,p.original_activation.peer,p.original_activation.release],[null,null,null,null,null,null]);
  eq("future run identity absent",p.expected_run,{id:null,head:null,stage:null,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy127 exact existing objects and verify frozen fresh Lean sources",job_id:null});
  eq("future custody identity absent",[s.root_custody.run_id,s.root_custody.job_id,s.root_custody.head],[null,null,null]);
 }

 pin("whole historical Native11 closure",x.native11_history);
 const h=JSON.parse(x.native11_history.raw),ph=p.historical_native11_pre_entry;
 eq("historical closure exact pin",ph.closure,x.native11_history.pin);
 eq("historical closure exact status",[h.schema,h.status],["P196_FINITE196_NATIVE11_PRE_ENTRY_CLOSURE_V1","CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY"]);
 eq("historical Native11 zero entry",[h.counts.source_entries,h.counts.source_compiler_invocations,h.counts.type_compiler_invocations,h.counts.provider_compiler_invocations,h.counts.consumed_sources,h.counts.admissions,h.counts.actual_observer_invocations,h.counts.data_adopter_invocations],[0,0,0,0,0,0,0,0]);
 eq("historical consumed markers",h.failure.consumed_markers,[]);
 eq("historical retained authority",ph.retained_authority,h.retained_authority);
 eq("historical same three unentered identities",h.all_three_sources_remain_unentered,p.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source})));
 eq("history does not alter baseline",[h.retained_authority.adoption,h.retained_authority.actual127,h.retained_authority.current1033],[m.baseline.native10_adoption,m.baseline.actual127,m.baseline.current1033]);
 eq("schema historical qualification",s.historical_native11_pre_entry,ph);
 return{schema:"P196_FINITE196_NATIVE12_OBSERVER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"CLOSED_STATIC_BINDINGS_ONLY":"FINDINGS",mode:x.mode,comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,actual_observer_invocations:0,native_invocations:0,endpoint_requests:0};
}