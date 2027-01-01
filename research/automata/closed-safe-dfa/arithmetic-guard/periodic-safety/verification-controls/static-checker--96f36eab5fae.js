function checkHeldType1VerifierStatic(x,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,v)=>checks.push({label,pass:!!v});
 for(const [k,w]of Object.entries(x))if(w&&typeof w.raw==="string"&&w.pin)eq("whole "+k,H.textPin(w.raw),w.pin);
 const p=JSON.parse(x.plan.raw),f=JSON.parse(x.interface.raw),m=JSON.parse(x.manifest.raw),dep=JSON.parse(x.dependencies.raw),api=JSON.parse(x.API.raw),peer=JSON.parse(x.control_peer.raw),release=JSON.parse(x.release.raw),activation=JSON.parse(x.activation.raw),inv=JSON.parse(x.addition.raw);
 eq("interface exact source/plan",[f.subject.source,f.subject.plan],[x.source.pin,x.plan.pin]);eq("exact pinned plan literal",x.source.raw.match(/const EXPECTED_HELD_TYPE1_PLAN=(\{[^\n]*\});/)[1],JSON.stringify(x.plan.pin));
 eq("whole frozen manifest",p.manifest,m);eq("manifest pin",p.frozen.manifest,x.manifest.pin);eq("closed controls",[p.frozen.controller,p.frozen.workflow,p.frozen.control_peer,p.frozen.release,p.frozen.activation],[x.controller.pin,x.workflow.pin,x.control_peer.pin,x.release.pin,x.activation.pin]);
 eq("control peer exact",[peer.status,peer.findings,peer.subject.controller,peer.subject.manifest,peer.subject.workflow],["CLOSED_HELD_BASE_SAFETY_TYPE1_CONTROL",[],x.controller.pin,x.manifest.pin,x.workflow.pin]);
 eq("flat Root release exact",[release.status,release.controller,release.manifest,release.workflow,release.peer],["ROOT_RELEASED_FIXED_HELD_TYPE_ONLY_BATCH",x.controller.pin,x.manifest.pin,x.workflow.pin,x.control_peer.pin]);
 eq("actual original activation object",p.original_activation,activation);eq("activation exact stage",activation.stage_commit,p.expected_type_run.stage);
 eq("explicit source/type origins",[m.original_authority.complete_subject_evidence.original_run.run_id,p.expected_type_run.id,p.expected_type_run.job_id],[53143451248,53157969285,164611789595]);
 eq("fixed full-type scope",p.counts,{copied_providers:13,copied_object_bytes:21828632,held_subjects:1,held_object_bytes:214488,new_sources:0,drivers:1,driver_bytes:3148,public_types:11,structure_fields:4,ordered_audits:5,source_consumption_delta:0});
 eq("type descriptor source",m.corrected_type_descriptor.source,m.subject.corrected_driver);eq("type names",p.expected_public_type_names,api.public_types.map(t=>t.qualified_name));eq("full types/fields",[api.public_types.length,api.public_types.filter(t=>t.kind==="STRUCTURE_FIELD").length],[11,4]);
 eq("API exact subject",[api.subject.source,api.subject.driver],[m.subject.source,m.subject.corrected_driver]);eq("all ordered audits",[p.expected_audits,m.corrected_type_descriptor.audits,api.ordered_audits],[m.held_target.audits,m.held_target.audits,m.held_target.audits]);
 eq("dependency pin",p.dependency_document,x.dependencies.pin);eq("thirteen dependency cardinality",dep.providers.length,13);
 const rows=dep.providers.map(r=>{const v=r.original_qualification;return{module:v.module,source:v.source,object:v.object,imports:v.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in v).map(k=>[k,v[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0};});
 eq("original provider projections",p.expected_restore.providers,rows);eq("original provider copy totals",[p.expected_restore.provider_count,p.expected_restore.object_bytes,rows.reduce((n,r)=>n+r.object.bytes,0)],[13,21828632,21828632]);
 eq("original frozen provider authority",p.expected_restore.authority,m.baseline);ok("held subject outside copied providers",rows.every(r=>r.module!==m.subject.module));
 eq("readiness exact",p.current127_readiness,x.readiness.pin);eq("fixed readback exact",p.complete_member_readback,x.member_readback.pin);
 const rb=JSON.parse(x.member_readback.raw);eq("known current inventory pointer",p.expected_inventory,rb.inventory);eq("all18 current member paths",p.complete_member_paths,rb.files.map(r=>r.path));eq("complete current cardinality",p.complete_member_paths.length,18);
 for(const [path,w]of Object.entries(p.original_source_records)){eq("complete old record "+path,H.textPin(w.raw),w.pin);eq("original custody pin "+path,w.pin,m.original_authority.complete_subject_evidence.original_members.find(r=>r.path===path).pin);}
 eq("source provenance retained",p.manifest.original_authority.complete_subject_evidence,m.original_authority.complete_subject_evidence);
 const prefix=x.source.raw.slice(0,x.source.raw.indexOf("const EXPECTED_HELD_TYPE1_PLAN=")),donor=x.hash_donor.raw.slice(0,x.hash_donor.raw.indexOf("const NATIVE10_ADOPTION_BINDINGS="));eq("literal inherited hash and UTF8 helper prefix",prefix,donor);
 for(const d of inv.documents){eq("whole addition before "+d.kind,H.textPin(d.before.whole_utf8),d.before.pin);eq("whole addition after "+d.kind,H.textPin(d.after.whole_utf8),d.after.pin);eq("complete empty-to-full addition "+d.kind,d.regions,[{index:0,start_utf16:0,before:"",after:d.after.whole_utf8}]);eq("complete inverse "+d.kind,d.after.whole_utf8.slice(d.regions[0].after.length),d.before.whole_utf8);}
 for(const frag of [
 'eq("exact reviewed plan bytes",textPin(planRaw),EXPECTED_HELD_TYPE1_PLAN)',
 'const raw=await readMember(row.path,row.pin)',
 'bytesPin(raw),row.pin',
 'eq("all thirteen original qualified copies",mJSON("RESTORED_QUALIFIED.json"),plan.expected_restore)',
 'eq("exact literal corrected driver pin",pinAt("held_public_types/AUDIT.lean.txt"),s.corrected_driver)',
 'eq("old source original PASS identity"',
 'eq("original rejected qualification retained"',
 'eq("separate full-type PASS receipt"',
 'eq("actual exact printed type axioms",tr.printed_axioms,typeAudits)',
 'eq("exact source/type origins in final native receipt"',
 'need("no source consumption or process-entry artifacts"',
 'original_run:e.original_run,imported_type_original_run:',
 'qualification_candidate:null',
 'source_consumption_delta:0,provider_union_performed:false'
 ])ok("bounded verifier gate "+frag.slice(0,65),x.source.raw.includes(frag));
 eq("one verifier definition",(x.source.raw.match(/async function verifyHeldBaseSafetyType1\(/g)||[]).length,1);
 ok("no external/compiler/ref actions",!/(?:\bfetch|\bXMLHttpRequest|\bprocess|\btools|\bchild_process)\s*(?:\(|\.)/.test(x.source.raw));
 Function(x.source.raw);ok("syntax parse only",true);
 eq("author actual invocation counters",[f.execution.actual_verifier_invocations,inv.actual_verifier_invocations,p.execution.actual_verifier_invocations],[0,0,0]);
 return{schema:"P196_HELD_BASE_SAFETY_TYPE1_VERIFIER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_SOURCE_INTERFACE_CLOSED_ACTUAL_VERIFIER_UNINVOKED":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,actual_verifier_invocations:0,native_or_original_endpoint_calls:0};
}