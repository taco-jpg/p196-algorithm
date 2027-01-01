function checkNative14ObserverStatic(d,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,b)=>checks.push({name,pass:!!b}),pin=(name,w)=>eq(name+" whole bytes",H.textPin(w.raw),w.pin);
for(const [k,w] of Object.entries(d.documents))pin(k,w);
const p=d.documents.plan.data,m=d.documents.manifest.data,s=d.documents.schema.data,prior=d.documents.prior_plan.data;
function textInverse(name,x){let f=x.before_utf8,r=x.after_utf8;eq(name+" before bytes",H.textPin(f),x.before);eq(name+" after bytes",H.textPin(r),x.after);for(const e of x.ordered_edits){eq(name+" forward region "+e.at_utf16,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(name+" whole forward",f,x.after_utf8);for(const e of [...x.ordered_edits].reverse()){eq(name+" inverse region "+e.at_utf16,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(name+" whole inverse",r,x.before_utf8);}
function jsonInverse(name,x){x={...x,changed_fields:x.changed_fields||x.field_edits.map(e=>({path:[e.key],before_present:e.before.present,after_present:e.after.present,before:e.before.value,after:e.after.value}))};eq(name+" whole before",H.textPin(x.before_utf8),x.before);eq(name+" whole after",H.textPin(x.after_utf8),x.after);let f=JSON.parse(x.before_utf8),r=JSON.parse(x.after_utf8);for(const e of x.changed_fields){eq(name+" old field "+e.path[0],f[e.path[0]],e.before);if(e.after_present)f[e.path[0]]=e.after;else delete f[e.path[0]];}for(const e of [...x.changed_fields].reverse()){eq(name+" new field "+e.path[0],r[e.path[0]],e.after);if(e.before_present)r[e.path[0]]=e.before;else delete r[e.path[0]];}eq(name+" forward",f,JSON.parse(x.after_utf8));eq(name+" reverse",r,JSON.parse(x.before_utf8));}
textInverse("source",d.source_inverse);jsonInverse("template",d.template_inverse);jsonInverse("actual binding",d.plan_inverse);jsonInverse("schema",d.schema_inverse);jsonInverse("whole plan",d.whole_plan_inverse);
eq("Source exactly inherited after identity normalization",d.documents.source.raw.replaceAll("Native14","Native13").replaceAll("NATIVE14","NATIVE13").replaceAll("native14","native13").replace(JSON.stringify(d.documents.plan.pin),JSON.stringify(d.documents.prior_plan.pin)),d.documents.prior_source.raw);
eq("Eleven source identity regions",d.source_inverse.ordered_edits.length,11);
eq("Final schema source",s.source,d.documents.source.pin);eq("Final schema plan",s.plan,d.documents.plan.pin);
eq("Final source immutable plan",d.documents.source.raw.match(/const EXPECTED_PLAN=(.+);/)[1],JSON.stringify(d.documents.plan.pin));
eq("Final plan schema",p.schema,"P196_FINITE196_NATIVE14_OBSERVER_PLAN_V1");eq("Final input schema",s.input.schema,"P196_FINITE196_NATIVE14_OBSERVER_INPUT_V1");
eq("Frozen actual three source tuples",p.targets,m.build_order);eq("Frozen counts",p.counts,m.counts);eq("Frozen baseline",p.baseline,m.baseline);eq("Current exclusions",p.excluded_source_count,1041);
eq("Exact verified inputs",p.expected_inputs_verified,{manifest:d.documents.manifest.pin,baseline:m.baseline,verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1041,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
const projections=d.documents.providers.data.providers.map(r=>({module:r.module,source:r.source,object:r.object,imports:r.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
eq("All135 copied provider projections",p.expected_restore.providers,projections);eq("First130 projections literal",p.expected_restore.providers.slice(0,130),prior.expected_restore.providers);
eq("Complete restoration metadata",p.expected_restore,{authority:m.baseline,providers:projections,provider_count:135,object_bytes:75146040,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0});
for(let i=0;i<projections.length;i++)eq("Exact restored provider "+i,p.expected_restore.providers[i],projections[i]);
const a=d.documents.activation.data,peer=d.documents.peer.data,rel=d.documents.release.data;
eq("Final actual activation pin",p.frozen.activation,d.documents.activation.pin);eq("Final original activation object",p.original_activation,a);
eq("Exact original run and job",p.expected_run,{id:53165808334,head:"621a4a54d018bf079e92295f95e1f8a0da954019",stage:"f1b5c55f33dafbdd86efb39e939293c9f6ec9b82",attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy135 exact existing objects and verify frozen fresh Lean sources",job_id:164636448421});
eq("All final identity fields bound",p.unbound_fields,[]);
eq("Controller",p.frozen.controller,d.documents.controller.pin);eq("Manifest",p.frozen.manifest,d.documents.manifest.pin);eq("Workflow",p.frozen.workflow,d.documents.workflow.pin);
eq("Control peer",p.frozen.control_peer,d.documents.peer.pin);eq("Root release",p.frozen.release,d.documents.release.pin);
eq("Exact Root peer status",peer.status,"CLOSED_COMPACT_FINITE196_NATIVE14_CONTROL");eq("Root peer no findings",peer.findings,[]);
for(const k of ["controller","manifest","workflow"]){eq("Peer "+k,peer.subject[k],p.frozen[k]);eq("Release flat "+k,rel[k],p.frozen[k]);eq("Activation "+k,a[k],p.frozen[k]);}
eq("Release flat peer",rel.peer,p.frozen.control_peer);eq("Release exact status",rel.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
eq("Activation peer",a.peer,p.frozen.control_peer);eq("Activation release",a.release,p.frozen.release);eq("Activation stage",a.stage_commit,p.expected_run.stage);
eq("Activation counts",[a.source_count,a.full_public_type_count,a.ordered_audit_count,a.prior_provider_compiler_invocations_authorized],[3,12,12,0]);eq("No automatic retry",a.automatic_retry_allowed,false);
eq("Actual stage readback",d.documents.stage_readback.data.commit,p.expected_run.stage);eq("Stage all paths exact",d.documents.stage_readback.data.status,"ALL_PATHS_MATCH");eq("Stage numeric zero mismatches",d.documents.stage_readback.data.mismatches,0);eq("Stage exact path count",d.documents.stage_readback.data.paths,126);
eq("Original runtime literal",p.expected_runtime,prior.expected_runtime);eq("Standard axioms literal",p.allowed_axioms,prior.allowed_axioms);eq("SDK modules literal",p.official_sdk_modules,prior.official_sdk_modules);
eq("Dynamic structure counts",[...p.targets.map(t=>t.public_type_audit.structure_field_count)],[0,0,0]);eq("Schema structure contract",s.structure_projection_count_contract.current_order,[0,0,0]);
eq("Prior actual Native13 observation",p.prior_actual_authority.observation,d.documents.native13_adoption.data.observer_result);
eq("Held separate actual admission",p.held_base_safety_actual_authority.adoption,d.documents.held_adoption.pin);eq("Held authority literal",p.held_base_safety_actual_authority,prior.held_base_safety_actual_authority);
eq("Held no source consumption",p.held_base_safety_actual_authority.source_consumption_delta,0);
eq("Native11 zero-entry history literal",p.historical_native11_pre_entry,prior.historical_native11_pre_entry);eq("Prior actual authority adoption",p.prior_actual_authority.adoption,d.documents.native13_adoption.pin);
eq("Partial outcome contract literal",s.partial_contract,d.documents.prior_schema.data.partial_contract);
eq("Actual-only admission contract literal",s.admission_contract,d.documents.prior_schema.data.admission_contract);
eq("All outcome names literal",s.outcomes,d.documents.prior_schema.data.outcomes);
eq("Optional GitHub job fields contract literal",s.jobs_metadata_contract,d.documents.prior_schema.data.jobs_metadata_contract);
eq("Activation encoding contract literal",s.activation_encoding,d.documents.prior_schema.data.activation_encoding);
ok("Syntax parsed without invocation",d.syntax_only===true);eq("Author actual observer calls",s.execution.actual_observer_invocations_by_author,0);
const findings=checks.filter(c=>!c.pass);
return {schema:"P196_NATIVE14_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_DERIVATIVE_AND_BINDING_CHECKS_PASS",comparisons:checks.length,findings,checks,actual_observer_invocations:0,native_invocations:0,endpoint_requests:0,ref_actions:0};
}