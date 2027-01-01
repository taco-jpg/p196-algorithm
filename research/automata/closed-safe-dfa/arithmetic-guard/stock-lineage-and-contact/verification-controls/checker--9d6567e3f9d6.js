function checkGuard36(x,H,codec){
 const checks=[],canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(label,a,b)=>checks.push({label,passed:JSON.stringify(canon(a))===JSON.stringify(canon(b))}),ok=(label,v)=>eq(label,!!v,true),pin=H.textPin;
 const m=x.manifest,s=x.selection,a=x.authority,z=x.preentry,f=x.failure;
 eq("authority schema/status/authorization",[a.schema,a.status,a.execution_authorized],["P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1","DISABLED_REVIEW_REQUIRED",false]);
 eq("current generation schemas",[m.schema,s.schema],["P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1","P196_ORIGINAL_GUARD36_EXACT_SELECTION_V1"]);
 eq("manifest identity",a.manifest,pin(x.raw.manifest));eq("selection identity",m.selection,pin(x.raw.selection));
 eq("literal selection and manifest",Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k))));
 for(const k of x.shared)eq("shared input "+k,m[k],a[k]);
 for(const k of ["build_order","public_type_audits_by_module","counts","current_consumption_context"])eq("unchanged "+k,m[k],x.parent_manifest[k]);
 eq("exact58/19/75/61/source/driver/object scope",[m.counts.restored_qualified_objects,m.counts.new_guard_sources,m.counts.new_public_types,m.counts.total_source_ordered_axioms,m.counts.source_bytes,m.counts.driver_bytes,m.counts.restored_object_bytes],[58,19,75,61,232310,99038,38653904]);
 eq("exact960 context",x.context.count,960);
 eq("exact inherited append order",x.context.excluded_source_ids,x.previous_context.excluded_source_ids.concat(x.context.entered_guard34.map(r=>r.source.git_blob)));
 for(const name of ["bundle","types","graph","owner"]){eq(name+" entire bytes unchanged",x.raw[name],x.parent_raw[name]);eq(name+" exact inherited digest",pin(x.raw[name]),pin(x.parent_raw[name]));}
 const map=x.successor_map,prior=x.prior_successor_map,extra={
 "93fac4b9379131f89e00c40992d3db40b9a29b15":"0fe24f7155cb7c8d437b743de35e658f7a7b1e1d",
 "c427153d20782ccc54aa55d8756c0922bd472fea":"845def6c4bcb5a3d70f812bca3cd943d37f24a77",
 "6fe2f84407e68f48c24c40171283d475fad41be4":"e73cf055da4434cd84d90baa2c4b74f1b0f5cfd8"};
 eq("exact seven-map projection",map,{...prior,...extra});eq("old map has four entries",Object.keys(prior).length,4);
 let changed=0,oldFailures=0;
 eq("fourteen prior uninvoked records",x.context.guard34_uninvoked.length,14);
 for(const r of x.context.guard34_uninvoked){const t=m.build_order.find(v=>v.module===r.module),old=r.source.git_blob;ok(r.module+" target present",t);eq(r.module+" exact current identity",t&&t.source.git_blob,map[old]||old);ok(r.module+" prior unconsumed",!x.context.excluded_source_ids.includes(old));ok(r.module+" current unconsumed",t&&!x.context.excluded_source_ids.includes(t.source.git_blob));if(old in map)changed++;if(t&&(prior[old]||old)!==t.source.git_blob)oldFailures++;}
 eq("seven replacements/seven unchanged/three old failures",[changed,14-changed,oldFailures],[7,7,3]);
 eq("Root closure whole identity",pin(x.preentry_raw),m.guard35_pre_entry_snapshot.closure);eq("original failure whole identity",pin(x.failure_raw),m.guard35_pre_entry_snapshot.controller_failure);
 eq("exact zero-entry schema/status",[z.schema,z.status],["P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1","CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"]);
 eq("no complete source partition",z.source_result_partition_complete,false);
 eq("zero entry/execution/admissions",z.execution_facts,{failed_in_validate_inputs_before_restoration:true,official_sdk_install_started:false,source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0});
 eq("zero original failure markers",[f.confirmed_process_starts,f.consumed_markers],[[],[]]);
 eq("original failure reference",z.controller_failure,m.guard35_pre_entry_snapshot.controller_failure);
 eq("unchanged qualified pool",z.unchanged_qualified_pool,x.actual58_pin);eq("unchanged consumption authority",z.unchanged_consumption_context,m.current_consumption_context);
 eq("original35 exact run/job/attempt",[z.run_id,z.job_id,z.attempt,z.workflow_run_number],[53101158695,164434244347,1,1]);
 for(const k of ["controller","authority","workflow"])eq("original35 "+k,z[k],pin(x.parent_raw[k]));
 eq("Root factual findings",z.findings,[]);ok("Root factual checks pass",z.checks.length===27&&z.checks.every(r=>r.ok===true));
 eq("nineteen unentered records",z.unentered_selected_sources.length,19);
 for(const[i,r]of z.unentered_selected_sources.entries()){const t=m.build_order[i];eq("unentered"+i+" index/module",[r.index,r.module],[i,t.module]);eq("unentered"+i+" source",r.source,t.source);eq("unentered"+i+" driver",r.driver,t.public_type_audit.source);eq("unentered"+i+" status",r.status,"NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE");ok("selected"+i+" never consumed",!x.context.excluded_source_ids.includes(t.source.git_blob));}
 for(const[tag,d]of Object.entries(x.code_inverses)){eq(tag+" before digest",pin(d.whole_before),d.before_pin);eq(tag+" after digest",pin(d.whole_after),d.after_pin);let v=d.whole_before;for(const[i,r]of d.regions.entries()){eq(tag+" forward region"+i,v.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);v=v.slice(0,r.start_utf16)+r.after+v.slice(r.start_utf16+r.before.length);}eq(tag+" complete forward",v,d.whole_after);v=d.whole_after;for(const r of d.regions.slice().reverse())v=v.slice(0,r.start_utf16)+r.before+v.slice(r.start_utf16+r.after.length);eq(tag+" complete reverse",v,d.whole_before);eq(tag+" current bytes",d.whole_after,x.raw[tag]);}
 for(const[name,d]of Object.entries(x.data_inverses)){eq(name+" structured forward",JSON.stringify(codec.applyDelta(JSON.parse(x.parent_raw[name]),d.delta,false),null,2)+"\n",x.raw[name]);eq(name+" structured reverse",JSON.stringify(codec.applyDelta(JSON.parse(x.raw[name]),d.delta,true),null,2)+"\n",x.parent_raw[name]);eq(name+" old data digest",pin(x.parent_raw[name]),d.before);eq(name+" new data digest",pin(x.raw[name]),d.after);}
 const snippets=[
 ["disabled status",x.raw.controller,'PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'],
 ["manifest binding",x.raw.controller,"MANIFEST_PIN="+JSON.stringify(pin(x.raw.manifest))],
 ["authority binding",x.raw.controller,"AUTHORITY_PIN="+JSON.stringify(pin(x.raw.authority))],
 ["workflow controller",x.raw.workflow,"CONTROLLER_PIN="+JSON.stringify(pin(x.raw.controller))],
 ["temp writer",x.raw.workflow,'root/"original-guard36-ACTIVATE.json"'],
 ["temp reader",x.raw.controller,'/"original-guard36-ACTIVATE.json"'],
 ["uppercase stage",x.raw.controller,'CHECKPOINT_ROOT+"/CONTROLLER.py"'],
 ["sole trigger",x.raw.workflow,"research/checkpoints/494839-original-guard36/ACTIVATE.json"],
 ["exact Root closure emission",x.raw.validate,'(OUT/"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json").write_bytes(preentry35_raw)'],
 ["exact failure emission",x.raw.validate,'(OUT/"ORIGINAL35_CONTROLLER_FAILURE.json").write_bytes(failure35_raw)'],
 ["snapshot input receipt",x.raw.validate,'"guard35_pre_entry_snapshot":m["guard35_pre_entry_snapshot"]'],
 ["literal admitted34 result schema",x.raw.finalizer,"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1"],
 ["whole saved58 helper",x.raw.controller,x.saved58_helper]];
 for(const[label,raw,snippet]of snippets)ok(label,typeof snippet==="string"&&snippet.length>0&&raw.includes(snippet));
 eq("bounded code changes",Object.fromEntries(Object.entries(x.code_inverses).map(([k,d])=>[k,d.regions.length])),{controller:12,workflow:11,validate:8,main:4,finalizer:1});
 const failures=checks.filter(r=>!r.passed);return{schema:"P196_ORIGINAL_GUARD36_BOUNDED_AUTHOR_CHECKS_V1",status:failures.length?"FAILED":"PASS",comparisons:checks.length,failures:failures.length,checks,scope:"Exact changed generation, seven-successor map, historical35 zero-entry joins, complete inverses and literal source/type/provider reuse.",execution:{Lean:false,validator:false,controller:false,provider:false,imported_type:false,observer:false,original_endpoint:false,ref:false}};
}
