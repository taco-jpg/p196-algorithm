function guard30Primary(d,c) {
 const r=d.raw,j=d.json,m=j.manifest,a=j.authority,p=j.parent_manifest;
 c("authority general schema",a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
 c("disabled authority and controller",a.status==="DISABLED_REVIEW_REQUIRED"&&a.execution_authorized===false&&r.controller.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'));
 c("manifest/task",m.schema==="P196_ORIGINAL_GUARD30_NATIVE_MANIFEST_V1"&&m.task===a.task&&m.task==="root494839-original-guard30");
 c("primary pins",r.controller.includes("MANIFEST_PIN="+JSON.stringify(d.pins.manifest))&&r.controller.includes("AUTHORITY_PIN="+JSON.stringify(d.pins.authority))&&r.workflow.includes("CONTROLLER_PIN="+JSON.stringify(d.pins.controller)));
 c("authority manifest",equal(a.manifest,d.pins.manifest));
 for(const k of Object.keys(p))if(k!=="schema"&&k in j.parent_authority)c("shared "+k,equal(m[k],a[k]));
 c("current29 snapshot shared",equal(m.guard29_consumption_snapshot,a.guard29_consumption_snapshot));
 c("exact counts",equal(m.counts,{...p.counts,source_bytes:200404}));
 const clean=(o,omit)=>Object.fromEntries(Object.entries(o).filter(([k])=>!omit.includes(k)));
 c("selection literal",equal(clean(j.selection,["schema","status"]),clean(m,["schema","selection"]))&&j.selection.schema==="P196_ORIGINAL_GUARD30_EXACT_SELECTION_V1");
 for(const k of ["controller","authority","workflow","manifest","selection"])c("template "+k,equal(j.template[k],d.pins[k]));
 c("template disabled",j.template.stage_commit===null&&j.template.status==="DISABLED_TEMPLATE_NOT_ACTIVATION");
 c("temp30 exact writer reader",r.workflow.includes('"original-guard30-ACTIVATE.json"')&&r.controller.includes('"original-guard30-ACTIVATE.json"')&&!r.controller.includes('"original-guard29-ACTIVATE.json"'));
 c("uppercase stage path",r.controller.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"')&&j.interface.primary_paths.controller===m.checkpoint_root+"/CONTROLLER.py");
 c("workflow execution bounds",r.workflow.includes("branches: [main]")&&r.workflow.includes("contents: read")&&r.workflow.includes("actions: read")&&r.workflow.includes("cancel-in-progress: false")&&r.workflow.includes("github.run_attempt == 1"));
 function parts(t){const h=[...t.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)[(:]/gm)];return Object.fromEntries(h.map((x,i)=>[x[1],t.slice(x.index,h[i+1]?.index??t.length)]));}
 const before=parts(r.parent_controller),after=parts(r.controller);c("all function names literal",equal(Object.keys(before),Object.keys(after)));
 for(const k of Object.keys(before))if(!["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"].includes(k))c("literal function "+k,before[k]===after[k]);
 c("activation only temp namespace",after.activation_guard.replaceAll("original-guard30","original-guard29")===before.activation_guard);
 c("main gate unchanged",r.main.replaceAll('        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],\n',"").replaceAll("original-guard30-","original-guard29-").replaceAll("ORIGINAL_GUARD30_","ORIGINAL_GUARD29_")===r.parent_main);
 c("finalizer only current schema",r.finalizer.replace("P196_GUARD30_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1","P196_GUARD29_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1")===r.parent_finalizer);
 const gate=t=>t.slice(t.indexOf("    for i,t in enumerate(targets):"),t.indexOf("    all_rows="));c("entire source type gate literal",gate(r.validate)===gate(r.parent_validate));
}

function guard30Additional(d,c){
 const j=d.json,m=j.manifest,p=j.parent_manifest,b=j.bundle,pb=j.parent_bundle,t=j.types,pt=j.parent_types;
 c("47 provider rows literal",equal(j.graph.providers,j.parent_graph.providers)&&equal(j.owner.current_owners.slice(0,47),j.parent_owner.current_owners.slice(0,47)));
 c("source0 peer and API",equal(m.build_order[0].source,j.repair_peer.subject.source)&&equal(m.build_order[0].source,j.repair_api.subject.source)&&m.build_order[0].source_authority_binding.peer_status===j.repair_peer.status&&equal(m.build_order[0].independent_peer,d.pins.repair_peer)&&equal(m.build_order[0].author_api,d.pins.repair_api));
 for(let i=0;i<14;i++){c("source bytes "+i,equal(textPin(b.rows[i].full_source),m.build_order[i].source));c("driver literal "+i,b.rows[i].full_driver===pb.rows[i].full_driver&&equal(b.rows[i].driver,pb.rows[i].driver)&&equal(textPin(b.rows[i].full_driver),m.build_order[i].public_type_audit.source));if(i)c("uninvoked complete target "+i,equal(m.build_order[i],p.build_order[i])&&equal(b.rows[i],pb.rows[i]));}
 c("source/driver bytes",b.source_bytes===200404&&b.driver_bytes===72788&&b.rows.reduce((n,x)=>n+textPin(x.full_source).bytes,0)===200404);
 for(let i=0;i<82;i++){const x=t.rows[i],y=pt.rows[i];c("header/example literal "+i,x.complete_source_header===y.complete_source_header&&x.complete_source_type===y.complete_source_type&&x.complete_imported_example===y.complete_imported_example&&equal(x.driver,y.driver));if(x.source_index)c("complete type row literal "+i,equal(x,y));else{const z=j.repair_api.complete_declarations[x.source_declaration_path[1]];c("current declaration/offset "+i,z.full_declaration===x.complete_source_declaration&&z.full_header===x.complete_source_header&&d.raw.repair_source.slice(x.source_header_start_utf16,x.source_header_end_utf16)===x.complete_source_header&&equal(x.api,d.pins.repair_api)&&equal(x.source,d.pins.repair_source));}}
 c("all type module rows",equal(t.modules.slice(1),pt.modules.slice(1))&&equal(t.modules[0],{...pt.modules[0],source:d.pins.repair_source,api:d.pins.repair_api}));
 c("exact dependency selection",equal(j.graph.selected,m.build_order.map(x=>({index:x.index,module:x.module,source:x.source,imports:x.imports})))&&equal(j.graph.module_order,j.parent_graph.module_order));
 const q=j.actual29_context,old=j.parent_context,a=j.actual29_adoption,z=j.actual29_batch,cu=j.actual29_custody;
 c("941 exact exclusion",q.count===941&&q.prior_count===940&&equal(q.prior_context,d.pins.parent_context)&&equal(q.excluded_source_ids,[...old.excluded_source_ids,...q.entered_guard29.map(x=>x.source.git_blob)].sort())&&new Set(q.excluded_source_ids).size===941&&!m.build_order.some(x=>q.excluded_source_ids.includes(x.source.git_blob)));
 c("actual zero-admission outcome",a.source_and_type_admissions.length===0&&a.findings.length===0&&z.results.length===1&&z.results[0].status==="REJECTED"&&z.results[0].original.status==="REJECTED"&&!z.results[0].usable_fresh_object&&z.imported_type_audit_results.length===0&&equal(a.consumed,q.entered_guard29)&&equal(a.uninvoked,q.guard29_uninvoked));
 c("actual custody",cu.run_id===z.run_id&&cu.activation_commit===z.head&&equal(cu.controller,d.pins.parent_controller)&&equal(cu.authority,d.pins.parent_authority)&&equal(cu.workflow,d.pins.parent_workflow));
 c("actual schemas",d.raw.validate.includes(q.schema)&&d.raw.validate.includes(q.status)&&d.raw.validate.includes(a.status));
 for(let i=1;i<14;i++)c("actual uninvoked "+i,q.guard29_uninvoked[i-1].index===i&&equal(q.guard29_uninvoked[i-1].source,m.build_order[i].source)&&equal(j["actual29_uninvoked_"+i],z.uninvoked[i-1])&&z.uninvoked[i-1].compiler_invocations===0);
 for(const[k,v]of Object.entries(m.guard29_consumption_snapshot))c("actual snapshot "+k,equal(v,d.pins["actual29_"+k]));
 c("controller inverse complete",j.controller_inverse.complete_before_utf8===d.raw.parent_controller&&j.controller_inverse.complete_after_utf8===d.raw.controller);
 c("workflow inverse complete",j.workflow_inverse.complete_before_utf8===d.raw.parent_workflow&&j.workflow_inverse.complete_after_utf8===d.raw.workflow&&d.raw.workflow.replace("CONTROLLER_PIN="+JSON.stringify(d.pins.controller),"CONTROLLER_PIN="+JSON.stringify(d.pins.parent_controller)).replaceAll("guard30","guard29")===d.raw.parent_workflow);
 for(const x of j.data_inverse.documents)c("data inverse pins "+x.name,equal(x.before,textPin(d.raw["parent_"+x.name]))&&equal(x.after,textPin(d.raw[x.name]))&&x.forward_reverse_byte_exact===true);
}

async function checkGuard30(locators,read){const checks=[],raw={},json={},pins=locators.inputs||locators;const c=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};for(const[name,pin]of Object.entries(pins)){raw[name]=await read(pin);c("immutable pin "+name,equal(textPin(raw[name]),pin));if(raw[name].trimStart().startsWith("{"))json[name]=JSON.parse(raw[name]);}const d={raw,json,pins};guard30Primary(d,c);guard30Additional(d,c);return{schema:"P196_GUARD30_AUTHOR_STATIC_CHECKS_V1",status:"CORRECTED_DISABLED_BINDING_CHECKED",comparisons:checks.length,findings:[],checks,scope:{providers:47,sources:14,types:82,audits:65,source_bytes:200404,driver_bytes:72788},execution:{controller:0,workflow:0,source:0,type:0,provider:0,original_endpoints:0,native:0,refs:0}};}
