function checkTransportCaller(){
 const b=load("hc3:BASE_CALLER"),c=load("g76s3:CALLER_DRAFT"),P=load("g76s3:NATIVE_PLAN"),D=load("g76s3:PLAN_DRAFT"),cfg=load("g76s3:CONFIG"),core=load("g76s3:CORE_GROUP"),rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(label,pass)=>rows.push({label,pass:!!pass});
 const changed=new Set("branch parent_commit verified_dependency_count restoration_helper publication_helper controller_sha256 accepted_context modules files target_order targets target_reachable_project_dependencies target_reachable_project_dependency_count scope selected_hosted_dual_copy selected_hosted_adjacent_copy accepted_after322_groups public_files".split(" "));
 for(const k of Object.keys(b))if(!changed.has(k))add("literal baseline field:"+k,eq(b[k],c[k]));
 add("one target and seven endpoints",eq(c.target_order,load("g76s3:TARGET_SPEC").source_order)&&Object.keys(c.targets).length===1&&c.targets[c.target_order[0]].endpoints.length===7);
 add("current exact status/branch/parent",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT"&&c.branch===cfg.branch&&c.parent_commit===cfg.native_candidate_parent_for_packet);
 add("flat1059 map",eq(c.files,load("g76s3:STAGED_FILES").files)&&Object.keys(c.files).length===1059);
 add("selected439 map",eq(c.modules,load("g76s3:SELECTED_MODULES"))&&Object.keys(c.modules).length===439&&c.verified_dependency_count===439);
 add("all438 old modules literal",Object.keys(b.modules).length===438&&Object.entries(b.modules).every(([k,v])=>eq(v,c.modules[k])));
 add("only Core added",eq(Object.keys(c.modules).filter(k=>!Object.hasOwn(b.modules,k)),["P196.N228LapRotation.Core"]));
 add("41 old groups literal plus exact Core",c.accepted_after322_groups.length===42&&eq(c.accepted_after322_groups.slice(0,41),b.accepted_after322_groups)&&eq(c.accepted_after322_groups[41],core));
 add("original2/9 dictionaries literal",eq(c.original_minimal2_inputs_api,core.original_publication_helper)&&eq(c.original_minimal2_caller_envelope,core.original_caller_envelope));
 add("base438 pin",eq(c.base438_context,cfg.baseline_selected_context));
 add("all11972 old public rows literal",Object.keys(b.public_files).length===11972&&Object.entries(b.public_files).every(([k,v])=>eq(v,c.public_files[k])));
 add("exact111 new aliases",load("g76s3:NEW_PUBLIC_PINS").length===111&&Object.keys(c.public_files).length===12083&&load("g76s3:NEW_PUBLIC_PINS").every(p=>eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes})));
 const pub=(p,label)=>add(label,eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));
 for(const[k,p]of Object.entries(core.records))pub(p,"Core record:"+k);core.evidence.forEach((p,i)=>pub(p,"Core evidence:"+i));
 for(const[k,p]of Object.entries({base438:c.base438_context,old_helper:c.original_minimal2_inputs_api,old_envelope:c.original_minimal2_caller_envelope,wrapper:c.restoration_helper,publication:c.publication_helper,context:c.accepted_context,dual_helper:c.selected_hosted_dual_copy.helper,dual_plan:c.selected_hosted_dual_copy.plan,adjacent_helper:c.selected_hosted_adjacent_copy.helper,adjacent_plan:c.selected_hosted_adjacent_copy.plan}))pub(p,"direct strict alias:"+k);
 for(const r of load("g76s3:SOURCE_RECORDS").records)pub(r.source,"target source:"+r.module);
 add("current controls",eq(c.restoration_helper,D.controls.wrapper)&&eq(c.publication_helper,D.controls.publication_helper)&&c.controller_sha256===D.controls.gate.sha256);
 for(const[k,n]of [["dual","DUAL"],["adjacent","ADJACENT"]])add(n+" plan/helper/context/guard",eq(c["selected_hosted_"+k+"_copy"],P["selected_hosted_"+k+"_copy"])&&eq(load("g76s3:"+n+"_PLAN").outer_context,cfg.selected_context)&&load("g76s3:"+n+"_PLAN").native_guard===cfg.guard);
 const reached=new Set(),queue=[...c.target_order];while(queue.length){const n=queue.pop();if(reached.has(n))continue;const r=c.targets[n]||c.modules[n];if(!r)throw Error("Missing dependency");if(c.modules[n])reached.add(n);for(const dep of r.imports)if(Object.hasOwn(c.modules,dep))queue.push(dep);}
 add("exact144 dependency closure",eq([...reached].sort(),c.target_reachable_project_dependencies)&&reached.size===144&&c.target_reachable_project_dependency_count===144);
 add("all accepted pairs staged",Object.values(c.modules).every(r=>["source","object"].every(k=>c.files[r[k]]?.sha256===r[k+"_sha256"])));
 add("no accepted target rebuild",c.target_order.every(k=>!Object.hasOwn(c.modules,k)));
 add("strict resources and1/7",P.limits.cpu_seconds===1200&&P.limits.wall_seconds===1210&&P.limits.address_space_bytes===8589934592&&P.limits.threads===1&&P.limits.exact_current_publication_targets===1&&P.limits.exact_current_endpoint_audits===7);
 add("no new authority",c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false&&c.main_mutation_permitted===false&&P.guard_created===false&&P.ref_created===false);
 return{schema:"p196.transport-caller-author-checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,old_program_checks_replayed:false,consumer_execution:false,original_requests:0,caller_provider_requests:0};
}