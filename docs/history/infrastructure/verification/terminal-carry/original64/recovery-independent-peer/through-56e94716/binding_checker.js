
function reviewRecovery64Bindings(ctx,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]),check=(id,p)=>checks.push({id,pass:!!p});
 const a=ctx.api,i=ctx.index,h=ctx.handoff,p=ctx.preparation,map=ctx.map,inv=ctx.inverse;
 for(const k of ["script","workflow","template"])check("api:whole_"+k,eq(a["whole_"+k],inv[k]));
 check("api:preparation_full",eq(a.full_preparation,p));
 check("api:preparation_pin",same(a.preparation,ctx.pins.preparation));
 const keys={recovery64_script:"script",recovery64_workflow:"workflow",recovery64_template:"template",recovery64_inverse:"inverse"};
 for(const [key,name]of Object.entries(keys))check("api:current:"+key,same(a.current[key],ctx.pins[name]));
 for(const [key,name]of Object.entries({script:"script",workflow:"workflow",disabled_template:"template",whole_inverse:"inverse",complete_api:"api",preparation:"preparation",checker:"author_checker",checks:"author_checks"}))check("index:"+key,same(i[key],ctx.pins[name]));
 for(const [key,name]of Object.entries({index:"index",script:"script",workflow:"workflow",disabled_template:"template",whole_inverse:"inverse",complete_api:"api",preparation:"preparation"}))check("handoff:"+key,same(h[key],ctx.pins[name]));
 check("original_metadata:same",eq(i.original,p.original));
 const expected={run:52899638109,job:163771010839,head:"de643e2ee28598ec1c566d301696a7cda7c55a25",attempt:1,reported_conclusion:"failure",artifact:{id:18302819255,bytes:31382091,sha256:"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"}};
 for(const[k,v]of Object.entries(expected))check("original_metadata:"+k,eq(p.original[k],v));
 check("prior_wrapper_scope",p.retrieval.bounded_log_gets===2&&p.retrieval.authority==="Root report only; author made no original acquisition"&&p.retrieval.original_source_invocations===null&&p.retrieval.original_outcomes===null);
 check("artifact_reference_unread",p.retrieval.executor_access===false&&typeof p.retrieval.artifact_file_reference==="string");
 check("additional_optional_get",p.scope.job_log_api_gets===1&&p.scope.job_log_optional===true&&p.scope.automatic_retry===false&&p.scope.job_log_max_bytes===67108864);
 check("root_activation_interface",h.activation.owner==="Root"&&h.activation.control_path==="research/checkpoints/494839-native64-recovery/ACTIVATE.json"&&h.activation.required_status==="ROOT_AUTHORIZED_NATIVE64_EVIDENCE_RECOVERY");
 check("root_activation_fields",eq(h.activation.required_fields,["expected_parent","independent_peer"]));
 check("physical_count",map.files.length===13&&new Set(map.files.map(x=>x.path)).size===13);
 const known=new Map(Object.values(ctx.pins).map(x=>[x.git_blob,x]));
 for(const f of map.files)check("physical:"+f.path,same(f,known.get(f.git_blob)));
 for(const f of i.files)check("index_custody:"+f.path,map.files.some(x=>x.path===f.path&&same(x,f)));
 for(const f of h.files)check("handoff_custody:"+f.path,map.files.some(x=>x.path===f.path&&same(x,f)));
 check("template_old_full",inv.template.before_text===ctx.old_template);
 check("template_old_pin",same(H.textPin(ctx.old_template),inv.template.before));
 check("counts:edits",i.counts.script_edit_groups===12&&i.counts.script_replacement_sites===18&&i.counts.workflow_edit_groups===5&&i.counts.workflow_replacement_sites===7);
 return{schema:"P196_NATIVE64_RECOVERY_INDEPENDENT_BINDING_CHECKS_V1",counts:{checks:checks.length,failures:checks.filter(x=>!x.pass).length},checks,failures:checks.filter(x=>!x.pass),qualification:"Original run/artifact identities derive from Root's supplied report. No original endpoints or unread artifact reference were acquired by this reviewer."};
}
