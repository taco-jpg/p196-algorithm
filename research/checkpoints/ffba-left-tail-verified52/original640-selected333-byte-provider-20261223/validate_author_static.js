function validateProvider333(files,H,transformSource,mappings){
 const checks=[],ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,same=(a,b)=>eq(canon(a),canon(b)),ident=t=>({bytes:H.bytesOf(t).length,sha256:H.sha256(t),git_blob:H.gitBlob(t)});
 const parse=k=>JSON.parse(files[k]),spec=parse("copy640_spec.json"),core=parse("core667.json"),priorCore=parse("history/core655.json"),accept=parse("original640_acceptance.json"),plan=parse("original640_target_plan.json"),cat=parse("original640_provider_catalog.json"),prior=parse("prior_selected321_pairs.json"),rows=parse("selected333_pairs.json"),contract=parse("consumer_contract.json"),metadata=parse("retained_artifact_metadata.json"),commit=parse("root_authority/publication_commit.json"),closure=parse("root_authority/accepted333_closure.json");
 const code=files["copy_original640_selected333.py"],old=files["history/copy_original639_selected321.py"],transform=new Function("return "+transformSource)(),tr=transform(old,mappings);
 ck("exact_reproducible_scope_only_transform",tr.text===code);ck("previous_executed_provider_exact",H.sha256(old)==="d704c7ab6e52edb31826566ee0816efe686572eb0ef00e4bce5d3d3031ab97e1");
 ck("current_script_and_spec_contract_pins",same(ident(code),contract.script_identity)&&same(ident(files["copy640_spec.json"]),contract.specification_identity));
 ck("source_embeds_exact_spec_and_core",code.includes('SPEC_SHA = "'+H.sha256(files["copy640_spec.json"])+'"')&&code.includes('CORE_SHA = "'+H.sha256(files["core667.json"])+'"'));
 ck("current_artifact_binding",metadata.artifacts.length===1&&same(metadata.artifacts[0],accept.original_artifact)&&same(spec.artifact,{id:metadata.artifacts[0].id,size_in_bytes:metadata.artifacts[0].size_in_bytes,sha256:metadata.artifacts[0].digest.slice(7),workflow_run:metadata.artifacts[0].workflow_run}));
 ck("actual_publication_commit",commit.sha===spec.authority.accepted_publication&&commit.tree.sha===spec.authority.accepted_tree&&commit.parents.length===1&&commit.parents[0].sha==="6294f26dbc3b9a0b3c85b6ff0432e3bbe2e3ccb7");
 ck("authority667_preserves_all655_tuples",core.accepted_count===667&&core.pairs.length===667&&eq(core.pairs.slice(0,655),priorCore.pairs)&&core.previous_core_sha256===H.sha256(files["history/core655.json"]));
 ck("root_exact12_prefix",accept.status==="ACCEPTED_EXACT_FIRST_TWELVE_ORIGINAL_MODULES_ONLY"&&accept.previous_accepted_count===655&&accept.accepted_count===667&&eq(accept.accepted_ordinals,Array.from({length:12},(_,i)=>656+i))&&eq(accept.new_pairs,core.pairs.slice(655))&&accept.whole_batch_passed===false&&accept.whole_batch_acceptance===false);
 ck("original_run_job_head_exact",accept.run===52065174363&&accept.job===160987018538&&accept.attempt===1&&accept.original_candidate==="1a27fa7da6fbe3853f82cd62211394c3529b2f33"&&spec.original.acceptance_sha256===H.sha256(files["original640_acceptance.json"]));
 ck("frozen38_plan235audits",plan.accepted_catalog_unchanged===655&&plan.targets.length===38&&plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===235&&plan.paths.new_target_work_child==="p196_native640_even_opening_remaining");
 ck("prior321_literal_catalog",same(prior,[...cat.providers.original639].sort((a,b)=>a.ordinal-b.ordinal))&&prior.length===321&&cat.union_pairs===321&&cat.current_tuple_authority===655&&plan.provider_catalog.sha256===H.sha256(files["original640_provider_catalog.json"]));
 ck("exact_failed13_unattempted25",accept.failed_target.position===13&&accept.failed_target.module===plan.targets[12].module&&eq(accept.unattempted_targets,plan.targets.slice(13).map(t=>t.module))&&accept.unattempted_targets.length===25);
 ck("fixed_selection_and_bytes",rows.length===333&&spec.selected_pairs===333&&spec.selected_source_object_members===666&&spec.opened_member_body_limit===667&&spec.selected_pair_bytes===251339271&&spec.selected_total_bytes===811755849);
 ck("selected_manifest_exact",spec.selected_manifest.path==="selected333_pairs.json"&&same(ident(files["selected333_pairs.json"]),Object.fromEntries(Object.entries(spec.selected_manifest).filter(([k])=>k!=="path"))));
 for(const[path,pin]of Object.entries(spec.input_pins))ck("pinned_input:"+path,typeof files[path]==="string"&&same(ident(files[path]),pin));
 const byOld=new Map(prior.map(x=>[x.module,x])),byNew=new Map(accept.successful_targets.map(x=>[x.module,x])),byPlan=new Map(plan.targets.map(x=>[x.module,x])),emitted=new Set(),groups={};
 let sum=0,last=0;
 for(const r of rows){
  const label="selected"+r.ordinal+":"+r.module,tuple=core.pairs[r.ordinal-1],orig=byOld.get(r.module)||byNew.get(r.module),fresh=byNew.has(r.module),np=byPlan.get(r.module);
  ck(label+":order_and_exact_tuple",r.ordinal>last&&r.ordinal<=667&&!emitted.has(r.module)&&["module","imports","source_sha256","object_sha256"].every(k=>same(r[k],tuple[k])));
  ck(label+":accepted_dependency_closure",r.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));
  ck(label+":precise_provenance",!!orig&&r.original_location==="p196_native640_even_opening_remaining/lean"&&r.provenance===(fresh?"ORIGINAL640_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL640_SELECTED321_INPUT")&&(fresh?r.ordinal===655+orig.position:r.ordinal===orig.ordinal));
  if(fresh)ck(label+":original_source_object_locations",orig.original_builder_result.source==="/home/runner/work/_temp/"+r.original_location+"/"+r.module.replaceAll(".","/")+".lean"&&orig.object_path===orig.original_builder_result.source.slice(0,-5)+".olean"&&orig.source_sha256===r.source_sha256&&orig.object_sha256===r.object_sha256&&same(np.direct_imports,r.imports));
  for(const[k,ext]of[["source",".lean"],["object",".olean"]]){
   const q=r[k],relative=r.module.replaceAll(".","/")+ext,size=fresh?(k==="source"?np.source_bytes:orig.object_bytes):orig[k].bytes;
   ck(label+":"+k+"_identity",q.relative===relative&&q.bytes===size&&q.bytes>0&&q.bytes<=67108864&&q.sha256===r[k+"_sha256"]&&q.archive_suffix===r.original_location+"/"+relative&&q.original_absolute_path==="/home/runner/work/_temp/"+q.archive_suffix);
   ck(label+":"+k+"_unobserved_archive_claims",q.full_archive_member===null&&q.crc32===null&&q.archive_mode===null&&q.mode==="0444"&&q.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");sum+=q.bytes;
  }
  groups[r.provenance]=(groups[r.provenance]||0)+1;last=r.ordinal;emitted.add(r.module);
 }
 ck("provenance_union_exact",same(groups,{ORIGINAL640_SELECTED321_INPUT:321,ORIGINAL640_ACCEPTED_SUCCESS_PREFIX:12})&&same(groups,spec.selected_groups)&&sum===251339271&&new Set([...byOld.keys(),...byNew.keys()]).size===333&&[...byOld.keys(),...byNew.keys()].every(m=>emitted.has(m))&&!emitted.has(accept.failed_target.module));
 const work="p196_native640_original639_copy321",rt=spec.auxiliary_runtime_archive;
 ck("same_saved_runtime_only",rt.bytes===560416578&&rt.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&rt.archive_suffix===work+"/"+rt.relative&&rt.original_absolute_path==="/home/runner/work/_temp/"+rt.archive_suffix&&rt.full_archive_member===null&&rt.crc32===null&&rt.archive_mode===null);
 ck("transport_bounds_only",spec.guards.max_archive_expanded_bytes===1065866479&&spec.guards.max_archive_expanded_bytes===spec.artifact.size_in_bytes&&spec.guards.transport_disk_free_minimum_bytes===1065866479+811755849+67108864&&spec.guards.max_archive_members===10000&&spec.guards.max_accepted_source_or_object_member_bytes===67108864);
 ck("actual_upload_retains_roots",["p196_native640_even_opening_remaining",work].every(x=>files["evidence/original_workflow.yml.txt"].includes("            $"+"{{ runner.temp }}/"+x+"\n"))&&files["evidence/original_workflow.yml.txt"].includes("          compression-level: 0\n"));
 ck("no_native_or_original_execution_added",!/\b(?:subprocess|os\.system|eval|exec)\s*[.(]/.test(code)&&!code.includes("original_console")&&!code.includes("fetch_workflow_job_logs")&&contract.zero_counters.length===9);
 const targetNames=new Set(closure.target_modules),seen=new Set(),byCore=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}]));
 function walk(n){if(targetNames.has(n)||seen.has(n))return;const r=byCore.get(n);if(!r){if(n.startsWith("P196."))throw Error("missing "+n);return;}seen.add(n);for(const d of r.imports)walk(d);}
 for(const t of plan.targets.slice(12))for(const d of t.direct_imports)walk(d);
 ck("independent_transitive333_closure",closure.target_modules.length===26&&closure.pair_count===333&&seen.size===333&&rows.every(r=>seen.has(r.module))&&same(closure.pairs,core.pairs.map((p,i)=>({...p,ordinal:i+1})).filter(p=>seen.has(p.module))));
 return{checks,counts:{selected:rows.length,pair_bytes:sum,runtime_bytes:rt.bytes,selected_total:sum+rt.bytes,opened_bodies:667},transform:tr};
}
