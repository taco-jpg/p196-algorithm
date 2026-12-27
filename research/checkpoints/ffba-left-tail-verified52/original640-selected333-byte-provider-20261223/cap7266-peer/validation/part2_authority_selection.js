function(F,H){
 const checks=[],evidence={},check=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(n,a,b)=>check(n,JSON.stringify(stable(a))===JSON.stringify(stable(b)));
 const J=p=>JSON.parse(F[p]),core=J("core667.json"),oldCore=J("history/core655.json"),accepted=J("original640_acceptance.json"),spec=J("copy640_spec.json"),plan=J("original640_target_plan.json"),catalog=J("original640_provider_catalog.json"),prior=J("prior_selected321_pairs.json"),selected=J("selected333_pairs.json"),closure=J("root_authority/accepted333_closure.json");
 const byModule=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}]));
 eq("authority.count",core.accepted_count,667);eq("authority.pair_count",core.pairs.length,667);eq("authority.unique_modules",byModule.size,667);
 eq("authority.full655_prefix_literal",core.pairs.slice(0,655),oldCore.pairs);
 eq("authority.previous_count",oldCore.accepted_count,655);
 eq("authority.accepted_publication",spec.authority.accepted_publication,"44556d6e47bb19d09c5fc9342bb044609b1ead0c");
 eq("authority.publication_commit",J("root_authority/publication_commit.json").sha,spec.authority.accepted_publication);
 eq("authority.publication_tree",J("root_authority/publication_commit.json").tree.sha,spec.authority.accepted_tree);
 eq("authority.core_identity",H.sha256(F["core667.json"]),spec.authority.core_sha256);
 eq("accepted.status",accepted.status,"ACCEPTED_EXACT_FIRST_TWELVE_ORIGINAL_MODULES_ONLY");
 eq("accepted.counts",[accepted.previous_accepted_count,accepted.accepted_count],[655,667]);
 eq("accepted.ordinals",accepted.accepted_ordinals,Array.from({length:12},(_,i)=>656+i));
 eq("accepted.new_tuples",accepted.new_pairs,core.pairs.slice(655));
 eq("accepted.whole_batch_passed",accepted.whole_batch_passed,false);eq("accepted.whole_batch_acceptance",accepted.whole_batch_acceptance,false);
 eq("accepted.old_prefix_unchanged",accepted.accepted_prefix_unchanged,true);
 eq("accepted.original",[accepted.run,accepted.job,accepted.attempt,accepted.original_candidate,accepted.original_tree],[52065174363,160987018538,1,"1a27fa7da6fbe3853f82cd62211394c3529b2f33","aaccb263ef360078ada3f4d995050d8eeeb42bf7"]);
 eq("plan.scope",[plan.targets.length,plan.targets.reduce((n,r)=>n+r.expected_audits.length,0),plan.accepted_catalog_unchanged],[38,235,655]);
 eq("plan.catalog_pin",plan.provider_catalog.sha256,H.sha256(F["original640_provider_catalog.json"]));
 eq("catalog.counts",[catalog.union_pairs,catalog.selected_pairs,catalog.current_tuple_authority],[321,321,655]);
 eq("catalog.single_provider",Object.keys(catalog.providers),["original639"]);eq("catalog.no_extras",catalog.excluded_superset_modules,[]);
 eq("prior.exact_executed_catalog",prior,[...catalog.providers.original639].sort((a,b)=>a.ordinal-b.ordinal));
 eq("prior.count",prior.length,321);eq("prior.proof_bytes",prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0),237176409);
 eq("acceptance.first12_modules",accepted.successful_targets.map(r=>r.module),plan.targets.slice(0,12).map(r=>r.module));
 eq("acceptance.first12_positions",accepted.successful_targets.map(r=>r.position),Array.from({length:12},(_,i)=>i+1));
 eq("acceptance.first12_accepted",accepted.successful_targets.map(r=>r.module),core.pairs.slice(655).map(r=>r.module));
 eq("acceptance.failed_position",accepted.failed_target.position,13);eq("acceptance.failed_module",accepted.failed_target.module,plan.targets[12].module);
 eq("acceptance.failed_source",accepted.failed_target.source_sha256,plan.targets[12].source_sha256);
 eq("acceptance.unattempted",accepted.unattempted_targets,plan.targets.slice(13).map(r=>r.module));eq("acceptance.unattempted_count",accepted.unattempted_targets.length,25);
 const artifact=J("retained_artifact_metadata.json");
 eq("artifact.wrapper_keys",Object.keys(artifact),["artifacts"]);eq("artifact.exact_one",artifact.artifacts.length,1);
 eq("artifact.accepted_exact",artifact.artifacts[0],accepted.original_artifact);
 eq("artifact.identity",[accepted.original_artifact.id,accepted.original_artifact.size_in_bytes,accepted.original_artifact.digest],[17957729184,1065866479,"sha256:9400332fb24cf709c378a609efc9f041fbe07c0d30e0adb0f119ef8919b5df4d"]);
 eq("artifact.run_head",[accepted.original_artifact.workflow_run.id,accepted.original_artifact.workflow_run.head_sha],[accepted.run,accepted.original_candidate]);
 const priorBy=new Map(prior.map(r=>[r.module,r])),newBy=new Map(accepted.successful_targets.map(r=>[r.module,r])),planBy=new Map(plan.targets.map(r=>[r.module,r]));
 const root="p196_native640_even_opening_remaining/lean",absolute="/home/runner/work/_temp/"+root+"/",expectedMembers=[],expectedRows=[];
 eq("selected.count",selected.length,333);eq("selected.unique",new Set(selected.map(r=>r.module)).size,333);
 eq("selected.exact_union",selected.map(r=>r.module).sort(),[...priorBy.keys(),...newBy.keys()].sort());
 check("selected.failed_absent",!selected.some(r=>r.module===accepted.failed_target.module));
 check("selected.unattempted_absent",selected.every(r=>!accepted.unattempted_targets.includes(r.module)));
 let proofBytes=0,prevOrdinal=0;const emitted=new Set();
 for(const [index,row]of selected.entries()){
  const label="selected."+index,authority=byModule.get(row.module),isNew=newBy.has(row.module),origin=isNew?newBy.get(row.module):priorBy.get(row.module),target=planBy.get(row.module);
  check(label+".integer_ordinal",Number.isInteger(row.ordinal)&&row.ordinal>prevOrdinal&&row.ordinal<=667);prevOrdinal=row.ordinal;
  eq(label+".current_tuple",{module:row.module,imports:row.imports,source_sha256:row.source_sha256,object_sha256:row.object_sha256,ordinal:row.ordinal},authority);
  check(label+".topological_imports",row.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));emitted.add(row.module);
  eq(label+".provenance",row.provenance,isNew?"ORIGINAL640_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL640_SELECTED321_INPUT");
  eq(label+".main_root",row.original_location,root);
  if(isNew){
   eq(label+".accepted_ordinal",row.ordinal,655+origin.position);
   eq(label+".accepted_source_hash",row.source_sha256,origin.source_sha256);
   eq(label+".accepted_object_hash",row.object_sha256,origin.object_sha256);
   eq(label+".original_plan_imports",row.imports,target.direct_imports);
   eq(label+".original_plan_source_hash",row.source_sha256,target.source_sha256);
   const b=origin.original_builder_result,cmd=b.steps[0].command;
   eq(label+".accepted_builder_passed",b.passed,true);eq(label+".accepted_source_unchanged",b.source_unchanged,true);
   eq(label+".compiler_output_switch",cmd.at(-3),"-o");
   eq(label+".original_source_location",cmd.at(-1),absolute+row.module.replaceAll(".","/")+".lean");
   eq(label+".original_object_location",cmd.at(-2),absolute+row.module.replaceAll(".","/")+".olean");
   eq(label+".accepted_object_path",origin.object_path,cmd.at(-2));
  }else{
   for(const key of ["ordinal","module","imports","source_sha256","object_sha256"])eq(label+".literal_prior."+key,row[key],origin[key]);
  }
  const complete={ordinal:row.ordinal,module:row.module,imports:row.imports,source_sha256:row.source_sha256,object_sha256:row.object_sha256,original_location:root,provenance:isNew?"ORIGINAL640_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL640_SELECTED321_INPUT"};
  for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){
   const bytes=isNew?(kind==="source"?target.source_bytes:origin.object_bytes):origin[kind].bytes,relative=row.module.replaceAll(".","/")+ext;
   const expected={relative,original_absolute_path:absolute+relative,archive_suffix:root+"/"+relative,full_archive_member:null,crc32:null,archive_mode:null,bytes,sha256:row[kind+"_sha256"],mode:"0444",mode_semantics:"COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN"};
   eq(label+"."+kind+".complete_identity",row[kind],expected);
   check(label+"."+kind+".positive_bounded_size",Number.isInteger(bytes)&&bytes>0&&bytes<=64*1024*1024);
   check(label+"."+kind+".canonical_relative",!relative.startsWith("/")&&!relative.includes("\\")&&!relative.includes("\0")&&relative.split("/").every(x=>x!==""&&x!=="."&&x!==".."));
   check(label+"."+kind+".exact_digest_format",/^[a-f0-9]{64}$/.test(expected.sha256));
   proofBytes+=bytes;complete[kind]=expected;expectedMembers.push({ordinal:row.ordinal,module:row.module,kind,...expected});
  }
  eq(label+".entire_row",row,complete);expectedRows.push(complete);
 }
 eq("selected.proof_bytes",proofBytes,251339271);eq("selected.proof_bodies",expectedMembers.length,666);
 eq("selected.spec_groups",spec.selected_groups,{"ORIGINAL640_SELECTED321_INPUT":321,"ORIGINAL640_ACCEPTED_SUCCESS_PREFIX":12});
 eq("selected.spec_counts",[spec.selected_pairs,spec.selected_source_object_members,spec.selected_pair_bytes,spec.opened_member_body_limit,spec.selected_total_bytes],[333,666,251339271,667,811755849]);
 eq("selected.source_manifest_hash",H.sha256(F["selected333_pairs.json"]),spec.selected_manifest.sha256);
 eq("selected.source_manifest_bytes",H.id(F["selected333_pairs.json"]).bytes,spec.selected_manifest.bytes);
 const remaining=plan.targets.slice(12),targetMap=new Map(remaining.map(r=>[r.module,r])),needed=new Set(),seen=new Set(),unknown=[];
 function visit(module){
  if(!module.startsWith("P196.")||seen.has(module))return;seen.add(module);
  if(byModule.has(module)){needed.add(module);for(const d of byModule.get(module).imports)visit(d);}
  else if(targetMap.has(module)){for(const d of targetMap.get(module).direct_imports)visit(d);}
  else unknown.push(module);
 }
 for(const t of remaining)for(const d of t.direct_imports)visit(d);
 eq("closure.no_unknown",unknown,[]);eq("closure.target_count",remaining.length,26);
 eq("closure.independent_count",needed.size,333);eq("closure.exact_selected_modules",[...needed].sort(),selected.map(r=>r.module).sort());
 const closureRows=core.pairs.map((r,i)=>({...r,ordinal:i+1})).filter(r=>needed.has(r.module));
 eq("closure.complete_tuple_rows",closure.pairs,closureRows);
 eq("closure.target_order",closure.target_modules,remaining.map(r=>r.module));
 eq("closure.authority_count",closure.authority_count,667);eq("closure.authority_commit",closure.authority_commit,spec.authority.accepted_publication);
 const runtime=spec.auxiliary_runtime_archive,oldRuntime=J("history/copy639_spec.json").auxiliary_runtime_archive;
 eq("runtime.all_identity_fields_except_location",Object.fromEntries(Object.entries(runtime).filter(([k])=>!["archive_suffix","original_absolute_path"].includes(k))),Object.fromEntries(Object.entries(oldRuntime).filter(([k])=>!["archive_suffix","original_absolute_path"].includes(k))));
 eq("runtime.suffix",runtime.archive_suffix,"p196_native640_original639_copy321/runtime/P196_Completion36_Runtime_51818078399.zip");
 eq("runtime.original_path",runtime.original_absolute_path,"/home/runner/work/_temp/"+runtime.archive_suffix);
 eq("runtime.exact_size_sha",[runtime.bytes,runtime.sha256],[560416578,"52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"]);
 eq("runtime.executed_provider_path",runtime.archive_suffix,plan.paths.provider_work_children.original639+"/"+plan.providers[0].runtime_archive.relative);
 eq("runtime.executed_provider_identity",[runtime.relative,runtime.bytes,runtime.sha256],[plan.providers[0].runtime_archive.relative,plan.providers[0].runtime_archive.bytes,plan.providers[0].runtime_archive.sha256]);
 eq("runtime.only_executed_provider",plan.providers.map(r=>r.id),["original639"]);
 eq("total.selected_bytes",proofBytes+runtime.bytes,811755849);
 eq("transport.free_space",spec.guards.transport_disk_free_minimum_bytes,1065866479+811755849+64*1024*1024);
 evidence.expected666_members=expectedMembers;evidence.expected333_rows=expectedRows;
 evidence.independent_closure={authority:667,remaining_targets:remaining.map(r=>r.module),pairs:closureRows,unknown_dependencies:unknown,proof_bytes:proofBytes,source_repair_imports:"The separate first-target repair must preserve the old direct-import interface; current source/control authority is reviewed separately."};
 return {checks,evidence};
}
