function buildFive95ReceivedData(Q,H,bind){
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],ok=(name,pass)=>{checks.push({name,passed:!!pass});if(!pass)throw Error(name);};
 const R=bind(Q.plan_input,Q.actual,H),D=JSON.parse(Q.actual.descriptor.body),C=JSON.parse(Q.plan_input.records.case.body),P=C.providers[0],module=P.module;
 ok("actual11_addresses",R.read_addresses.length===11&&Q.new_cache_entries.length===11);
 ok("exact_descriptor_and_carrier_metadata",Q.actual.descriptor.commit_metadata.parents[0].sha===Q.actual.carrier_metadata.sha&&Q.actual.carrier_metadata.sha===D.carrier.commit);
 const pinsame=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 for(const [key,record]of Object.entries(Q.member_records)){
   const o=key==="actual_case"?D.case_origin:D.carrier.members[key];
   ok("whole_UTF8:"+key,!!o&&pinsame(H(record.body),o));
 }
 ok("nine_member_texts_and_CASE_only",Object.keys(Q.member_records).length===10&&!Object.keys(Q.member_records).some(k=>k.endsWith("/object")));
 const accepted=JSON.parse(Q.member_records[module+"/accepted_record"].body);
 ok("entire_original_accepted_record",eq(accepted,P.accepted_record));
 const context=JSON.parse(Q.member_records.dependency_context.body),u94=JSON.parse(Q.plan_input.records.union94.body);
 ok("original94_context_membership",Object.keys(context.dependencies).length===94&&eq(Object.keys(context.dependencies).sort(),u94.order.slice().sort()));
 for(const row of u94.providers)for(const role of ["source","object"])
   ok("old94_pair:"+row.module+"/"+role,context.dependencies[row.module][role].bytes===row[role].bytes&&context.dependencies[row.module][role].sha256===row[role].sha256);
 ok("old94_context_exact_union",context.provider_union_sha256===Q.plan_input.records.union94.pin.sha256&&context.provider_union_count===94&&context.source_object_files===188);
 const originalSources=Object.fromEntries(C.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 for(const kind of ["compile","replay","audit"]){
   const text=Q.member_records[module+"/"+kind+"_receipt"].body,stage=JSON.parse(text);
   ok("stage_original_pin:"+kind,H(text).sha256===accepted.stage_receipts.find(s=>s.name==="01-"+kind).sha256);
   ok("stage_PASS:"+kind,stage.status==="PASS"&&stage.returncode===0&&stage.failure===null&&!stage.timed_out&&!stage.interrupted&&!stage.warning_seen);
   ok("stage_fixed_resource:"+kind,stage.address_space_limit_bytes===8589934592&&stage.cpu_affinity.length===1&&stage.aggregate_wall_seconds<=1200);
   ok("stage_scope_source_map:"+kind,eq(stage.source_hashes_before,originalSources)&&eq(stage.source_hashes_after,originalSources));
   ok("stage_context:"+kind,stage.dependency_context_sha256===C.dependency_context_sha256&&stage.cwd===C.runtime.context_path);
   ok("stage_direct_dependencies:"+kind,eq(stage.direct_dependency_bindings,Object.fromEntries(Object.entries(P.direct_dependency_pins).map(([m,p])=>[m,p.object]))));
   ok("stage_module_object_after:"+kind,eq(stage.object_hashes_after[module],P.object));
   ok("stage_unattempted_objects:"+kind,C.original_scope.targets.filter(t=>t.module!==module).every(t=>stage.object_hashes_before[t.module]===null&&stage.object_hashes_after[t.module]===null));
   ok("stage_same_object:"+kind,kind==="compile"?stage.object_hashes_before[module]===null:eq(stage.object_hashes_before,stage.object_hashes_after));
   ok("stage_official_command:"+kind,kind==="replay"?
     eq(stage.command,[context.toolchain.checker.path,"-v",module]):
     eq(stage.command,[context.toolchain.lean.path,...C.runtime.flags,...(kind==="compile"?["-o",module.replaceAll(".","/")+".olean",module.replaceAll(".","/")+".lean"]:["ImportedAudit1.lean"])]));
 }
 const identity=JSON.parse(Q.member_records.run_identity.body);
 ok("original_run_identity",identity.source_commit===C.original.head&&Number(identity.github_run_id)===C.original.run_id&&Number(identity.github_run_attempt)===1&&identity.full_cohort_acceptance_present===false);
 const known=JSON.parse(Q.known_manifest.body),manifest=clone(known);
 manifest.snapshot_commit=null;
 manifest.snapshot_commit_binding="The actual DATA commit and cache tree are bound by the subsequent immutable ORIGIN_CACHE_BINDING.json; no self SHA is inferred.";
 manifest.parent_commit=Q.parent_metadata.sha;manifest.parent_tree=Q.parent_metadata.tree.sha;
 manifest.original_api_commits={...known.original_api_commits,...Q.actual_api_commits};
 manifest.entries=known.entries.concat(clone(Q.new_cache_entries));
 const ids=manifest.entries.map(e=>e.original_commit+"\n"+e.original_path);
 ok("193_unique_addresses",manifest.entries.length===193&&new Set(ids).size===193);
 ok("34_actual_API_origins",Object.keys(manifest.original_api_commits).length===34);
 ok("all182_old_addresses_literal",eq(manifest.entries.slice(0,182),known.entries));
 for(const e of Q.new_cache_entries){
   const meta=manifest.original_api_commits[e.original_commit];let tree=meta.tree.sha;
   ok("actual_original_root:"+e.original_path,tree===e.original_root_tree);
   const segments=e.original_path.split("/");
   ok("complete_original_path_length:"+e.original_path,segments.length===e.original_path_chain.length);
   for(let i=0;i<segments.length;i++){
     const x=e.original_path_chain[i];ok("path_chain:"+e.original_path+":"+i,x.parent_tree_sha===tree&&x.path===segments[i]&&x.type===(i===segments.length-1?"blob":"tree"));
     tree=x.sha;
   }
   ok("actual_original_leaf:"+e.original_path,tree===e.expected.git_blob_sha1&&e.original_leaf.sha===tree&&e.original_leaf.size===e.expected.bytes&&e.original_leaf.mode==="100644");
   ok("current_exact_cache_path:"+e.original_path,e.cache_path===Q.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path);
 }
 const opaque=manifest.entries.filter(e=>e.content_kind==="opaque_binary").length;
 ok("18_opaque_leaves_without_body",opaque===18&&Q.new_cache_entries.filter(e=>e.content_kind==="opaque_binary").length===1);
 Object.assign(manifest.scope,{addresses:193,original_commits:34,received_git1:11,utf8_entries:175,opaque_binary_entries:18,complete_text_hash_checks:159,
   inherited_complete_text_hash_checks:149,new_complete_text_hash_checks:10,unread_saved_log_entries:16,unread_binary_entries:18,total_bytes:manifest.entries.reduce((s,e)=>s+e.expected.bytes,0)});
 manifest.received174_extension={descriptor_origin:clone(Q.actual.descriptor.origin),carrier:clone(D.carrier),actual_original_api_metadata_preserved:true,
   source_and_object_authority:"Original accepted SIX source/object/type/stage and94-dependency identities remain unchanged. Git carrier commit is transport only.",
   new_original_endpoint_requests:0,new_opaque_payload_reads:0,native_restoration_pending:true};
 manifest.original_metadata_source={inherited:known.original_metadata_source,received174_origins:clone(Q.actual_api_commits),
   authority:"Complete actual API commit/root/path/leaf records for all193 exact read addresses."};
 const files={...R.files,"GIT_ORIGIN_CACHE_MANIFEST.json":json(manifest)};
 const union=JSON.parse(R.files["PROVIDER_UNION95.json"]),oldProject=JSON.parse(Q.baseline_project.body),project=clone(oldProject);
 Object.assign(project,{schema:"p196-five-source-union95-project-closure-v1",status:"EXACT95_PROVIDER_SOURCE_CLOSURE_NATIVE_PENDING",old_module_count:95,new_module_count:5,new_endpoint_count:5,new_native_stages:15});
 project.old_modules=union.providers.map(n=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,n[k]])));
 project.new_modules=Q.targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]])));
 project.project_order=union.order.concat(Q.targets.map(t=>t.module));
 project.qualification="Fixed FIVE targets. All old94 tuples and project edges/order remain exact; accepted174 is restored from the verified v2 carrier and excluded from new proof work.";
 ok("literal100_project_order",eq(project.project_order,oldProject.project_order)&&project.project_order.length===100);
 ok("literal_project_edges",eq(project.project_edges,oldProject.project_edges));
 ok("literal_previous94_project_rows",eq(project.old_modules.slice(0,94),oldProject.old_modules));
 ok("five_targets_preserve_order",eq(project.new_modules,oldProject.new_modules.slice(1)));
 files["PROJECT_CLOSURE.json"]=json(project);
 files["received174_binding/DATA_CHECKS.json"]=json({schema:"p196-five95-received174-data-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,
   qualification:"Exact ordinary UTF8 metadata and Git-tree checks. No original archive/log or opaque object body was requested; no Python, Lean or saved proof/parser executed."});
 return {files,manifest,checks,plan_pin:R.plan_pin,installer_pin:R.installer_pin,read_addresses:R.read_addresses};
}
