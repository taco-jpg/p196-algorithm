function buildDataStructuralPublicationControls(donor,cfg,docs,programPins,workflowRaw,binding,describe){
 const clone=x=>JSON.parse(JSON.stringify(x)),enc=x=>JSON.stringify(x,null,2)+"\n",pin=x=>describe(enc(x));
 const norm=x=>{if(typeof x==="string"){for(const[a,b]of binding.scope_replacements)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,norm(v)]));return x;};
 const manifestRows=new Map(donor["source_manifest.json"].files.map(x=>[x.path,x])),files={},aliases=new Map();
 const alias=(path,p)=>{if(!p||typeof p.git_blob!=="string")throw Error("Missing immutable alias "+path);const z={path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};const old=aliases.get(path);if(old&&JSON.stringify(old)!==JSON.stringify(z))throw Error("Conflicting alias "+path);aliases.set(path,z);};
 for(const[path,obj]of Object.entries(docs))files[path]=enc(obj);files["workflow.source.yml"]=workflowRaw;
 for(const[path,p]of Object.entries(programPins))alias(path,p);
 for(const path of["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])alias(path,manifestRows.get(path));
 for(const s of docs["stage_manifest.json"].stages){alias(s.source_alias,s.source);alias(s.fresh_audit_template.path,s.fresh_audit_template);}
 for(const row of docs["checkout_payload_index.json"].entries)alias("checkout_payloads/"+row.sha256,row);
 for(const m of docs["external_inputs.json"].modules)if(m.acceptance_record)alias(m.acceptance_record.path,m.acceptance_record);
 for(const g of docs["source_authority_contract.json"].groups)for(const role of["peer","Root"])if(g[role])alias(g[role].record.path,g[role].record);
 const indexScope=norm(donor["runtime_index_scope.json"]);indexScope.indexed_paths=[...Object.keys(files),...aliases.keys(),"runtime_index_scope.json"].sort();
 if(new Set(indexScope.indexed_paths).size!==indexScope.indexed_paths.length)throw Error("Duplicate index path");files["runtime_index_scope.json"]=enc(indexScope);
 const index=norm(donor["control_index.json"]);index.files=indexScope.indexed_paths.map(path=>files[path]!==undefined?{path,...describe(files[path])}:aliases.get(path));if(index.files.some(x=>!x))throw Error("Missing index row");files["control_index.json"]=enc(index);const ip=pin(index);
 const dispatch=norm(donor["activation/dispatch.template.json"]);dispatch.external_inputs_frozen=true;dispatch.pending_full_dependencies=[];dispatch.control_index=ip;dispatch.proposed_workflow=describe(workflowRaw);
 const subject=norm(donor["activation/Root_reservation.template.json"]);subject.control_index=ip;subject.stage_count=1;subject.pending_full_dependencies=[];subject.per_stage_limits=clone(docs["cohort_plan.json"].per_stage_limits);
 const copy=norm(donor["activation/Root_artifact_copy_reservation.template.json"]);copy.control_index=ip;
 const pub=norm(donor["activation/Root_publication_reservation.template.json"]);pub.control_index=ip;
 const fileMap=norm(donor["activation/candidate_file_map.json"]);
 const material=norm(donor["activation/candidate_materialization_contract.json"]);material.workflow_source=describe(workflowRaw);material.dispatch.control_index_frozen=ip;material.operations_authorities.reviewed_control_index_sha256=ip.sha256;
 material.review_owner_policy={author:"/root/lean_environment",current_independent_reviewer:"Assigned by Root; independent of runtime author",current_source_author:"/root",current_independent_source_reviewer:"/root/lean_environment",existing_source_acceptance_adopted_without_replay:true,existing_two_role_files_retained:true,old_peer_not_current_runtime_authority:true};
 material.existing_branch_policy={branch:cfg.branch,new_branch_required:false,forward_only_from_existing_ancestor:true,known_closed_predecessor_candidate:cfg.execution_parent,current_ref_read_and_reserved_forward_update_owned_by_Root:true,source_packet_ref_calls:0};
 delete material.metadata_admission_repair;
 material.current_structural_source={source_commit:cfg.source_commit,source:clone(cfg.source),source_API_Root:cfg.source_Root_commit,source_API_independent:cfg.source_peer_commit,source_change_contract:clone(cfg.source_change_contract),prior600_scope_closed:true};
 material.operational_plan_source_only_false_retained=true;
 material.operational_plan_execution_authorized=false;
 for(const[path,obj]of Object.entries({"activation/dispatch.template.json":dispatch,"activation/Root_reservation.template.json":subject,"activation/Root_artifact_copy_reservation.template.json":copy,"activation/Root_publication_reservation.template.json":pub,"activation/candidate_file_map.json":fileMap,"activation/candidate_materialization_contract.json":material}))files[path]=enc(obj);
 return{files,aliases:[...aliases.values()],index,index_scope:indexScope,activation:{dispatch,subject,copy,publication:pub,file_map:fileMap,materialization_contract:material}};
}
