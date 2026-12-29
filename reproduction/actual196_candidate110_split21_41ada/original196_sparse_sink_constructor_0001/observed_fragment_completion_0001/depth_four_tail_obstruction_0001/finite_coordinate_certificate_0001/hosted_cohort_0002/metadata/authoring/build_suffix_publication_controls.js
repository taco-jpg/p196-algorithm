function buildSuffixPublicationControls(donor,cfg,docs,programPins,workflowRaw,describe){
 const clone=x=>JSON.parse(JSON.stringify(x)),enc=x=>JSON.stringify(x,null,2)+"\n",pin=x=>describe(enc(x));
 const replacements=[
 [donor["cohort_plan.json"].package_prefix,cfg.prefix],
 ["original196_finite_tail_cohort0001","original196_finite_tail_cohort0002"],
 ["original196-finite-tail-cohort0001","original196-finite-tail-cohort0002"],
 ["ORIGINAL196_FINITE_TAIL_COHORT0001","ORIGINAL196_FINITE_TAIL_COHORT0002"],
 ["Original196FiniteTailCohort0001","Original196FiniteTailCohort0002"],
 ["original196_finite_tail_external_restore_0001","original196_finite_tail_external_restore_0002"]
 ];
 const norm=x=>{if(typeof x==="string"){for(const[a,b]of replacements)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object"){const r={};for(const[k,v]of Object.entries(x))r[k]=norm(v);return r;}return x;};
 const manifestRows=new Map(donor["source_manifest.json"].files.map(x=>[x.path,x]));
 const files={},aliases=new Map();
 const alias=(path,p)=>{if(!p||typeof p.git_blob!=="string")throw Error("Missing immutable alias "+path);const z={path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};const old=aliases.get(path);if(old&&JSON.stringify(old)!==JSON.stringify(z))throw Error("Conflicting alias "+path);aliases.set(path,z);};
 for(const[path,obj]of Object.entries(docs))files[path]=enc(obj);
 files["workflow.source.yml"]=workflowRaw;
 for(const[path,p]of Object.entries(programPins))alias(path,p);
 for(const path of["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])alias(path,manifestRows.get(path));
 for(const s of docs["stage_manifest.json"].stages){alias(s.source_alias,s.source);alias(s.fresh_audit_template.path,s.fresh_audit_template);}
 for(const row of docs["checkout_payload_index.json"].entries)alias("checkout_payloads/"+row.sha256,row);
 for(const m of docs["external_inputs.json"].modules)if(m.acceptance_record)alias(m.acceptance_record.path,m.acceptance_record);
 for(const g of docs["source_authority_contract.json"].groups)for(const role of["peer","Root"])if(g[role])alias(g[role].record.path,g[role].record);
 const indexScope=norm(donor["runtime_index_scope.json"]);
 indexScope.indexed_paths=[...Object.keys(files),...aliases.keys(),"runtime_index_scope.json"].sort();
 if(new Set(indexScope.indexed_paths).size!==indexScope.indexed_paths.length)throw Error("Duplicate index path");
 files["runtime_index_scope.json"]=enc(indexScope);
 const index=norm(donor["control_index.json"]);
 index.files=indexScope.indexed_paths.map(path=>files[path]!==undefined?{path,...describe(files[path])}:aliases.get(path));
 if(index.files.some(x=>!x))throw Error("Missing index descriptor");
 files["control_index.json"]=enc(index);const ip=pin(index);
 const dispatch=norm(donor["activation/dispatch.template.json"]);dispatch.external_inputs_frozen=docs["external_inputs.json"].pending.length===0;dispatch.pending_full_dependencies=clone(docs["external_inputs.json"].pending);dispatch.control_index=ip;dispatch.proposed_workflow=describe(workflowRaw);
 const subject=norm(donor["activation/Root_reservation.template.json"]);subject.control_index=ip;subject.stage_count=9;subject.pending_full_dependencies=clone(docs["external_inputs.json"].pending);
 const copy=norm(donor["activation/Root_artifact_copy_reservation.template.json"]);copy.control_index=ip;
 const pub=norm(donor["activation/Root_publication_reservation.template.json"]);pub.control_index=ip;
 const fileMap=norm(donor["activation/candidate_file_map.json"]);
 const material=norm(donor["activation/candidate_materialization_contract.json"]);material.workflow_source=describe(workflowRaw);material.dispatch.control_index_frozen=ip;material.operations_authorities.reviewed_control_index_sha256=ip.sha256;
 for(const[path,obj]of Object.entries({"activation/dispatch.template.json":dispatch,"activation/Root_reservation.template.json":subject,"activation/Root_artifact_copy_reservation.template.json":copy,"activation/Root_publication_reservation.template.json":pub,"activation/candidate_file_map.json":fileMap,"activation/candidate_materialization_contract.json":material}))files[path]=enc(obj);
 return{files,aliases:[...aliases.values()],index,index_scope:indexScope,activation:{dispatch,subject,copy,publication:pub,file_map:fileMap,materialization_contract:material}};
}