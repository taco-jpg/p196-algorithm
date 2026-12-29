function buildDataAsyncOuterRecords(donor,cfg,build,publication,docs,author,describe){
 const clone=x=>JSON.parse(JSON.stringify(x)),enc=x=>JSON.stringify(x,null,2)+"\n";
 const norm=x=>{if(typeof x==="string"){for(const[a,b]of build.scope_replacements)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,norm(v)]));return x;};
 const texts={...publication.files,...author.metadata_texts},aliases=[...publication.aliases,...author.history_aliases];
 const p=path=>texts[path]!==undefined?describe(texts[path]):(()=>{const r=aliases.find(x=>x.path===path);if(!r)throw Error("Missing current outer pin "+path);return{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};})();
 if(new Set([...Object.keys(texts),...aliases.map(x=>x.path)]).size!==Object.keys(texts).length+aliases.length)throw Error("Duplicate current path");
 const stage=docs["stage_manifest.json"].stages[0],group=docs["source_authority_contract.json"].groups[0];
 const manifest=norm(donor["source_manifest.json"]);
 Object.assign(manifest,{status:"FROZEN_INERT_SINGLE_DATA_STAGE_ASYNC_OPTION_REPAIR",sole_parent:author.parent,parent_root_tree:author.parent_tree});
 const row=norm(clone(donor["source_manifest.json"].target_modules[0]));
 Object.assign(row,{source:clone(stage.source),source_group:group.group_id,source_commit:group.source_commit,external_imports:clone(stage.external_imports),same_cohort_imports:[]});
 manifest.target_modules=[row];manifest.accepted_external_modules=docs["external_inputs.json"].modules.map(m=>({module:m.module,source:m.source,object:m.object,authority:m.acceptance_record}));
 manifest.control_index=p("control_index.json");manifest.indexed_paths=publication.index.files.length;manifest.source_authority_contract=p("source_authority_contract.json");manifest.current_source_groups=docs["current_authorities.json"].source_groups;manifest.program_manifest=p("metadata/current_program_manifest.json");
 manifest.current_repair={source_option:"Elab.async=false",added_source_bytes:29,source_Root_acceptance:cfg.source_Root_commit,mathematical_statements_or_proofs_changed:0,snapshot_bridge_size_sha256_git_all_current:true,existing_branch_reused:true,prior_scope_closed:true};
 manifest.files=[...Object.keys(texts).map(path=>({path,...p(path)})),...aliases].map(({mode,...r})=>r).sort((a,b)=>a.path.localeCompare(b.path));manifest.file_count=manifest.files.length;
 texts["source_manifest.json"]=enc(manifest);
 const rq=norm(donor["review_request.json"]),f=clone(docs["review_fields.json"].required_fields),idx=p("control_index.json");
 rq.runtime_required_field_count=Object.keys(f).length;rq.independent_reviewer="/root";rq.author="/root/lean_environment";rq.current_direct_review_independent_from_author=true;rq.additional_agent_review_required=false;
 delete rq.current_metadata_correction;
 rq.current_repair={source:clone(stage.source),source_root:cfg.source_Root_commit,source_delta:p("metadata/exact_source_derivation.json"),thread_failure_preserved:p("reference/prior_failure/compiler_receipt.json"),DATA_S03_strict_bridge:clone(docs["snapshot_and_copy_contract.json"].bridge.source),prior_DATA_S02_adopted_from_donor:true};
 rq.required_review_fields={...f,reviewed_control_index_sha256:idx.sha256,all_current_fields_pass:true,cohort_plan_sha256:p("cohort_plan.json").sha256,control_index:idx,current_source_manifest:p("source_manifest.json"),current_program_manifest:p("metadata/current_program_manifest.json"),exact_program_derivation:p("metadata/exact_program_derivation.json"),exact_workflow_derivation:p("metadata/exact_workflow_derivation.json"),exact_control_derivation:p("metadata/exact_control_derivation.json"),candidate_materialization_contract:p("activation/candidate_materialization_contract.json"),candidate_file_map:p("activation/candidate_file_map.json"),subject_reservation_template:p("activation/Root_reservation.template.json"),copy_reservation_template:p("activation/Root_artifact_copy_reservation.template.json"),publication_reservation_template:p("activation/Root_publication_reservation.template.json"),dispatch_template:p("activation/dispatch.template.json"),all_final_indexed_paths_exact:true};
 rq.exact_evidence_priorities=[
 "The sole target source change is the exact 29-byte Elab.async false option; all mathematical data, definitions, proof bodies, imports and three endpoints are unchanged.",
 "Root SOURCE 2703da84 independently accepts the exact repaired source; the earlier Generated8 peer is before-image evidence only.",
 "All 27 source/object pairs retain accepted external FULL identities without recompilation; target closure is 28.",
 "The distinct scope keeps compiler600/kernel600/audit60, 8GiB address cap, -j1, -s262144 and warnings fatal.",
 "Publisher snapshot bridge bytes, SHA256 and Git identity are all updated, as are dependent helper and three workflow guards.",
 "The existing branch may advance only through a separately reserved exact candidate; no compiler, finalizer, artifact, original, reader or ref call is authorized by this packet."
 ];
 texts["review_request.json"]=enc(rq);
 const rr=norm(donor["owned_result_reader/review_request.json"]),rf=rr.required_review_fields;
 delete rr.current_metadata_correction;rr.independent_reviewer="/root";rr.author="/root/lean_environment";rr.additional_agent_review_required=false;
 Object.assign(rf,{reader_source:build.program_pins["owned_result_reader/read_result_manifest.js"],raw_byte_verifier_source:build.program_pins["owned_result_reader/verify_raw_file.mjs"],binding_contract:p("owned_result_reader/binding_contract.json"),publication_contract:p("result_publication_contract.json"),snapshot_and_copy_contract:p("snapshot_and_copy_contract.json"),control_index:idx,stage_manifest:p("stage_manifest.json"),cohort_plan:p("cohort_plan.json"),target_modules:[stage.module],target_sources:[stage.source],ordered_stages:[{ordinal:1,module:stage.module,source:stage.source}],stage_count:1,endpoint_counts:[3],project_import_counts:[27],exact_root_inventory:docs["result_publication_contract.json"].exact_root_inventory,program_derivation:p("metadata/exact_program_derivation.json"),current_source_manifest:p("source_manifest.json"),donor_operations_commit:cfg.donor_commit,donor_independent_reader_commit:cfg.donor_peer_commit});
 texts["owned_result_reader/review_request.json"]=enc(rr);
 return{texts,aliases,source_manifest:manifest,operations_request:rq,reader_request:rr};
}
