function assembleNative653Outer(plan,baseTexts,templates,oldRows,oldRuntime,providerRows,reportDraft,H,buildRows,assemble,construct,oldPrimaryTexts,exactDelta,extractFunctions) {
 const status="INERT_AUTHOR_STATIC_PASS_ROOT_FINAL_CONTROL_AND_ACTUAL_CANDIDATE_GATES_PENDING";
 const seed={...baseTexts};
 delete seed["MANIFEST.json"];delete seed["BINDING.json"];delete seed["author_evidence/native653_AUTHOR_REPORT.json"];
 const A=assemble(plan,seed,templates,oldRows,oldRuntime,H,buildRows,status);
 const finalFiles=Object.keys(templates).map(path=>({path,before_identity:H.id(oldPrimaryTexts[path]),after_identity:H.id(A.texts[path]),complete_before:oldPrimaryTexts[path],complete_after:A.texts[path],...exactDelta(oldPrimaryTexts[path],A.texts[path])}));
 const finalFunctions=[];
 for(const p of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]){const before=extractFunctions(oldPrimaryTexts[p]),after=extractFunctions(A.texts[p]);if(before.length!==after.length)throw Error("Function cardinality changed");for(let i=0;i<before.length;i++){if(before[i].name!==after[i].name)throw Error("Function order changed");finalFunctions.push({path:p,name:before[i].name,literal:before[i].text===after[i].text,complete_before:before[i].text,complete_after:after[i].text,before_identity:H.id(before[i].text),after_identity:H.id(after[i].text)});}}
 if(finalFunctions.length!==29||finalFunctions.filter(f=>f.literal).length!==25)throw Error("Final29/25 function identity differs");
 A.texts["author_evidence/native653_FINAL_EXECUTION_DELTA.json"]=JSON.stringify({schema:"p196-native653-complete-final-execution-delta/v1",files:finalFiles,functions:finalFunctions,complete_predecessor_files:4,complete_functions:29,literal_functions:25,current_plan_identity:A.planId,current_runtime_manifest_identity:H.id(A.texts["controls_manifest.json"]),subject_executions:0},null,2)+"\n";
 const globalSeed={...A.texts,"author_evidence/native653_AUTHOR_REPORT.json":"AUTHOR_REPORT_PENDING_FINAL_SERIALIZATION\n","MANIFEST.json":"{}\n","BINDING.json":"{}\n"};
 const anticipated=buildRows(oldRows,globalSeed,H.id);
 const report=JSON.parse(JSON.stringify(reportDraft));
 report.status=status;
 report.final_complete_file_and_function_delta={path:"author_evidence/native653_FINAL_EXECUTION_DELTA.json",...H.id(A.texts["author_evidence/native653_FINAL_EXECUTION_DELTA.json"]),complete_files:4,complete_functions:29,literal_functions:25};
 report.current_subjects=Object.fromEntries(["target_plan.json","run_new_targets.py","restore_runtime36.py","validate_static.py","controls_manifest.json","workflow.template.yml.txt"].map(p=>[p,H.id(A.texts[p])]));
 report.final_scope_and_counts={targets:plan.targets.length,theorem_bodies:plan.targets.reduce((n,t)=>n+t.theorem_body_count,0),audits:plan.targets.reduce((n,t)=>n+t.expected_audits.length,0),source_bytes:plan.targets.reduce((n,t)=>n+t.source_bytes,0),accepted_authority:plan.accepted_catalog_unchanged,selected_pairs:plan.authority.accepted_pairs,control_files:anticipated.rows.length,provider_files:providerRows.length,workflow_files:1,construction_entries:anticipated.rows.length+providerRows.length+1,runtime_inputs:A.manifest.files.length,old_control_inverse:oldRows.length};
 report.outstanding=["Root final exact outer-control review and actual candidate tree/workflow gate","Root sole unique activation and subsequent once-only original intake"];
 report.final_global_manifest_strategy={manifest_excludes:["MANIFEST.json","BINDING.json"],binding_excludes:["BINDING.json"],both_old_global_files_retained_before_payload_enumeration:true,construction_is_standalone:true};
 const reportText=JSON.stringify(report,null,2)+"\n";
 A.texts["author_evidence/native653_AUTHOR_REPORT.json"]=reportText;
 A.texts["MANIFEST.json"]="{}\n";A.texts["BINDING.json"]="{}\n";
 let built=buildRows(oldRows,A.texts,H.id);
 const fields=r=>({path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,mode:r.mode,type:r.type});
 const manifest={schema:"p196-native653-complete-control-author-manifest/v1",status,base_commit:plan.base_authority.commit,base_tree:plan.base_authority.tree,files:built.rows.filter(r=>!["MANIFEST.json","BINDING.json"].includes(r.path)).map(fields),self_and_outer_binding_excluded:true,old_control_file_count:oldRows.length};
 A.texts["MANIFEST.json"]=JSON.stringify(manifest,null,2)+"\n";
 built=buildRows(oldRows,A.texts,H.id);
 const binding={schema:"p196-native653-complete-control-author-binding/v1",status,author:"left_cap_formalization",independent_control_reviewer:"Root",base_commit:plan.base_authority.commit,base_tree:plan.base_authority.tree,scope:report.final_scope_and_counts,report:{path:"author_evidence/native653_AUTHOR_REPORT.json",...H.id(reportText)},manifest:{path:"MANIFEST.json",...H.id(A.texts["MANIFEST.json"])},primary_subjects:report.current_subjects,provider_author:plan.providers[0].author_packet,provider_independent_peer:plan.providers[0].peer,files:built.rows.filter(r=>r.path!=="BINDING.json").map(fields),self_excluded:true,all1136_predecessor_files_preserved:true,root_owns_materialization_commit_ref_activation_and_original:true,actions:{subject_executions:0,provider_executions:0,original_endpoint_access:0,candidate_actions:0,ref_actions:0}};
 A.texts["BINDING.json"]=JSON.stringify(binding,null,2)+"\n";
 built=buildRows(oldRows,A.texts,H.id);
 if(built.rows.length!==anticipated.rows.length)throw Error("Final global payload count changed");
 const construction=construct(oldRows,A.texts,providerRows,plan.providers[0].packet_directory,H,buildRows);
 if(construction.counts.total!==report.final_scope_and_counts.construction_entries)throw Error("Construction count mismatch");
 return{...A,built,report,reportText,manifest,binding,construction};
}
