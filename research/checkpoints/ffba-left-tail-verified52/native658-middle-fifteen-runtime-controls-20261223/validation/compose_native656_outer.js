function compose656Outer(x,H,J){
 const text={...x.current,...x.extras},old=x.oldRows,oldByPath=new Map(old.map(r=>[r.path,r])),immutableHistory=new Map((x.immutableHistoryRows||[]).map(r=>[r.path,r]));
 const ref=(path,t)=>({path,...H.id(t),mode:"100644",type:"blob"}),sortRows=a=>a.sort((a,b)=>a.path.localeCompare(b.path));
 const plan=JSON.parse(text["target_plan.json"]),provider=plan.providers[0];
 text["runtime_provider_metadata.json"]=J({
 schema:"p196-native656-saved-runtime-provider-binding/v1",status:"INERT_FULL_PROVIDER_CONTROL_PEERS_ADOPTED_ROOT_CANDIDATE_GATE_PENDING",
 runtime_script:H.id(text["restore_runtime36.py"]),plan_identity:H.id(text["target_plan.json"]),
 provider_id:provider.id,provider_script:provider.source_identity,runtime_transport:plan.runtime.transport,runtime_archive:provider.runtime_archive,
 provider_receipt_expected:provider.receipt_expected,provider_peer_report:x.providerReview.report,
 transport_artifact_id_derivation:'provider["receipt_expected"]["artifact_id"] after exact validated provider receipt',
 runtime_provider_join:['transport_artifact_id == receipt_expected.artifact_id','transport_artifact_sha256 == receipt_expected.actual_zip_sha256','provider_receipt_sha256 equals current provider receipt','runtime_archive_path equals current provider runtime ZIP path'],
 inherited_root32_transport_review:"b6282689c2da60967e13c87a66f167f8f1af3d9f",additional_downloads:0,tool_executions:0});
 const rm=JSON.parse(x.oldRuntimeManifest),input=new Map(rm.files.map(r=>[r.path,{...r}]));
 const eligible=p=>!p.startsWith("author_evidence/")&&!p.startsWith("preparation/")&&!p.startsWith("validation/")&&!["workflow.template.yml.txt","controls_manifest.json","MANIFEST.json","BINDING.json"].includes(p);
 for(const [p,t]of Object.entries(text))if(eligible(p))input.set(p,{path:p,...H.id(t)});
 for(const [p,t]of Object.entries(text))if(input.has(p))input.set(p,{path:p,...H.id(t)});
 rm.schema="p196-native656-exact-controls-runtime-manifest/v1";rm.status="INERT_EXACT_INPUTS_BOUND_NO_EXECUTION";
 rm.files=sortRows([...input.values()]);rm.provider_input_manifests=[provider.input_manifest_file];rm.upload_only_exclusions=plan.upload_only_exclusions;
 text["controls_manifest.json"]=J(rm);
 const placeholder="PENDING_FINAL_RUNTIME_MANIFEST_SHA256";
 if(text["workflow.template.yml.txt"].split(placeholder).length!==2)throw Error("Expected one workflow manifest placeholder");
 text["workflow.template.yml.txt"]=text["workflow.template.yml.txt"].replace(placeholder,H.id(text["controls_manifest.json"]).sha256);
 const inverse=[],overwrites=[];
 const prospective=new Set([...Object.keys(text),"MANIFEST.json","BINDING.json"]);
 for(const r of old){let dest=r.path;
  if(prospective.has(r.path)&&(!text[r.path]||H.id(text[r.path]).git_blob!==r.git_blob)){
   dest="author_evidence/native655_complete_predecessor/"+r.path;
   const known=immutableHistory.get(dest),full=typeof text[dest]==="string"&&H.id(text[dest]).git_blob===r.git_blob;
   if(!full&&!(known&&known.git_blob===r.git_blob&&known.bytes===r.bytes&&known.sha256===r.sha256&&known.mode===r.mode&&known.original_path===r.path))throw Error("Missing exact predecessor history "+r.path);
   overwrites.push({old_path:r.path,preserved_path:dest,preservation_kind:full?"COMPLETE_BEFORE_TEXT":"AUTHENTICATED_ACTUAL_METADATA_BLOB",identity:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,mode:r.mode}});
  }
  inverse.push({old_path:r.path,current_preserved_path:dest,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,mode:r.mode});
 }
 text["preparation/native656_complete_predecessor_inverse.json"]=J({schema:"p196-native656-complete-predecessor-inverse/v1",old_control_tree:x.oldTree,old_file_count:old.length,files:inverse,overwrites,all_old_files_preserved:true,no_deletions:true});
 const report=JSON.parse(J(x.reportDraft));
 report.schema="p196-native656-complete-control-author-report/v1";report.status="INERT_AUTHOR_COMPLETE_INDEPENDENT_SCOPE_PROVIDER_PEERS_ADOPTED_ROOT_ACTUAL_GATE_PENDING";
 report.current_subjects=Object.fromEntries(["target_plan.json","run_new_targets.py","restore_runtime36.py","validate_static.py","controls_manifest.json","workflow.template.yml.txt"].map(p=>[p,H.id(text[p])]));
 report.independent_control_review=x.controlReview;report.independent_provider_review=x.providerReview;
 report.provider_authority.independent_peer_pending=false;
 report.provider_authority.independent_peer=x.providerReview.report;
 report.validation.stage="PROVISIONAL_COMPLETE_CODE_SCOPE_BOUNDARY_ADOPTED_WITHOUT_RERUN";
 report.validation.final_metadata_attachment_checked_separately=true;
 report.execution_findings=report.execution_findings.map(r=>r.id===24?{...r,finding:"Exact independent provider/control report and binding identities are attached. Final digest substitutions are supplied; Root actual candidate and activation gates remain pending."}:r);
 report.final_binding_validation_strategy="The complete current report, manifests, construction and text identities are checked by a separate sealed author binding gate; its exact receipt is outside this map to avoid a hash cycle.";

 report.final_runtime_input_count=rm.files.length;report.provider_input_count=JSON.parse(text[provider.input_manifest_file]).files.length;
 report.complete_predecessor_preservation={old_control_tree:x.oldTree,files:old.length,literal_paths:old.length-overwrites.length,overwritten_paths:overwrites.length,complete_before_texts:overwrites.filter(r=>r.preservation_kind==="COMPLETE_BEFORE_TEXT").length,authenticated_immutable_metadata_blobs:overwrites.filter(r=>r.preservation_kind==="AUTHENTICATED_ACTUAL_METADATA_BLOB").length,histories:overwrites,whole_inverse:"preparation/native656_complete_predecessor_inverse.json",all_current_semantic_and_executable_inputs_complete:true};
 report.final_plan_substitution_only=x.finalSubstitution;
 report.pending=["Root final metadata/actual candidate/workflow gate","Root unique activation and once-only original intake"];
 report.final_scope_and_counts=x.scope;
 report.source_native_status="SOURCE_REVIEWED_COMPILATION_PENDING";
 text["author_evidence/native656_AUTHOR_REPORT.json"]=J(report);
 const rows=new Map(old.map(r=>[r.path,{...r}]));
 for(const r of immutableHistory.values())rows.set(r.path,{path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,mode:r.mode,type:"blob"});
 for(const [p,t]of Object.entries(text))rows.set(p,ref(p,t));
 const manifest={schema:"p196-native656-complete-author-manifest/v1",status:report.status,base_commit:x.base.commit,base_tree:x.base.tree,files:sortRows([...rows.values()].filter(r=>!["MANIFEST.json","BINDING.json"].includes(r.path))),self_and_outer_binding_excluded:true,old_control_file_count:old.length};
 text["MANIFEST.json"]=J(manifest);rows.set("MANIFEST.json",ref("MANIFEST.json",text["MANIFEST.json"]));
 const binding={schema:"p196-native656-complete-author-binding/v1",status:report.status,author:"left_cap_formalization",independent_control_reviewer:"environment_recovery",base_commit:x.base.commit,base_tree:x.base.tree,scope:x.scope,report:ref("author_evidence/native656_AUTHOR_REPORT.json",text["author_evidence/native656_AUTHOR_REPORT.json"]),manifest:ref("MANIFEST.json",text["MANIFEST.json"]),primary_subjects:report.current_subjects,provider_author:x.providerAuthor,provider_independent_peer:x.providerReview,current_control_independent_peer:x.controlReview,files:sortRows([...rows.values()].filter(r=>r.path!=="BINDING.json")),self_excluded:true,all1339_predecessor_files_preserved:true,root_owns_materialization_commit_ref_activation_and_original:true,actions:report.actions};
 text["BINDING.json"]=J(binding);rows.set("BINDING.json",ref("BINDING.json",text["BINDING.json"]));
 const controlRows=sortRows([...rows.values()]),providerRows=sortRows(Object.entries(x.providerFiles).map(([p,t])=>ref(p,t))),oldByGit=new Map(old.map(r=>[r.git_blob,r]));
 const cp="research/checkpoints/ffba-left-tail-verified52/native656-middle-fifteen-runtime-controls-20261223",pp="research/checkpoints/ffba-left-tail-verified52/original655-selected368-byte-provider-20261223",wp=".github/workflows/ffba-middle-fifteen-native656.yml";
 const entries=[];
 for(const r of controlRows){const prior=oldByGit.get(r.git_blob),locator=prior?{kind:"ACTUAL_NATIVE655_REUSED_BLOB",old_control_tree:x.oldTree,old_relative_path:prior.path,actual_git_blob:prior.git_blob,bytes:prior.bytes,sha256:prior.sha256,mode:prior.mode}:{kind:"COMPLETE_CURRENT_TEXT",text_key:r.path,computed_git_blob:r.git_blob,actual_object_claim:false};
  entries.push({...r,path:cp+"/"+r.path,relative_path:r.path,section:"controls",locator});}
 for(const r of providerRows)entries.push({...r,path:pp+"/"+r.path,relative_path:r.path,section:"provider",locator:{kind:"COMPLETE_COPY368_AUTHOR_FILE",author_transport:x.providerAuthor.transport,author_file_path:r.path,computed_git_blob:r.git_blob,individual_actual_object_claim:false}});
 const w=ref(wp,text["workflow.template.yml.txt"]);entries.push({...w,relative_path:wp,section:"workflow",locator:{kind:"COMPLETE_CURRENT_TEXT",text_key:"workflow.template.yml.txt",computed_git_blob:w.git_blob,actual_object_claim:false}});
 const construction={schema:"p196-native656-complete-materialization-construction/v1",status:"INERT_COMPLETE_BYTES_ROOT_MATERIALIZES_ACTUAL_OBJECTS_AND_TREE",base_commit:x.base.commit,base_tree:x.base.tree,control_prefix:cp,provider_prefix:pp,workflow_path:wp,predecessor_control_tree:x.oldTree,counts:{controls:controlRows.length,provider:providerRows.length,workflow:1,total:entries.length},entries,control_rows:controlRows,provider_rows:providerRows,old_inverse:inverse,old_overwrites:overwrites,root_owns_actual_tree_commit_ref_activation_and_original:true,actions:report.actions};
 return{texts:text,runtimeManifest:rm,report,manifest,binding,construction,controlRows,providerRows,inverse,overwrites};
}
