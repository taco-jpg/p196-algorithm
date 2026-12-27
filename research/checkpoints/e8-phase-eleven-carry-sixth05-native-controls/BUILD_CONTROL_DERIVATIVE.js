function buildPhase11Alpha05Controls(){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const cp=x=>JSON.parse(JSON.stringify(x)), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), out=cp(load("pg_phase11alpha05_baseline_outer")), base=cp(out);
 const id=load("pg_phase11alpha05_identity"), sr=load("pg_phase11alpha05_actual_source_root"), actual=load("pg_phase11alpha05_actual_supplied"), sp=load("pg_phase11alpha05_actual_plan"), sourcePeer=load("pg_phase11alpha05_alpha_source_peer"), baseline=load("pg_phase11alpha05_baseline"), producer=load("pg_phase11alpha05_source_collector_root").producer;
 const pin=k=>load("pg_phase11alpha05_"+k+"_pin"), changes=[];
 const set=(path,value)=>{const ks=path.split("/").filter(Boolean);let x=out;for(const k of ks.slice(0,-1))x=x[k];const k=ks.at(-1),had=Object.hasOwn(x,k),old=had?cp(x[k]):null;if(had&&eq(old,value))return;changes.push({id:changes.length+1,path,before_present:had,before:old,after:cp(value)});x[k]=cp(value);};
 set("/branch",id.branch);set("/workflow_path",id.workflow);set("/cohort_id",id.cohort_id);
 set("/wrapper/path",out.wrapper.path.replace(id.old_control,id.control));
 for(const k of ["content_transport","delta_parts_reconstruction","packer"])set("/helpers/"+k+"/path",out.helpers[k].path.replace(id.old_control,id.control));
 set("/scope/diagnostic_display/path",out.scope.diagnostic_display.path.replace(id.old_control,id.control));
 set("/proof/source_commit",actual.source_commit);set("/proof/source_tree",actual.source_tree);
 set("/proof/plan_path",actual.installed_plan);set("/proof/plan_sha256",actual.plan.sha256);set("/proof/plan_bytes",actual.plan.bytes);
 set("/proof/source_bundle",{path:sr.bundle.path,sha256:actual.bundle.sha256,bytes:actual.bundle.bytes});
 set("/scope/source_custody_publication",{commit:null,tree:null,root:pin("actual_source_root"),binding:"Standalone exact accepted source-custody receipt. The fixed root100 candidate separately materializes the original bundle and freeze aliases; no later parent is assumed."});
 set("/scope/original_preparation",{...producer,authority:"Preserved ordinary producer metadata in the successful first collector and root source-custody receipt.",independent_control_review:pin("preparation_peer")});
 set("/scope/original_source_control_review",pin("preparation_peer"));
 set("/scope/original_artifact_publication",{commit:null,tree:null,publisher_head:sr.original_source_collector.head,publisher_run_id:sr.original_run,publisher_job_id:sr.original_job,publisher_attempt:1,prefix:sr.complete_output.prefix,bundle_git_blob:actual.bundle.git_blob,source_plan_git_blob:actual.plan.git_blob,original_pair_and_log_permanently_consumed:true,original_publication_receipt:sr.original_receipt,output_tree:load("pg_phase11alpha05_actual_collector_receipt").output_tree,complete_original_output_subtree:sr.complete_output.subtree,complete_original_output_files:sr.complete_output.files,original_pair:sr.original_archives,original_log:sr.original_log,root_source_custody:pin("actual_source_root")});
 set("/scope/original_freeze_receipt",{path:id.source_prefix+"/original_output/freeze/FREEZE_RECEIPT.json",...pin("actual_freeze")});
 set("/scope/prepared_source_plan",{status:"EXACT_ORIGINAL_FROZEN_SOURCE_PLAN_CUSTODY_BOUND",path:id.source_prefix+"/original_output/freeze/phase_eleven_carry_sixth_source_pins.json",...actual.plan,frozen_path:actual.installed_plan});
 set("/scope/mathematical_sources/0",{...sp.modules[sp.target_order[0]],git_blob:sourcePeer.source.git_blob});
 set("/scope/mathematical_source_reviews/phase11_cellwise_arithmetic/role","Historical exact b4bb49b8 provider mathematics and preserved public types. The selected alpha05 source is separately bound by its genuine strict alpha-repair peer.");
 set("/scope/mathematical_source_reviews/normalization/role","Historical normalized Phase11 source9188 and Carry04 source042a; selected provider is alpha05 b0c35af5, with unchanged public interfaces and its separate genuine source peer.");
 set("/scope/mathematical_source_reviews/phase11_strict_alpha",{path:"reviews/Phase11.alpha05.spatial.json",...pin("alpha_source_peer"),schema:sourcePeer.schema,status:sourcePeer.status,role:"Current exact b0c35af5; 42 underscore insertions only, all75 proof bodies and all3 public declarations unchanged.",source:sourcePeer.source,source_files:sourcePeer.source_files,source_packet:sourcePeer.source_packet});
 set("/scope/source_branch",actual.source_branch);
 set("/scope/source_staging",sp.phase_eleven_carry_staging);
 set("/scope/immutable_control_roles/source_bundle","Actual c756dbfe source freeze includes all seven original input/result control installations with exact source-plan support pins; the original bundle is supplied unchanged.");
 set("/scope/source_custody_review",{status:sr.status,root:pin("actual_source_root"),root_binding_checks:sr.check_count,all102_records_exact:true,all_frozen_plan_bytes_exact:true,source_compile_status:"UNCOMPILED",source_proof_gate_required:true});
 set("/scope/prior_executed_native04",{head:baseline.head,tree:load("pg_phase11alpha05_baseline_commit").tree.sha,run:52030011960,job:160873945543,attempt:1,conclusion:"failure",first_target_failed:"STRICT_UNUSED_VARIABLE_ERRORS",accepted_targets:0,source_commit:base.proof.source_commit,source_tree:base.proof.source_tree,source_plan_sha256:base.proof.plan_sha256,source_packet:pin("baseline_packet"),independent_control_peer:pin("baseline_peer"),original_log_consumed:true,failure_context:pin("alpha_failure_context"),old_failed_source:sourcePeer.original_source,current_Phase11_source:sourcePeer.source,Carry05_and_Sixth02_source_bytes_unchanged:true,current_source_changed_only_in_Phase11:true,strict_alpha_source_review:pin("alpha_source_peer"),resource_changes:0});
 if(!eq(out.scope.mathematical_sources.slice(1),base.scope.mathematical_sources.slice(1)))throw Error("Consumers changed");
 const oldText=load("pg_phase11alpha05_baseline_outer_text"),newText=JSON.stringify(out,null,2)+"\n";if(JSON.stringify(base,null,2)+"\n"!==oldText)throw Error("old serialization");
 let reverse=cp(out);for(const c of [...changes].reverse()){const ks=c.path.split("/").filter(Boolean);let x=reverse;for(const k of ks.slice(0,-1))x=x[k];if(!eq(x[ks.at(-1)],c.after))throw Error("JSON reverse");if(c.before_present)x[ks.at(-1)]=cp(c.before);else delete x[ks.at(-1)];}
 if(JSON.stringify(reverse,null,2)+"\n"!==oldText)throw Error("Full JSON inverse");
 const wfEdits=[],wold=load("pg_phase11alpha05_baseline_workflow_text");let wnew=wold;
 const replace=(label,before,after)=>{const at=[];let pos=0;while((pos=wnew.indexOf(before,pos))>=0){at.push(pos);pos+=before.length;}if(!at.length)throw Error("Missing WF "+label);const next=wnew.split(before).join(after);const afterAt=[];let delta=0;for(const p of at){afterAt.push(p+delta);delta+=after.length-before.length;}wfEdits.push({id:wfEdits.length+1,label,before,after,before_offsets:at,after_offsets:afterAt,occurrences:at.length});wnew=next;};
 replace("workflow title","E8 PhaseElevenCarrySixth04 strict verification","E8 PhaseElevenCarrySixth05 strict verification");
 replace("fresh native branch, runtime, workflow and artifact family","e8-hosted-phase-eleven-carry-sixth04","e8-hosted-phase-eleven-carry-sixth05");
 replace("fresh control directory",id.old_control,id.control);
 replace("actual frozen original source prefix",id.old_source_prefix,id.source_prefix);
 replace("exact new wrapper-plan digest",pin("baseline_outer").sha256,G.textPin(newText).sha256);
 let inv=wnew;for(const c of [...wfEdits].reverse()){for(const pos of [...c.after_offsets].reverse()){if(inv.slice(pos,pos+c.after.length)!==c.after)throw Error("WF inverse slice");inv=inv.slice(0,pos)+c.before+inv.slice(pos+c.after.length);}}
 if(inv!==wold)throw Error("WF whole inverse");
 store("pg_phase11alpha05_new_outer",out);store("pg_phase11alpha05_new_outer_text",newText);store("pg_phase11alpha05_new_outer_pin",G.textPin(newText));store("pg_phase11alpha05_new_workflow_text",wnew);store("pg_phase11alpha05_new_workflow_pin",G.textPin(wnew));store("pg_phase11alpha05_json_changes",changes);store("pg_phase11alpha05_workflow_edits",wfEdits);
 return {outer:G.textPin(newText),workflow:G.textPin(wnew),json_groups:changes.length,workflow_groups:wfEdits.length,workflow_occurrences:wfEdits.map(x=>({label:x.label,count:x.occurrences})),helpers_unchanged:5,functions_unchanged:65};
}
