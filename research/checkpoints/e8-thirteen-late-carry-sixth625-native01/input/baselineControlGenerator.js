(function deriveSeventhNative02(i,G){
const base=JSON.parse(i.baseline_outer.text),ad=JSON.parse(i.source_admission.text),plan=JSON.parse(i.source_plan.text),p=i.paths,current=JSON.parse(i.baseline_outer.text),groups=[];
const copy=x=>JSON.parse(JSON.stringify(x));function set(path,value){const keys=path.split(".");let o=current;for(const k of keys.slice(0,-1))o=o[k];const key=keys.at(-1),present=Object.prototype.hasOwnProperty.call(o,key);groups.push({path,before_present:present,before:present?copy(o[key]):null,after:copy(value)});o[key]=copy(value);}
const oldCI=i.baseline_paths.CI;function moved(x){return JSON.parse(JSON.stringify(x).split(oldCI).join(p.CI));}
set("branch",p.BRANCH);set("workflow_path",p.WORKFLOW);set("cohort_id",p.cohort_id);
set("wrapper.path",p.CI+"/run_native.py");
for(const key of ["content_transport","delta_parts_reconstruction","packer"])set("helpers."+key+".path",moved(base.helpers[key]).path);
set("proof.plan_bytes",ad.actual_source_plan.bytes);set("proof.plan_path",JSON.parse(i.freeze.text).source_plan.path);set("proof.plan_sha256",ad.actual_source_plan.sha256);
set("proof.source_bundle",{path:p.CI+"/assets/phase_nine_seventh_carry625_source.bundle",sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes});
set("proof.source_commit",ad.actual_local_source.commit);set("proof.source_tree",ad.actual_local_source.tree);
set("scope.mathematical_sources",ad.endpoints.length===2?[{...plan.modules[ad.module],git_blob:ad.source.git_blob,source_status:"SOURCE02_REVIEWED_UNCOMPILED"}]:[]);
for(const key of ["complete_required_accepted_records","current_required_accepted_records"])set("scope."+key,{path:p.CP+"/input/REQUIRED_105_RECORDS.json",...ad.actual_required105});
set("scope.required_record_order_qualification",ad.inventory_order_qualification);
set("scope.native_prefix","e8-native-fixed-carry625-"+p.cohort_id+"-");
set("scope.actual_source_semantic_review",i.source_admission.pin);set("scope.source_root_binding",i.source_admission.pin);
set("scope.original_freeze_receipt",ad.source_freeze);set("scope.actual_source_original_receipt",ad.publication);
set("scope.complete_original_source_subtree",{path:ad.original_graft.path,tree:ad.original_graft.tree,files:ad.original_graft.files,nodes:34,audit:ad.original_graft.audit,root_checks_reused:ad.original_graft.checks});
set("scope.prepared_source_plan",ad.actual_source_plan);
set("scope.source_bundle_only",{git_blob:ad.actual_source_bundle.git_blob,sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes,path:ad.actual_source_bundle.path,source_commit:ad.actual_local_source.commit,source_tree:ad.actual_local_source.tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false});
set("scope.original_preparation",{root:i.preparation_root.pin,head:ad.producer.head,run:ad.producer.run,job:ad.producer.job,attempt:1,status:"SUCCESS",preparation_number:3,source_number:2});
set("scope.original_source_archives",{"18050235686":"CONSUMED_FOREVER","18048084366":"CONSUMED_FOREVER"});
set("scope.source_collector",{head:ad.collector.head,run:ad.collector.run,job:ad.collector.job,attempt:1,status:"SUCCESS",own_log:"CONSUMED_FOREVER"});
set("scope.source_producer_ownlog","CONSUMED_FOREVER");
set("scope.source_review_roles",[{module:ad.module,review:ad.source_genuine,source_API:i.source_api.pin,status:"SOURCE02_REVIEWED_UNCOMPILED"}]);
set("scope.source_staging",{changed_files:ad.changed_files,staging:ad.staging,source_validation:ad.source_validation,original_commit_record:i.local_commit_record.pin});
set("scope.inherited_executed_baseline",{candidate:i.baseline.candidate,tree:i.baseline.tree,run:i.baseline.run,job:i.baseline.job,attempt:1,conclusion:"failure",compatible625_restore_succeeded:true,source01_strict_failed:true,packet:i.baseline_packet.pin,author_handoff:i.baseline_handoff.pin,genuine:i.baseline_genuine.pin,diagnosis:i.baseline_diagnosis.pin,qualification:"Immediate actually executed Seventh native01 controls. The exact compatible625 input was restored before source01 failed at an unavailable tactic. This is an executed control baseline, not a successful theorem proof."});
set("scope.dispatch",{branch:p.BRANCH,workflow:p.WORKFLOW,attempt:1,activation_owner:"ROOT"});
set("scope.runtime_source_materialization",{aliases:[{path:p.CI+"/assets/phase_nine_seventh_carry625_source.bundle",pin:{git_blob:ad.actual_source_bundle.git_blob,sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes},origin_path:ad.actual_source_bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},{path:p.CI+"/assets/FREEZE_RECEIPT.json",pin:ad.source_freeze,origin_path:ad.original_graft.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}],original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false});
set("scope.historical_source_dependency_qualification","The complete105 serialized inventory remains the exact historical alphabetical inventory; the import DAG closure is checked separately. Current SOURCE02 is bound to actual SOURCE03 freeze. No old source/API/receipt body is rewritten and no accepted input is rebuilt.");
set("scope.source_original_guard",ad.original_guard);set("scope.source_actual_review",i.source_admission.pin);
set("scope.fixed_author_parent",i.parent);set("scope.current_source_number",2);set("scope.current_preparation_number",3);set("scope.current_native_number",2);
const text=JSON.stringify(current,null,2)+"\n";
let back=copy(current);for(const g of [...groups].reverse()){const ks=g.path.split(".");let o=back;for(const k of ks.slice(0,-1))o=o[k];if(g.before_present)o[ks.at(-1)]=copy(g.before);else delete o[ks.at(-1)];}
if(JSON.stringify(back,null,2)+"\n"!==i.baseline_outer.text)throw Error("Complete outer inverse failed");
const repl=[{key:"control_directory",before:"e8_phase_nine_seventh_carry625_native01_v1",after:"e8_phase_nine_seventh_carry625_native02_v1"},{key:"dispatch_workflow_artifact_namespace",before:"e8-hosted-phase-nine-seventh-carry625-01",after:"e8-hosted-phase-nine-seventh-carry625-02"},{key:"outer_plan_digest",before:i.baseline_outer.pin.sha256,after:G.textPin(text).sha256}];
let wf=i.baseline_workflow.text;const regions=[];for(const r of repl){const positions=[];let from=0;while(true){const at=i.baseline_workflow.text.indexOf(r.before,from);if(at<0)break;positions.push(at);from=at+r.before.length;}if(!positions.length)throw Error("Missing workflow literal");r.count=positions.length;for(const at of positions)regions.push({...r,start_utf16:at,end_utf16:at+r.before.length});wf=wf.split(r.before).join(r.after);}
regions.sort((a,b)=>a.start_utf16-b.start_utf16);let offset=0;for(const r of regions){r.current_start_utf16=r.start_utf16+offset;r.current_end_utf16=r.current_start_utf16+r.after.length;offset+=r.after.length-r.before.length;}
let reverse=wf;for(const r of [...regions].reverse())reverse=reverse.slice(0,r.current_start_utf16)+r.before+reverse.slice(r.current_end_utf16);if(reverse!==i.baseline_workflow.text)throw Error("Complete workflow inverse failed");
return {outer:current,outer_text:text,workflow_text:wf,outer_pin:G.textPin(text),workflow_pin:G.textPin(wf),inverse:{schema:"p196.seventh-native02-controls-exact-inverse.v1",baseline:{outer:i.baseline_outer.pin,workflow:i.baseline_workflow.pin,wrapper:i.wrapper.pin},current:{outer:G.textPin(text),workflow:G.textPin(wf),wrapper:i.wrapper.pin},outer_groups:groups,workflow_groups:repl,workflow_regions:regions,all65_complete_python_definitions_unchanged:true,all65_function_headers_unchanged:true,forward_exact:true,reverse_exact:true,source_plan_unchanged:true,accepted105_records_unchanged:true,limits_and_gates_unchanged:true}};
})