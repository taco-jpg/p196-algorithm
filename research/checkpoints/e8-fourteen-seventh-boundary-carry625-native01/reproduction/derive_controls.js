(function deriveFourteenNativeControls(i,G){
 const clone=x=>JSON.parse(JSON.stringify(x)),parse=v=>JSON.parse(v.text),base=parse(i.baseline_outer),plan=parse(i.source_plan),a=i.actual,p=i.paths;
 if(!a||!a.root_admission||!a.source_freeze||!a.local_source||!a.bundle||!a.graft||!a.original_guard)throw Error("Actual root-admitted source freeze is required before runnable controls");
 for(const v of [a.root_admission,a.source_freeze,a.source_plan,a.staging,a.changed_files,a.source_validation,a.local_commit_record,a.preparation])if(!v||!/^[0-9a-f]{40}$/.test(v.git_blob)||!/^[0-9a-f]{64}$/.test(v.sha256)||!(v.bytes>0))throw Error("Missing complete actual source metadata pin");
 for(const v of [a.local_source.commit,a.local_source.tree,a.local_source.parent,a.bundle.git_blob,a.graft.tree])if(!/^[0-9a-f]{40}$/.test(v||""))throw Error("Missing actual source identity");
 if(a.source.git_blob!=="010e2dda6079c9a7cc3e5efec3c2dddf6f0defde"||a.source.sha256!=="29c09b9d815fbd90ecbf09a7feebb1e5ca66208666996b49aaae3e46245c163d"||a.source.bytes!==44037)throw Error("Wrong unchanged q14 source");
 if(a.bundle.prerequisite!=="d788998ed6ac44d7ec5c3549ab48990e47ec417d")throw Error("Bundle prerequisite is distinct from historical plan base");
 if(["git_blob","sha256","bytes"].some(k=>G.textPin(i.source_plan.text)[k]!==a.source_plan[k]))throw Error("Actual source plan full pin");
 if(JSON.stringify(plan.native_input)!==JSON.stringify(base.accepted_input))throw Error("Actual625 identity");
 const target="P196.NeutralNineCap.EightBulkFourteenSeventhBoundary",item=plan.modules[target];
 if(JSON.stringify(plan.target_order)!==JSON.stringify([target])||Object.keys(plan.modules).length!==1||!item||item.endpoints.length!==2)throw Error("One q14 module and two endpoints required");
 if(item.sha256!==a.source.sha256||item.bytes!==a.source.bytes)throw Error("Source plan module binding");
 if(!p.CI||!p.CP||!p.BRANCH||!p.WORKFLOW||!/^[a-z][a-z0-9_]{0,31}$/.test(p.cohort_id))throw Error("Fixed paths");
 const out=clone(base),groups=[],set=(path,value)=>{const keys=path.split(".");let o=out;for(const k of keys.slice(0,-1))o=o[k];const key=keys.at(-1),present=Object.prototype.hasOwnProperty.call(o,key);if(present&&JSON.stringify(o[key])===JSON.stringify(value))return;groups.push({path,before_present:present,before:present?clone(o[key]):null,after:clone(value)});o[key]=clone(value);};
 const wrapper=eval(i.wrapper_generator.text)(i.baseline_wrapper.text,G);
 set("schema","e8-hosted-native-fixed-carry625-fourteen-seventh-boundary-wrapper-plan-v1");set("branch",p.BRANCH);set("workflow_path",p.WORKFLOW);set("cohort_id",p.cohort_id);
 set("wrapper",{path:p.CI+"/run_native.py",sha256:wrapper.pin.sha256,bytes:wrapper.pin.bytes});
 for(const [key,file] of [["content_transport","restore_sixth_carry625.py"],["delta_parts_reconstruction","reassemble_sixth_carry625.py"],["packer","pack_native.py"]])set("helpers."+key+".path",p.CI+"/"+file);
 set("proof.plan_bytes",a.source_plan.bytes);set("proof.plan_sha256",a.source_plan.sha256);set("proof.plan_path",a.source_plan_path);
 set("proof.source_bundle",{path:p.CI+"/assets/fourteen_seventh_boundary_carry625_source.bundle",sha256:a.bundle.sha256,bytes:a.bundle.bytes});set("proof.source_commit",a.local_source.commit);set("proof.source_tree",a.local_source.tree);set("proof.target_order",[target]);
 set("scope.target_order",[target]);set("scope.mathematical_sources",[{...item,git_blob:a.source.git_blob,source_status:"SOURCE02_REVIEWED_UNCOMPILED"}]);set("scope.source_options",[{module:target,options:item.options}]);
 for(const key of ["complete_required_accepted_records","current_required_accepted_records"])set("scope."+key,{path:p.CP+"/input/REQUIRED_105_RECORDS.json",...i.required.pin});
 set("scope.required_record_order_qualification","The exact historical required105 body is an alphabetical inventory. The actual complete import DAG and dependency-before-consumer order are verified separately; no inventory order is relabelled.");
 set("scope.native_prefix","e8-native-fixed-carry625-"+p.cohort_id+"-");set("scope.actual_source_semantic_review",a.root_admission);set("scope.source_root_binding",a.root_admission);
 set("scope.original_freeze_receipt",a.source_freeze);set("scope.actual_source_original_receipt",a.publication);
 set("scope.complete_original_source_subtree",a.graft);set("scope.prepared_source_plan",a.source_plan);
 set("scope.source_bundle_only",{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes,path:a.bundle.origin_path,source_commit:a.local_source.commit,source_tree:a.local_source.tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false});
 set("scope.original_preparation",{genuine_handoff:i.preparation_genuine.pin,root_source_admission:a.root_admission,...a.producer,preparation_number:1,source_number:2});
 set("scope.original_source_archives",Object.fromEntries(a.original_artifacts.map(id=>[String(id),"CONSUMED_FOREVER"])));
 set("scope.source_collector",{...a.collector,own_log:"CONSUMED_FOREVER"});set("scope.source_producer_ownlog","CONSUMED_FOREVER");
 set("scope.source_review_roles",[{module:target,review:i.source_genuine.pin,source_API:i.source_api.pin,root_adoption:i.source_root.pin,status:"SOURCE02_REVIEWED_UNCOMPILED"}]);
 set("scope.source_staging",{changed_files:a.changed_files,staging:a.staging,source_validation:a.source_validation,original_commit_record:a.local_commit_record});
 set("scope.inherited_executed_baseline",{candidate:"6943a54be7ce42ae67cb85a8715a9ad84e04de1d",tree:"7f2819779584d36eca6984f5b5f1e98a4c83336b",run:52311659576,job:161783518394,attempt:1,conclusion:"success",compatible625_restore_succeeded:true,strict_gate_succeeded:true,packet:i.baseline_packet.pin,author_handoff:i.baseline_handoff.pin,genuine:i.baseline_genuine.pin,terminal:i.baseline_terminal.pin,qualification:"Actually executed Seventh native02 compatible625 restoration and strict gate succeeded. Its theorem acceptance remains a separate root original-evidence decision; no proof is replayed by this author."});
 set("scope.dispatch",{branch:p.BRANCH,workflow:p.WORKFLOW,attempt:1,activation_owner:"ROOT"});
 set("scope.runtime_source_materialization",{aliases:[{path:p.CI+"/assets/fourteen_seventh_boundary_carry625_source.bundle",pin:{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes},origin_path:a.bundle.origin_path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},{path:p.CI+"/assets/FREEZE_RECEIPT.json",pin:a.source_freeze,origin_path:a.freeze_origin_path,mode:"100644",type:"blob",opaque:false,body_read_by_author:true}],original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false});
 set("scope.historical_source_dependency_qualification","The exact105 accepted record bodies and historical alphabetical inventory are retained. Actual q14 SOURCE02 is bound to its admitted SOURCE01 preparation output. No accepted proof is rebuilt or replayed and no other input map is merged.");
 set("scope.source_original_guard",a.original_guard);set("scope.source_actual_review",a.root_admission);set("scope.fixed_author_parent",i.parent);set("scope.current_source_number",2);set("scope.current_preparation_number",1);set("scope.current_native_number",1);
 set("scope.explicit_q14_hypotheses",{same_positive_304k_return:true,width_at_least:7,phase9_last_four:[6,10,10,6],phase9_fifth:10,phase9_sixth:14,phase9_sixth_low:0,phase10_sixth_low:1,both_inlet_hypotheses_preserved:true,UpperTail_provider_imported:false});
 for(const [key,value] of Object.entries({new_targets_verified:0,new_gate_invoked:false,new_mathematical_acceptance:false}))if(base.scope[key]!==value)throw Error("Baseline status not author-only");
 const outer_text=JSON.stringify(out,null,2)+"\n",outer_pin=G.textPin(outer_text);
 let back=clone(out);for(const g of [...groups].reverse()){const ks=g.path.split(".");let o=back;for(const k of ks.slice(0,-1))o=o[k];if(g.before_present)o[ks.at(-1)]=clone(g.before);else delete o[ks.at(-1)];}if(JSON.stringify(back,null,2)+"\n"!==i.baseline_outer.text)throw Error("Complete outer reverse failed");
 const literals=[
 {label:"workflow_display_subject",before:"PhaseNineSeventh",after:"FourteenSeventhBoundary"},
 {label:"control_directory",before:"e8_phase_nine_seventh_carry625_native02_v1",after:p.CI.split("/").at(-1)},
 {label:"workflow_dispatch_and_artifact_namespace",before:"e8-hosted-phase-nine-seventh-carry625-02",after:p.BRANCH.split("/").at(-1)},
 {label:"source_bundle_alias_filename",before:"phase_nine_seventh_carry625_source.bundle",after:"fourteen_seventh_boundary_carry625_source.bundle"},
 {label:"wrapper_sha256_guard",before:i.baseline_wrapper.pin.sha256,after:wrapper.pin.sha256},
 {label:"wrapper_size_guard",before:"assert plan['wrapper']['bytes']=="+i.baseline_wrapper.pin.bytes,after:"assert plan['wrapper']['bytes']=="+wrapper.pin.bytes},
 {label:"outer_plan_sha256",before:i.baseline_outer.pin.sha256,after:outer_pin.sha256}
 ];
 const regions=[];for(const g of literals){let from=0,count=0;while(true){const at=i.baseline_workflow.text.indexOf(g.before,from);if(at<0)break;regions.push({...g,start_utf16:at,end_utf16:at+g.before.length});count++;from=at+g.before.length;}if(!count)throw Error("Missing workflow group "+g.label);g.count=count;}
 regions.sort((a,b)=>a.start_utf16-b.start_utf16);let wf="",pos=0,offset=0;for(const r of regions){if(r.start_utf16<pos)throw Error("Overlapping literals");wf+=i.baseline_workflow.text.slice(pos,r.start_utf16)+r.after;pos=r.end_utf16;r.current_start_utf16=r.start_utf16+offset;r.current_end_utf16=r.current_start_utf16+r.after.length;offset+=r.after.length-r.before.length;}wf+=i.baseline_workflow.text.slice(pos);
 let rev=wf;for(const r of [...regions].reverse())rev=rev.slice(0,r.current_start_utf16)+r.before+rev.slice(r.current_end_utf16);if(rev!==i.baseline_workflow.text)throw Error("Complete workflow reverse failed");
 return {wrapper_text:wrapper.text,wrapper_pin:wrapper.pin,outer:out,outer_text,outer_pin,workflow_text:wf,workflow_pin:G.textPin(wf),inverse:{schema:"p196.fourteen-boundary-native01-controls-exact-inverse.v1",baseline:{wrapper:i.baseline_wrapper.pin,outer:i.baseline_outer.pin,workflow:i.baseline_workflow.pin},current:{wrapper:wrapper.pin,outer:outer_pin,workflow:G.textPin(wf)},wrapper:wrapper.inverse,outer_groups:groups,workflow_groups:literals,workflow_regions:regions,forward_exact:true,reverse_exact:true,source_plan_unchanged:true,accepted105_records_unchanged:true,limits_and_gates_unchanged:true}};
})