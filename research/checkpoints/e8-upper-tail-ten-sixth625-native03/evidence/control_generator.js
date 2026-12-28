(function deriveUpperNative03(i,G) {
 const copy=x=>JSON.parse(JSON.stringify(x)),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),parse=x=>JSON.parse(x.text),c=parse(i.config),a=c.actual,p=c.paths;
 const out=parse(i.baseline_outer),before=copy(out),plan=parse(i.source_plan),root=parse(i.actual_root),target="P196.NeutralNineCap.EightBulkUpperTailTenRefinement",item=plan.modules[target],groups=[];
 for(const x of Object.values(i))if(x?.text!==undefined&&!same(G.textPin(x.text),x.pin))throw Error("Full derivation input identity");
 if(a.root_admission.git_blob!==i.actual_root.pin.git_blob||a.source.git_blob!=="1421fe17a7ae92551c925b8bbbf087b345c102ad"||a.source.bytes!==40684||a.source.sha256!=="5b1ceaabe40ce3561d3d7525e2817900f598b445ff6fe3fa137a419658e7a6e0")throw Error("Exact admitted source03");
 if(!same(root.actual_source.source_plan,a.source_plan)||!same(G.textPin(i.source_plan.text),a.source_plan)||root.native_proof_acceptance!==null)throw Error("Actual admitted plan");
 if(!same(plan.native_input,out.accepted_input)||!same(plan.target_order,[target])||Object.keys(plan.modules).length!==1||item.endpoints.length!==2||item.sha256!==a.source.sha256||item.bytes!==a.source.bytes)throw Error("Same625 one module two endpoints");
 if(i.baseline_wrapper.pin.git_blob!=="9dd322c966bed72aef4e4d05138fa380b4f4b738"||i.baseline_wrapper.pin.bytes!==21557)throw Error("Executed Upper wrapper exact byte guard");
 function set(path,value){const ks=path.split(".");let o=out;for(const k of ks.slice(0,-1))o=o[k];const key=ks.at(-1),present=Object.hasOwn(o,key);if(present&&same(o[key],value))return;groups.push({path,before_present:present,before:present?copy(o[key]):null,after_present:true,after:copy(value)});o[key]=copy(value);}
 set("branch",p.BRANCH);set("workflow_path",p.WORKFLOW);set("cohort_id",p.cohort_id);
 set("wrapper",{path:p.CI+"/run_native.py",sha256:i.baseline_wrapper.pin.sha256,bytes:i.baseline_wrapper.pin.bytes});
 for(const [key,file] of [["content_transport","restore_sixth_carry625.py"],["delta_parts_reconstruction","reassemble_sixth_carry625.py"],["packer","pack_native.py"]])set("helpers."+key+".path",p.CI+"/"+file);
 set("proof.plan_bytes",a.source_plan.bytes);set("proof.plan_sha256",a.source_plan.sha256);set("proof.plan_path",a.source_plan_path);
 set("proof.source_bundle",{path:p.CI+"/assets/upper_tail_ten_sixth625_source.bundle",sha256:a.bundle.sha256,bytes:a.bundle.bytes});
 set("proof.source_commit",a.local_source.commit);set("proof.source_tree",a.local_source.tree);
 set("scope.mathematical_sources",[{...item,git_blob:a.source.git_blob,source_status:"SOURCE03_REVIEWED_UNCOMPILED"}]);
 set("scope.source_options",[{module:target,options:item.options}]);set("scope.required_pending_predecessors",{[target]:[]});
 for(const key of ["complete_required_accepted_records","current_required_accepted_records"])set("scope."+key,{path:p.CP+"/input/REQUIRED_105_RECORDS.json",...i.required.pin});
 set("scope.native_prefix","e8-native-fixed-carry625-"+p.cohort_id+"-");
 for(const key of ["actual_source_semantic_review","source_root_binding","source_actual_review"])set("scope."+key,a.root_admission);
 set("scope.original_freeze_receipt",a.source_freeze);set("scope.actual_source_original_receipt",a.publication);set("scope.complete_original_source_subtree",a.graft);set("scope.prepared_source_plan",a.source_plan);
 set("scope.source_bundle_only",{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes,path:a.bundle.origin_path,source_commit:a.local_source.commit,source_tree:a.local_source.tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false});
 set("scope.original_preparation",{genuine_handoff:a.preparation_genuine,root_preparation_adoption:a.preparation_root,root_source_admission:a.root_admission,...a.producer,preparation_number:3,source_number:3});
 set("scope.original_source_archives",Object.fromEntries(a.original_artifacts.map(id=>[String(id),"CONSUMED_FOREVER"])));
 set("scope.source_collector",{...a.collector,own_log:"CONSUMED_FOREVER"});
 set("scope.source_review_roles",[{module:target,review:i.source_genuine.pin,source_API:i.source_API.pin,root_adoption:i.source_root.pin,status:"SOURCE03_REVIEWED_UNCOMPILED"}]);
 set("scope.source_staging",{changed_files:a.changed_files,staging:a.staging,source_validation:a.source_validation,original_commit_record:a.local_commit_record});
 set("scope.inherited_executed_baseline",c.executed_baseline);set("scope.dispatch",{branch:p.BRANCH,workflow:p.WORKFLOW,attempt:1,activation_owner:"ROOT"});
 set("scope.runtime_source_materialization",{aliases:[{path:p.CI+"/assets/upper_tail_ten_sixth625_source.bundle",pin:{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes},origin_path:a.bundle.origin_path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},{path:p.CI+"/assets/FREEZE_RECEIPT.json",pin:a.source_freeze,origin_path:a.freeze_origin_path,mode:"100644",type:"blob",opaque:false,body_read_by_author:true}],original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false});
 set("scope.historical_source_dependency_qualification","Exact105 complete accepted records and their frozen dependency-before-consumer159-edge order are retained. Actual UpperTail SOURCE03 is bound to admitted preparation03 output. No accepted proof is rebuilt or replayed and no distinct input maps are merged. Historical e83 target labels do not select a different target.");
 set("scope.source_original_guard",a.original_guard);set("scope.fixed_author_parent",c.parent);
 for(const key of ["current_source_number","current_preparation_number","current_native_number"])set("scope."+key,3);
 set("scope.prior_native_failure",a.prior_native_failure);set("scope.prior_OOM_location",null);set("scope.performance_measured",false);
 if(!same(out.limits,before.limits)||!same(out.accepted_input,before.accepted_input)||!same(out.runtime_artifact,before.runtime_artifact))throw Error("Guard or limits changed");
 const outer_text=JSON.stringify(out,null,2)+"\n",outer_pin=G.textPin(outer_text);
 const literals=[{label:"control_directory",before:"e8_upper_tail_ten_sixth625_native02_v1",after:p.CI.split("/").at(-1)},{label:"workflow_dispatch_artifact_and_job_directory",before:"e8-hosted-upper-tail-ten-sixth625-02",after:p.BRANCH.split("/").at(-1)},{label:"outer_plan_sha256",before:i.baseline_outer.pin.sha256,after:outer_pin.sha256}];
 const regions=[];for(const g of literals){let at=0,count=0;while((at=i.baseline_workflow.text.indexOf(g.before,at))>=0){regions.push({...g,start_utf16:at,end_utf16:at+g.before.length});at+=g.before.length;count++;}if(!count)throw Error("Missing workflow identity");g.count=count;}
 regions.sort((a,b)=>a.start_utf16-b.start_utf16);let workflow_text="",pos=0,shift=0;
 for(const r of regions){if(r.start_utf16<pos)throw Error("Overlapping text groups");workflow_text+=i.baseline_workflow.text.slice(pos,r.start_utf16)+r.after;pos=r.end_utf16;r.current_start_utf16=r.start_utf16+shift;r.current_end_utf16=r.current_start_utf16+r.after.length;shift+=r.after.length-r.before.length;}workflow_text+=i.baseline_workflow.text.slice(pos);
 let back=copy(out);for(const g of [...groups].reverse()){const ks=g.path.split(".");let o=back;for(const k of ks.slice(0,-1))o=o[k];if(g.before_present)o[ks.at(-1)]=copy(g.before);else delete o[ks.at(-1)];}
 if(JSON.stringify(back,null,2)+"\n"!==i.baseline_outer.text)throw Error("Complete outer inverse");
 let wback=workflow_text;for(const r of [...regions].reverse()){if(wback.slice(r.current_start_utf16,r.current_end_utf16)!==r.after)throw Error("Current selected workflow region");wback=wback.slice(0,r.current_start_utf16)+r.before+wback.slice(r.current_end_utf16);}
 if(wback!==i.baseline_workflow.text)throw Error("Complete workflow inverse");
 if(!workflow_text.includes("assert plan['wrapper']['bytes']==21557")||!workflow_text.includes(i.baseline_wrapper.pin.sha256))throw Error("Wrapper literal hash/bytes");
 const workflow_pin=G.textPin(workflow_text);
 return{wrapper_text:i.baseline_wrapper.text,wrapper_pin:i.baseline_wrapper.pin,outer:out,outer_text,outer_pin,workflow_text,workflow_pin,inverse:{schema:"p196.upper-tail-native03.complete-control-inverse.v1",baseline:{wrapper:i.baseline_wrapper.pin,outer:i.baseline_outer.pin,workflow:i.baseline_workflow.pin},current:{wrapper:i.baseline_wrapper.pin,outer:outer_pin,workflow:workflow_pin},wrapper_complete_bytes_unchanged:true,outer_groups:groups,workflow_groups:literals,workflow_regions:regions,complete_forward_exact:true,complete_reverse_exact:true,unchanged_limits_and_algorithms:true,source_proof_changed_by_controller_author:false}};
})
