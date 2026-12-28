function buildMetadata(data,H,G){
 const clone=x=>JSON.parse(JSON.stringify(x)), eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const assert=(p,m)=>{if(!p)throw Error(m);}, j=x=>JSON.stringify(x,null,2)+"\n",pin=t=>G.textPin(t,H);
 const {config:c,api,sourcePacket:packet,dependencies:deps,rootReview:review,baselineOuter:outer,baselinePlan:oldPlan,baselineDescriptor:oldDescriptor,baselineStatic:oldStatic,baselineComplete101:oldComplete,baselineInputContract:oldContract,rows:oldRows}=data;
 assert(c.module===api.module && eq(api.source,review.source),"fixed source");
 assert(eq(deps.records,oldComplete.records) && Object.keys(deps.records).length===101,"all101 original records");
 assert(api.public_types.length===2 && api.declarations.length===21,"current type scope");
 const byKey=Object.fromEntries(oldRows.map(x=>[x.key,x.pin])),rows=clone(oldRows),outputs=[];
 const emit=(key,path,value)=>{const text=j(value),p=pin(text);outputs.push({key,path,value,text,pin:p});rows.push({key,path,pin:p});byKey[key]=p;return value;};
 const target={...clone(oldDescriptor.targets[0]),module:c.module,path:"research/checkpoints/e8-prefix-certificate-recovery/sources/"+c.module.replace(/\./g,"/")+".lean",...api.source,imports:api.imports,endpoints:api.public_types.map(x=>x.name),print_order:api.public_types.map(x=>x.name.split(".").at(-1)),namespace:c.namespace,object_path:"lib/"+c.module.replace(/\./g,"/")+".olean",required_project_dependency_names:Object.keys(deps.records).sort(),required_project_dependency_count:101,pending_same_cohort:[],intended_types:api.public_types.map(x=>({endpoint:x.name,name:x.name.split(".").at(-1),source_header:x.statement,statement:x.statement,statement_pin:x.pin,start_utf16:x.start_utf16,end_utf16:x.end_utf16}))};
 const targetOrder=[c.module],targetBinding={};
 for(const key of Object.keys(oldPlan.modules[oldPlan.target_order[0]]))targetBinding[key]=clone(target[key]);
 const targetBindings={[c.module]:targetBinding};
 const complete=emit("complete101_binding","dependencies/COMPLETE_ACCEPTED101.json",{...clone(oldComplete),schema:"e8-seven-sixteen-actual-crop623-complete101-v1",records:clone(deps.records),target_order:targetOrder,source_dependencies:byKey.source_dependencies});
 const contract=emit("input_bindings","component/CURRENT_INPUT_CONTRACT.json",{...clone(oldContract),schema:"e8-seven-sixteen-fixed-crop623-input-contract-v1"});
 const descriptor=emit("closed_source_descriptor","specification/SEVEN_SIXTEEN_TARGET_DESCRIPTOR.json",{
  schema:"e8-seven-sixteen-crop623-closed-source-descriptor-v1",status:"EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED",target_order:targetOrder,targets:[target],
  scope:{target_count:1,endpoint_count:2,endpoint_counts:[2],same_cohort_imports:[],union_dependency_count:101,original_dependency_count:100,accepted_crop_count:1,pending_external_source_dependencies:[],all_original_hypotheses_preserved:true,accepted_crop_is_not_target:true},
  source_packet:byKey.source_packet,source_api:byKey.source_api,source_dependencies:byKey.source_dependencies,source_inverse:byKey.source_inverse,mathematical_derivation:byKey.mathematical_derivation,
  historical_source:byKey.historical_source,superseded_sources:[byKey.superseded3864,byKey.superseded_cf144],
  source_author_manifest:byKey.source_author_manifest,source_author_custody:byKey.source_author_custody,
  current_source_review:byKey.source_review,current_source_checks:byKey.source_checks,current_source_manifest:byKey.source_manifest,current_source_custody:byKey.source_custody,
  root_admission:byKey.root_admission,actual_source_freeze:null,native_result:null,
  historical_author_status_qualification:"The immutable author packet records its then-pending genuine slot. The exact later root genuine review is separately bound here. All target source bytes and both public types remain unchanged."
 });
 const stage=clone(outer.staging);
 for(const key of ["joint_source_api","historical_source_packet","historical_source_api","other_inverse_reference","api_boundary_correction","historical_source_review"])delete stage[key];
 stage.input_checkpoint_prefix=c.checkpoint;stage.static_inputs={path:c.ci+"/STATIC_FILES.json",sha256:null,bytes:null};stage.source_branch=c.local_branch;stage.source_plan_path=c.source_plan_path;
 stage.proof_plan={path:c.checkpoint+"/bundle/proof_plan.json",sha256:null,bytes:null};
 stage.evidence_copies=rows.filter(x=>x.key!=="current_source").map(x=>({bundle_path:x.path,path:c.evidence_prefix+"/"+x.path.replace(/\//g,"__"),sha256:x.pin.sha256,bytes:x.pin.bytes}));
 stage.actual_metadata=clone(outer.staging.actual_metadata).map(x=>({...x,path:c.evidence_prefix+"/actual_input__"+x.filename}));
 stage.required_project_dependency_names=target.required_project_dependency_names;stage.target_count=1;stage.printed_endpoints=2;stage.source_modules=targetOrder;stage.target_order=targetOrder;stage.endpoint_counts=[2];stage.per_source_project_dependency_counts={[c.module]:101};
 for(const row of rows)if(row.key!=="current_source")stage[row.key]={path:row.path,...row.pin};
 stage.original_bundle_members=rows.length+1;
 stage.fresh_data_write_count=targetOrder.length+1+stage.evidence_copies.length+stage.actual_metadata.length;
 stage.fresh_write_count=stage.fresh_data_write_count+stage.source_control_bindings.length;
 const counts={...clone(oldPlan.target_counts),printed_endpoints:2,new_endpoints:2};
 const scope={...clone(oldPlan.scope),printed_endpoints:2,endpoint_counts:[2],per_source_dependency_counts:{[c.module]:101}};
 const plan=clone(oldPlan);
 plan.branch=c.local_branch;plan.target_order=targetOrder;plan.modules=targetBindings;plan.target_counts=counts;plan.scope=scope;
 plan.evidence=clone(oldPlan.evidence.slice(0,465)).concat(stage.evidence_copies.concat(stage.actual_metadata).map(({path,sha256,bytes})=>({path,sha256,bytes})));
 const priorStage=clone(oldPlan.prefix_clock_crop623_staging);delete plan.prefix_clock_crop623_staging;
 plan.seven_sixteen_crop623_staging={...priorStage,accepted_dependency_names:stage.required_project_dependency_names,actual_metadata:stage.actual_metadata,endpoint_counts:[2],current_source_review:stage.source_review,current_source_checks:stage.source_checks};
 assert(eq(plan.support_files,oldPlan.support_files),"all28 support unchanged");
 const planText=j(plan),planPin=pin(planText);
 outputs.push({key:"proof_plan",path:"proof_plan.json",value:plan,text:planText,pin:planPin});rows.push({key:"proof_plan",path:"proof_plan.json",pin:planPin});
 stage.proof_plan={path:c.checkpoint+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes};
 const staticFiles={...clone(oldStatic),schema:"e8-seven-sixteen-crop623-hosted-static-input-files-v1",input_checkpoint_prefix:c.checkpoint,bundle_file_count:rows.length,bundle_bytes:rows.reduce((n,x)=>n+x.pin.bytes,0),bundle_files:rows.map(x=>({path:"bundle/"+x.path,sha256:x.pin.sha256,bytes:x.pin.bytes}))};
 const staticText=j(staticFiles),staticPin=pin(staticText);
 stage.static_inputs={path:c.ci+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes};
 outputs.push({key:"static_inputs",path:c.ci+"/STATIC_FILES.json",value:staticFiles,text:staticText,pin:staticPin});
 assert(stage.original_bundle_members===rows.length && rows.length===23,"23 exact runtime bundle files");
 assert(stage.fresh_data_write_count===26 && stage.fresh_write_count===33,"26/33 exact fresh writes");
 assert(eq(plan.evidence.slice(0,465),oldPlan.evidence.slice(0,465)),"465 original evidence preserved");
 return {outputs,rows,stage,targetOrder,targetBindings,counts,scope,descriptor,complete,contract,plan,staticFiles};
}
