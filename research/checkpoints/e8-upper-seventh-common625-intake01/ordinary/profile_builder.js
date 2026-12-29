function buildCompatible627Profile(input,G){
 const clone=x=>JSON.parse(JSON.stringify(x)),need=(v,m)=>{if(!v)throw Error(m)};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=x=>{need(x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)&&Number.isSafeInteger(x.bytes)&&x.bytes>0,"Complete immutable pin required");return clone(x)};
 const dep=input.dependencies,common=dep.accepted_common_input,providers=dep.accepted_external_native_providers;
 need(providers.length===2&&providers.map(p=>p.role).join(",")==="Upper,Seventh","Two exact accepted providers");
 const rows=dep.full_parent_record_binding_rows,names=new Set(rows.map(x=>x.module));
 need(rows.length===625&&names.size===625&&rows.every(x=>x.upper_exact===true&&x.seventh_exact===true&&x.complete_record_computed_pin.sha256.length===64),"Reuse the complete prior625-record binding authority");
 need(input.required.count===105&&Object.keys(input.required.records).length===105&&same(input.required.records,dep.complete_required105_records),"Exact complete105 requirements");
 need(dep.accepted_base_order.length===105&&new Set(dep.accepted_base_order).size===105&&dep.accepted_base_order.every(n=>Object.hasOwn(input.required.records,n)),"Exact derived105 order");
 const contract={pairs:625,source_plan_sha256:common.source_plan_sha256,intake_receipt_sha256:common.intake_receipt_sha256,modules_sha256:common.map.sha256};
 need(input.parent_receipt.pairs===625&&input.parent_receipt.modules_sha256===contract.modules_sha256&&input.parent_receipt.source_plan_sha256===contract.source_plan_sha256,"Actual parent receipt contract");
 const ancestry=clone(input.parent_receipt.ancestry),childAncestry=clone(ancestry);
 need(ancestry.serial_native_edges===3&&ancestry.maximum_effective_ancestry_depth===19,"Exact parent depth");
 childAncestry.serial_native_edges=4;childAncestry.maximum_effective_ancestry_depth=20;
 const profile={
  schema:"p196.e8-fixed-upper-seventh-common625-profile.v1",
  status:"EXACT_ACCEPTED_SIBLINGS_BOUND_PENDING_627_COMPOSITION",
  common_parent:contract,
  parent:{admission:pin(common.root),plan:pin(input.common_plan_pin),receipt:pin(input.common_receipt_pin),map:pin(common.map),pairs:625},
  required105:pin(common.complete_required105_document),derived_required_order:clone(dep.accepted_base_order),
  cohort_order:["upper","seventh"],cohorts:{},
  parent_ancestry:ancestry,child_ancestry:childAncestry,
  original625_binding_authority:{dependencies:pin(input.q18_dependency_pin),complete_record_rows:625,both_original_projections_equal:true,new_master_or_map_synthesized:false},
  actual_output:{upper_original626_receipt:null,seventh_original626_receipt:null,combined627_receipt:null,combined627_map:null,combined627_transport:null,root_runtime_admission:null},
  provenance_policy:{preserve_all625_complete_records:true,preserve_both_complete_original_target_records:true,relocate_only_validated_parent_payload_and_receipt_paths:true,no_sibling_rebased_on_other:true,no_synthetic_original_master:true},
  proof_actions:{compilers:0,checkers:0,replay:0,graph_queries:0,new_mathematical_credit:0},
  runtime_scope:{logical_prerequisites:107,common_original_prerequisites:105,accepted_siblings:2,actual_output_pairs_pending:627},
  source_authority:pin(input.q18_dependency_pin)
 };
 for(let i=0;i<providers.length;i++){
  const p=providers[i],cid=profile.cohort_order[i],m=input.cohorts[cid],name=p.module,item=p.complete_original_source_binding;
  need(m&&m.artifact&&m.source_plan&&m.validation_plan&&m.validation_plan_pin&&m.context,"Missing exact original transport/context: "+cid);
  const art=clone(m.artifact),accepted=art.accepted_targets[name],target=p.complete_original_target,context=m.context;
  need(!names.has(name)&&same(p.original_native_input_contract,contract)&&same(m.source_plan.native_input,contract),"Original625 native input changed");
  need(same(m.source_plan.modules,{[name]:item})&&same(m.source_plan.target_order,[name]),"Complete original source plan binding changed");
  need(target.status==="passed"&&target.module===name&&target.source_sha256===p.source.sha256&&target.object_sha256===p.opaque_object_metadata.sha256&&target.strict_object_and_replayed_object_identical===true,"Original passed target changed");
  need(same(target.endpoints,item.endpoints)&&Object.keys(target.axioms).length===2&&item.endpoints.every(e=>same(target.axioms[e],["propext","Classical.choice","Quot.sound"])),"Original endpoint/axiom scope changed");
  need(art.accepted_pair_count===626&&art.baseline_pair_count===625&&same(art.accepted_target_order,[name])&&Object.keys(art.accepted_targets).length===1&&art.master_status==="passed","Original transport scope changed");
  need(art.execution_sha256===p.master.sha256&&art.source_plan_sha256===m.source_plan_pin.sha256&&art.native_context_sha256===m.context_pin.sha256,"Original complete proof metadata identity changed");
  need(art.source_commit===context.source_commit&&art.source_tree===context.source_tree&&art.native_run_id===context.native_run_id&&context.source_plan_sha256===m.source_plan_pin.sha256,"Original distinct native context changed");
  need(context.source_bundle_base_commit===input.native_base_commit&&context.source_bundle_sha256===art.native_source_packet.bundle_sha256,"Original native bundle base changed");
  need(art.baseline_modules_sha256===contract.modules_sha256&&art.baseline_intake_receipt_sha256===contract.intake_receipt_sha256&&art.baseline_source_plan_sha256===contract.source_plan_sha256&&art.baseline_intake_prefix===null,"Original common625 transport changed");
  need(accepted.source_sha256===p.source.sha256&&accepted.object_sha256===p.opaque_object_metadata.sha256&&accepted.receipt_sha256===p.original_target_pin.sha256,"Original accepted pair changed");
  need(same(m.validation_plan.transport_artifact,art)&&m.validation_plan.intake_sha256===input.reuse_adapter_pin.sha256,"Current child plan changed its original artifact");
  need(item.classification==="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE","Historical source classification must remain exact");
  const record={
   source:"sources/"+name.replaceAll(".","/")+".lean",object:"lib/"+name.replaceAll(".","/")+".olean",
   source_sha256:p.source.sha256,object_sha256:p.opaque_object_metadata.sha256,imports:clone(item.imports),endpoints:clone(item.endpoints),
   provenance:{
    kind:"INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH",source_commit:art.source_commit,master_sha256:art.execution_sha256,target_receipt_sha256:accepted.receipt_sha256,
    original_input_map_sha256:art.baseline_modules_sha256,classification:item.classification,
    definition_only:item.classification==="EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL",
    new_mathematical_credit_in_original_batch:item.new_mathematical_credit,original_source_binding:clone(item),
    native_run_id:art.native_run_id,source_tree:art.source_tree,native_context_sha256:art.native_context_sha256,
    native_source_binding:{base_commit:input.native_base_commit,packet_manifest_sha256:art.native_source_packet.manifest_sha256,bundle_sha256:art.native_source_packet.bundle_sha256,delta_sha256:art.native_source_packet.delta_sha256},
    publication_commit:art.publication_commit??null,native_source_commit_is_not_publication_identity:true
   }
  };
  profile.cohorts[cid]={
   module:name,admission:pin(p.accepted_root),source:pin(p.source),object:clone(p.opaque_object_metadata),
   master:pin(p.master),target_receipt:pin(p.original_target_pin),source_plan:pin(m.source_plan_pin),
   validation_plan:pin(m.validation_plan_pin),transport_artifact:art,
   original_native_context:clone(context),original_source_binding:clone(item),
   expected_complete_original_record:record,endpoints:clone(item.endpoints),public_types:clone(m.public_types),
   original_native_input:clone(contract),original_root:m.original_root,
   original_source_plan_base_commit:m.source_plan.base_commit,original_native_bundle_base_commit:input.native_base_commit,
   root_proof_acceptance_only:true,actual_original626:null
  };
 }
 for(const key of["source_commit","source_tree","native_run_id","native_context_sha256","execution_sha256","source_plan_sha256","sha256"]){
  need(profile.cohorts.upper.transport_artifact[key]!==profile.cohorts.seventh.transport_artifact[key],"Distinct original native identities required: "+key);
 }
 return profile;
}
