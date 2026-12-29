function deriveQ14Native03Metadata(I,O,G){
 const C=I.configuration,N=C.names,S=C.actual_source,old=I.baseline,F=JSON.parse(I.freezeText);
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",pin=t=>G.textPin(t),need=(v,m)=>{if(!v)throw Error(m);};
 const sourceContract=clone(old.source_contract);
 Object.assign(sourceContract,{schema:"p196.e8.fourteen-boundary-carry625-native03.source-contract.v1",status:"ONE_SOURCE04_TWO_EXPLICIT_INLET_ENDPOINTS_ACTUAL_PREPARE04_FROZEN_UNCOMPILED",
 actual_admission:S.admission,source_tuple:{source:S.source,plan:S.plan,freeze:S.freeze,LOCAL_commit:F.source_commit,LOCAL_tree:F.source_tree,LOCAL_parent:F.parent_commit,bundle_prerequisite:F.bundle_base,opaque_bundle:{...S.bundle,opaque_body_read:false,origin_path:S.bundle_origin}},
 complete_source_api:S.api,complete_dependencies:S.dependencies,source_genuine:S.peer,public_types:O.type_bindings,complete_required105:C.required,
 frozen_source_support_writes:clone(I.staging.writes),current_source_staging:{staging:S.staging,changes:S.changed,validation:S.validation},
 original_source_custody:{publication:S.publication,guard:S.guard,graft:S.graft,originals:S.original_ids,original_status:"CONSUMED_FOREVER",collector_run:S.collector.run,collector_job:S.collector.job,collector_ownlog:S.collector_log_status,producer_ownlog:S.producer_log_status},
 source_dependency_history_qualification:O.orderQualification,inventory_order_qualification:O.orderQualification,source_number:4,preparation_number:4,native_number:3});
 const sourceContractText=j(sourceContract),sourceContractPin=pin(sourceContractText);
 const call=clone(old.call_contract);
 Object.assign(call,{schema:"p196.e8.fourteen-boundary-carry625-native03.call-contract.v1",status:"FIRST_Q14_NATIVE03_INVOCATION_NOT_YET_RUN",branch:N.branch,workflow:N.workflow,
 wrapper:{path:N.ci+"/run_native.py",...C.controls.wrapper},outer_plan:{path:N.ci+"/wrapper_plan.json",...O.pins.outer},native_number:3,fixed_author_parent:clone(N.parent),selected_executed_baseline:clone(C.executed_baseline)});
 call.source_access={LOCAL_commit:F.source_commit,LOCAL_tree:F.source_tree,allowed_runtime_source_transport:"Exact locally restored bundle only",remote_source_GET_permitted:false,opaque_author_read_permitted:false};
 call.original_state={source04_preparer_archives:"CONSUMED_FOREVER",source04_preparer_log:S.producer_log_status,source04_collector_log:S.collector_log_status,executed_baseline_q14_native02:"RESTORE_PASSED_STRICT_COMPILE_OOM_ZERO_ACCEPTANCE",native02_originals_and_logs:"CONSUMED_FOREVER",native02_failure_admission:C.executed_baseline.failure_admission,new_q14_native03_log:null,new_q14_native03_archives:null};
 call.parent_refresh_qualification={historical_native02:old.call_contract.parent_refresh_qualification,current_parent:N.parent,description:"Current native03 derives from the actually executed native02 candidate; historical refresh and failure remain unchanged evidence."};
 const callText=j(call),callPin=pin(callText);
 const runtime=clone(old.runtime),inherited=new Map(I.inherited.entries.map(e=>[e.path,e]));
 Object.assign(runtime,{schema:"p196.e8.fourteen-boundary-carry625-native03.runtime-bindings.v1",status:"EXACT_NATIVE03_CONSUMERS_WITH_COMPLETE_FIXED_PARENT_BINDING_PENDING_CANDIDATE",parent:N.parent.commit,parent_tree:N.parent.tree,workflow:{path:N.workflow,...O.pins.workflow},outer:{path:N.ci+"/wrapper_plan.json",...O.pins.outer},canonical_existing_nodes:clone(I.inherited.canonical_nodes),exact_original_source_graft:clone(S.graft)});
 const oldCI="research/ci/e8_fourteen_seventh_boundary_carry625_native02_v1";
 runtime.entries=runtime.entries.map(e=>{
 const n=clone(e);
 if(e.role==="workflow"){n.path=N.workflow;n.pin=O.pins.workflow;}
 else if(e.path.startsWith(oldCI+"/")){
  n.path=e.path.replace(oldCI,N.ci);
  if(e.path.endsWith("/wrapper_plan.json"))n.pin=O.pins.outer;else if(e.path.endsWith("/FREEZE_RECEIPT.json"))n.pin=S.freeze;else if(e.path.endsWith(".bundle"))n.pin=S.bundle;
  delete n.canonical_leaf;delete n.canonical_chain;n.producer="CURRENT_CANDIDATE";
  if(n.origin_path){const a=O.aliases.find(x=>x.path===n.path);need(a,"actual alias origin");n.origin_path=a.origin_path;n.authority=S.admission;n.origin_publication=S.publication;n.origin_graft=S.graft.tree;n.source_root=S.admission;}
 }else{const b=inherited.get(e.path);need(b,"inherited "+e.path);n.producer=N.parent.label;n.canonical_leaf=clone(b.canonical_leaf);n.canonical_chain=clone(b.canonical_chain);}
 return n;});
 runtime.frozen_source_consumers={LOCAL_commit:F.source_commit,LOCAL_tree:F.source_tree,LOCAL_parent:F.parent_commit,bundle_prerequisite:F.bundle_base,access:"LOCAL_AND_OPAQUE_IDENTITIES_METADATA_ONLY_NO_REMOTE_GET",plan_path:F.source_plan.path,plan:S.plan,current_validator:C.family.current,mandatory_histories:[C.family.mandatory_c6b,C.family.mandatory_c458],staging:S.staging,complete_staged_writes:clone(I.staging.writes),changed_files:S.changed,source_graft_audit:S.graft.audit,actual_source_root:S.admission,source_plan_and_originals_unchanged:true,controller_checks_preserved:true,required105_serialized_order_preserved:true,required105_order_is_alphabetical:false,required105_order_is_topological:true,required105_historical_target_qualification:O.orderQualification};
 runtime.current_candidate_physical_readback=null;
 runtime.current_source_bundle_alias_origin_verified_from_complete_original_graft={audit:S.graft.audit,tree:S.graft.tree,path:S.graft.path,bundle:S.bundle,freeze:S.freeze};
 runtime.parent_refresh_qualification={historical:old.runtime.parent_refresh_qualification,current:N.parent,explicit_incoming_graft:S.graft};
 const runtimeText=j(runtime),runtimePin=pin(runtimeText);
 const api=clone(old.api);
 Object.assign(api,{schema:"p196.e8.fourteen-boundary-carry625-native03.complete-api.v1",status:"COMPLETE_RUNTIME_INTERFACES_EXACT_EXECUTED_NATIVE02_DERIVATIVE_SOURCE04_UNCOMPILED",fixed_parent:clone(N.parent),executed_baseline:clone(C.executed_baseline),
 current:{...clone(old.api.current),outer_plan:O.pins.outer,workflow:O.pins.workflow},first_attempt_contract:callPin,source_contract:sourceContractPin,complete_source_API:S.api,complete_public_types:O.type_bindings,current_required_dependency_closure:C.required,historical_source_dependencies:S.dependencies,runtime_consumer_bindings:runtimePin,direct_source_aliases:O.aliases,original_source_audit_reused:S.graft.audit,current_source_number:4,current_preparation_number:4,current_native_number:3,current_source_review:S.peer,current_source_freeze_admission:S.admission});
 api.function_API=clone(old.api.function_API);
 for(const group of api.function_API.groups){group.baseline_source=clone(C.controls[group.file]);group.current_source=clone(group.baseline_source);for(const d of group.definitions){d.baseline=clone(d.current);d.whole_bytes_unchanged=true;d.header_unchanged=true;}}
 api.workflow_python_blocks={baseline:clone(old.api.workflow_python_blocks.current),current:old.api.workflow_python_blocks.current.map(b=>{let t=b.text;for(const g of O.workflowGroups)t=t.split(g.before).join(g.after);const start=O.workflow.indexOf(t);need(start>=0&&O.workflow.indexOf(t,start+1)<0,"workflow block");return{start_utf16:start,end_utf16:start+t.length,text:t,pin:pin(t)};}),span_convention:"Full exact Python heredoc block; no Python execution by author.",changes:"Only native03 path/identifier and outer-digest substitutions; positioned complete forward/reverse control inverse supplied."};
 api.historical_source_obligation_resolution="SOURCE04 source peer and actual preparation04 admission are selected. Both explicit inlet hypotheses and complete public types are unchanged.";
 api.inherited_function_span_grouping="All 72 current declarations, including nested definitions, are byte-identical to the actually executed q14 native02 baseline.";
 api.control_derivation={baseline:C.executed_baseline,wrapper_byte_exact:true,packer_byte_exact:true,restore_byte_exact:true,assembler_byte_exact:true,diagnostic_byte_exact:true,workflow_fixed_text_groups:O.workflowGroups.length,outer_scope_and_actual_source_bindings_only:true};
 api.log_custody={source_preparation:S.producer_log_status,source_collector:S.collector_log_status,native02:"CONSUMED_FOREVER",native03:null};
 api.parent_refresh_qualification={historical:old.api.parent_refresh_qualification,current:N.parent,description:"Native02 refresh is retained only as historical provenance. Current controls select native03 and the admitted SOURCE04 freeze."};
 const apiText=j(api),apiPin=pin(apiText);
 return{sourceContract:sourceContractText,callContract:callText,runtime:runtimeText,api:apiText,pins:{sourceContract:sourceContractPin,callContract:callPin,runtime:runtimePin,api:apiPin}};
}