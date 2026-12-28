function deriveUpperTailNative01(input,texts){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource"));
 const J=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
 const read=p=>{const s=texts[p.git_blob];if(typeof s!=="string"||G.textPin(s).git_blob!==p.git_blob)throw Error("input identity "+p.git_blob);return s;};
 const parse=p=>JSON.parse(read(p)), C=parse(input.config), A=parse(C.admission), D=parse(C.source_descriptor), R=parse(C.required105), F=parse(input.freeze), S=parse(input.staging);
 const oldOuter=parse(C.baseline.controls.outer),oldHelper=parse(input.old_helper_contract),oldCall=parse(input.old_call_contract),oldSource=parse(input.old_source_contract),oldRuntime=parse(C.baseline.runtime);
 const files={},textInverses={},jsonInverses={};
 const put=(name,value)=>{const text=typeof value==="string"?value:J(value);files[name]={text,pin:G.textPin(text)};return files[name].pin;};
 const replace=(name,original,changes)=>{
   let current=original;const groups=[];
   for(const [label,before,after] of changes){
     if(before===after||!before)throw Error("invalid replacement "+label);
     const positions=[];let k=0;while((k=current.indexOf(before,k))>=0){positions.push(k);k+=before.length;}
     if(!positions.length)throw Error("missing replacement "+label);
     const next=current.split(before).join(after);
     groups.push({name:label,before,after,occurrences:positions.length,before_offsets_utf16:positions,after_offsets_utf16:positions.map((p,i)=>p+i*(after.length-before.length)),before_source:G.textPin(current),after_source:G.textPin(next)});
     current=next;
   }
   let reverse=current;for(const g of [...groups].reverse()){const p=g.after_offsets_utf16;for(let i=p.length-1;i>=0;i--){if(reverse.slice(p[i],p[i]+g.after.length)!==g.after)throw Error("inverse range "+name);reverse=reverse.slice(0,p[i])+g.before+reverse.slice(p[i]+g.after.length);}}
   if(reverse!==original)throw Error("whole inverse "+name);
   textInverses[name]={before:G.textPin(original),after:G.textPin(current),group_count:groups.length,region_count:groups.reduce((n,g)=>n+g.occurrences,0),coordinate_system:"UTF16 zero-based half-open; each group offsets refer to its own sequential source",groups,whole_forward_equal:true,whole_reverse_equal:true};
   put(name,current);return current;
 };
 const jsonDelta=(name,original,current)=>{
   const a=JSON.parse(original),b=JSON.parse(current),keys=[...new Set([...Object.keys(a),...Object.keys(b)])];
   const groups=keys.filter(k=>JSON.stringify(a[k])!==JSON.stringify(b[k])).map(k=>({path:[k],before_present:Object.hasOwn(a,k),after_present:Object.hasOwn(b,k),...(Object.hasOwn(a,k)?{before:a[k]}:{}),...(Object.hasOwn(b,k)?{after:b[k]}:{})}));
   const apply=(x,forward)=>{const y=copy(x);for(const g of groups){const p=forward?"after":"before";if(g[p+"_present"])y[g.path[0]]=copy(g[p]);else delete y[g.path[0]];}return Object.fromEntries((forward?Object.keys(b):Object.keys(a)).map(k=>[k,y[k]]));};
   if(J(apply(a,true))!==current||J(apply(b,false))!==original)throw Error("JSON byte inverse "+name);
   jsonInverses[name]={before:G.textPin(original),after:G.textPin(current),before_key_order:Object.keys(a),after_key_order:Object.keys(b),groups,whole_forward_equal:true,whole_reverse_equal:true};
 };
 const mapPath=x=>x.split(C.baseline.ci_directory).join(C.ci_directory);
 const wrapper=replace("wrapper",read(C.baseline.controls.wrapper),[
  ["display_identity","Native invocation for PhaseNineSeventh and two endpoints","Native invocation for "+C.display_name+" and two endpoints"],
  ["target_module","P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile",A.scope.module],
  ["wrapper_schema","e8-hosted-native-fixed-carry625-phase-nine-seventh-wrapper-plan-v1",C.wrapper_schema]
 ]);
 const helper=copy(oldHelper);
 helper.schema="p196.e8.upper-tail-ten-sixth625-native01.current-helper-consumption.v1";
 helper.actual_source_preparation={producer:A.original_collection.producer,run:A.original_collection.run,job:A.original_collection.job,source_phase:A.actual_source_phase,source_admission:C.admission};
 helper.actual_source_admission=C.admission;
 helper.binding_correction=C.binding_correction;
 helper.executed_native_baseline=C.baseline;
 put("helper_contract",helper);jsonDelta("helper_contract",read(input.old_helper_contract),files.helper_contract.text);
 const source=copy(oldSource);
 source.schema="p196.e8.upper-tail-ten-sixth625-native01.source-contract.v1";
 source.actual_admission=C.admission;
 source.source_tuple={source:A.source,plan:A.actual_plan,freeze:A.actual_freeze,LOCAL_commit:A.local_source.commit,LOCAL_tree:A.local_source.tree,opaque_bundle:{...A.opaque_bundle,opaque_body_read:false,origin_path:A.opaque_bundle.path}};
 source.target_order=[A.scope.module];
 source.complete_source_api=C.source_api;source.complete_dependencies=C.source_dependencies;source.source_genuine=C.source_genuine;
 source.public_types=copy(D.targets[0].intended_types);source.complete_required105=C.required105;
 source.frozen_source_support_writes=copy(S.writes);
 source.current_source_staging={staging:A.actual_staging,changes:A.actual_changed_files,validation:A.actual_maintenance,source_phase:A.actual_source_phase,commit_record:A.actual_source_commit_record};
 source.original_source_custody={publication:A.original_collection.actual_receipt,guard:A.original_collection.effective_guard,graft:copy(A.complete_original_graft),originals:A.original_collection.originals,original_status:"CONSUMED_FOREVER",collector_run:A.original_collection.collector_run,collector_job:A.original_collection.collector_job,collector_ownlog:"CONSUMED_FOREVER",producer_ownlog:"CONSUMED_FOREVER"};
 source.source_dependency_history_qualification="The source API is source-only history. The current required105 document derives a dependency-first order from the one exact admitted Sixth625 map; all105 complete record values remain exact. No Seventh, Fifth, map union, accepted recompilation, or accepted replay is selected.";
 put("source_contract",source);jsonDelta("source_contract",read(input.old_source_contract),files.source_contract.text);
 const outer=copy(oldOuter);
 outer.branch=C.branch;outer.workflow_path=C.workflow;outer.schema=C.wrapper_schema;outer.cohort_id=C.cohort_id;
 for(const h of Object.values(outer.helpers))h.path=mapPath(h.path);
 outer.wrapper={path:C.ci_directory+"/run_native.py",sha256:files.wrapper.pin.sha256,bytes:files.wrapper.pin.bytes};
 Object.assign(outer.proof,{source_commit:A.local_source.commit,source_tree:A.local_source.tree,plan_path:F.source_plan.path,plan_sha256:A.actual_plan.sha256,plan_bytes:A.actual_plan.bytes,source_bundle:{path:C.ci_directory+"/assets/"+F.bundle.path,sha256:A.opaque_bundle.sha256,bytes:A.opaque_bundle.bytes},target_order:[A.scope.module],target_count:1,endpoint_count:2,endpoint_counts:[2]});
 outer.scope={
  P196_verdict:"UNDECIDED",source_only_until_actual_native_gates:true,new_targets_verified:0,new_gate_invoked:false,new_mathematical_acceptance:false,
  accepted_input_kind:A.accepted_input.kind,accepted_input_pairs:625,
  accepted_sources_recompiled:false,accepted_objects_replayed:false,other_distinct_input_maps_not_merged:true,
  all625_input_records_preserved:true,accepted_Tail_Carry_and_Sixth_are_input_only:true,
  actual_input_root_acceptance:A.accepted_input.root,actual_input_contract:copy(oldOuter.accepted_input),
  actual_input_map:A.accepted_input.map,actual_input_intake:A.accepted_input.receipt,actual_input_plan:A.accepted_input.plan,
  actual_input_pack_receipt:oldOuter.scope.actual_input_pack_receipt,actual_input_parts_manifest:oldOuter.scope.actual_input_parts_manifest,
  current_input_validator:C.selected_validator,mandatory_adjacent_historical_validators:C.mandatory_histories,matching_transport:C.matching_transport,
  current_input_helper_control_review:oldOuter.scope.current_input_helper_control_review,current_input_helper_consumption_contract:files.helper_contract.pin,
  target_order:[A.scope.module],target_count:1,endpoint_count:2,endpoint_counts:[2],
  mathematical_sources:copy(D.targets),source_options:D.targets.map(t=>({module:t.module,options:t.options})),
  source_interface:C.source_api,source_packet:C.source_packet,source_dependencies:C.source_dependencies,source_review:C.source_genuine,
  accepted_dependency_count:105,logical_count_including_target:106,required105:C.required105,
  required_project_dependency_names:copy(R.ordered_required_modules),pending_external_source_dependencies:[],same_cohort_edges:[],
  actual_source_admission:C.admission,actual_source_freeze:A.actual_freeze,actual_source_staging:A.actual_staging,actual_source_changes:A.actual_changed_files,
  actual_source_commit_record:A.actual_source_commit_record,actual_source_validation:A.actual_maintenance,
  complete_source_contract:files.source_contract.pin,original_source_custody:copy(source.original_source_custody),
  executed_native_baseline:copy(C.baseline),binding_correction:C.binding_correction,
  current_native_run:null,current_native_result:null,activation_owner:"ROOT"
 };
 put("outer",outer);jsonDelta("outer",read(C.baseline.controls.outer),files.outer.text);
 const workflow=replace("workflow",read(C.baseline.controls.workflow),[
  ["branch_workflow_artifact_and_workroot_identity","e8-hosted-phase-nine-seventh-carry625-01","e8-hosted-upper-tail-ten-sixth625-01"],
  ["control_directory",C.baseline.ci_directory,C.ci_directory],
  ["source_bundle_filename","phase_nine_seventh_carry625_source.bundle",F.bundle.path],
  ["display_identity","PhaseNineSeventh",C.display_name],
  ["outer_digest",C.baseline.controls.outer.sha256,files.outer.pin.sha256],
  ["wrapper_digest",C.baseline.controls.wrapper.sha256,files.wrapper.pin.sha256],
  ["wrapper_byte_guard","plan['wrapper']['bytes']=="+C.baseline.controls.wrapper.bytes,"plan['wrapper']['bytes']=="+files.wrapper.pin.bytes]
 ]);
 const call=copy(oldCall);call.schema="p196.e8.upper-tail-ten-sixth625-native01.call-contract.v1";
 call.branch=C.branch;call.workflow=C.workflow;call.wrapper={path:outer.wrapper.path,...files.wrapper.pin};call.outer_plan={path:C.ci_directory+"/wrapper_plan.json",...files.outer.pin};
 call.source_access.LOCAL_commit=A.local_source.commit;call.source_access.LOCAL_tree=A.local_source.tree;
 call.original_state={source01_producer_archives:"CONSUMED_FOREVER",source01_producer_log:"CONSUMED_FOREVER",source01_collector_log:"CONSUMED_FOREVER",effective_guard:A.original_collection.effective_guard,historical_native_baseline_custody:"ROOT_EXCLUSIVE_SEPARATE_CUSTODY_NOT_REASSERTED",new_native01_log:null,new_native01_archives:null};
 call.actual_source_admission=C.admission;call.executed_native_baseline=C.baseline;
 put("call_contract",call);jsonDelta("call_contract",read(input.old_call_contract),files.call_contract.text);
 const runtime=copy(oldRuntime);
 runtime.schema="p196.e8.upper-tail-ten-sixth625-native01.runtime-checkout.v1";runtime.status="PINNED_CURRENT_CONSUMERS_PENDING_FRESH_CANDIDATE_READBACK";
 runtime.parent=C.fixed_parent.commit;runtime.parent_tree=C.fixed_parent.tree;runtime.workflow=files.workflow.pin;runtime.outer=files.outer.pin;
 runtime.entries=oldRuntime.entries.map(x=>{
  const y=copy(x);y.path=mapPath(y.path);
  if(x.role==="workflow"){y.path=C.workflow;y.pin=files.workflow.pin;}
  if(x.role==="wrapper")y.pin=files.wrapper.pin;
  if(x.role==="outer")y.pin=files.outer.pin;
  if(x.kind==="ordinary_frozen_receipt_fresh_alias"){y.pin=A.actual_freeze;y.origin_path=A.complete_original_graft.prefix+"/original_output/freeze/FREEZE_RECEIPT.json";y.producer="ACTUAL_UPPERTAIL_SOURCE01_ROOT_ADMITTED";}
  if(x.kind==="existing_opaque_bundle_fresh_alias"){y.pin={git_blob:A.opaque_bundle.git_blob,sha256:A.opaque_bundle.sha256,bytes:A.opaque_bundle.bytes};y.path=C.ci_directory+"/assets/"+F.bundle.path;y.origin_path=A.opaque_bundle.path;y.producer="ACTUAL_UPPERTAIL_SOURCE01_ROOT_ADMITTED";}
  return y;
 });
 runtime.exact_original_source_graft=copy(A.complete_original_graft);
 runtime.canonical_existing_binding_count=oldRuntime.canonical_existing_binding_count;
 runtime.canonical_existing_nodes={qualification:"Prior immutable node observations remain in baseline runtime inventory. Current physical leaf and complete overlay verification is separately required.",baseline:C.baseline.runtime};
 runtime.frozen_source_consumers={LOCAL_commit:A.local_source.commit,LOCAL_tree:A.local_source.tree,access:"EXACT_PINNED_BUNDLE_ONLY",plan_path:F.source_plan.path,plan:A.actual_plan,current_validator:C.selected_validator,mandatory_histories:C.mandatory_histories,staging:A.actual_staging,complete_staged_writes:copy(S.writes),changed_files:A.actual_changed_files,source_graft_audit:A.complete_original_graft.audit,actual_source_root:C.admission,source_plan_and_originals_unchanged:true,controller_checks_preserved:true};
 put("runtime",runtime);jsonDelta("runtime",read(C.baseline.runtime),files.runtime.text);
 put("inverse",{schema:"p196.e8.upper-tail-ten-sixth625-native01.exact-derivation-inverse.v1",status:"COMPLETE_FORWARD_AND_REVERSE_BYTE_EQUALITY",input,executed_baseline:C.baseline,source_changes:0,helper_algorithm_changes:0,limits_changed:false,text:textInverses,json:jsonInverses});
 return {files,text_groups:Object.fromEntries(Object.entries(textInverses).map(([k,v])=>[k,{groups:v.group_count,regions:v.region_count}])),json_groups:Object.fromEntries(Object.entries(jsonInverses).map(([k,v])=>[k,v.groups.length]))};
}
