function auditC23Narrow(){
 const pin=eval("("+load("rootTextPinsFastHelper")+")"),d=load("c23NarrowRuntimeDelta"),i=load("c23NarrowRuntimeIntake"),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pp=(a,b)=>["blob","sha256","bytes"].every(k=>a?.[k]===b?.[k]);
 const ck=(check,pass,detail={})=>{checks.push({check,pass:!!pass,...detail});if(!pass){store("c23RootNarrowChecks",checks);throw Error(check+" "+JSON.stringify(detail));}};
 function positions(s,q){const out=[];let p=0;while((p=s.indexOf(q,p))>=0){out.push(p);p+=q.length;}return out;}
 const spans=[];
 function block(s,n){const re=/^(?:def [A-Za-z_][A-Za-z_0-9]*\(|if __name__)/gm,marks=[...s.matchAll(re)];const k=marks.findIndex(x=>x[0]==="def "+n+"(");if(k<0)throw Error("Missing function "+n);return s.slice(marks[k].index,k+1<marks.length?marks[k+1].index:s.length);}
 let groups=0,occurrences=0;
 for(const role of ["controller","collector","bootstrap"]){
  const old=load("c23NarrowBaseline_"+role+"Body"),neu=load("c23NarrowCurrent_"+role+"Body"),f=d.files[role],ctx={role};
  ck("exact_baseline_code",pp(pin(old),f.baseline)&&pp(f.baseline,i.files[role].baseline),ctx);
  ck("exact_current_code",pp(pin(neu),f.current)&&pp(f.current,i.files[role].current),ctx);
  let x=old;
  for(const c of f.changes){const ps=positions(x,c.from);ck("exact_forward_occurrences",eq(ps,c.positions)&&ps.length===c.occurrences,{...ctx,name:c.name});x=x.split(c.from).join(c.to);ck("exact_changed_offsets",c.to_positions.every(p=>x.slice(p,p+c.to.length)===c.to)&&c.to_positions.length===c.occurrences,{...ctx,name:c.name});occurrences+=c.occurrences;groups++;}
  ck("complete_forward_reconstruction",x===neu,ctx);
  for(const c of [...f.changes].reverse()){for(const p of [...c.to_positions].reverse()){ck("exact_reverse_span",x.slice(p,p+c.to.length)===c.to,{...ctx,name:c.name,offset:p});x=x.slice(0,p)+c.from+x.slice(p+c.to.length);}}
  ck("complete_positional_reverse_reconstruction",x===old,ctx);
  for(const rec of d.unchanged_functions[role].unchanged_functions){const a=block(old,rec.name),b=block(neu,rec.name);ck("unchanged_function_exact",a===b&&pp(pin(a),rec.baseline)&&pp(pin(b),rec.current),{...ctx,name:rec.name});spans.push({role,name:rec.name,pins:pin(a)});}
 }
 ck("exact26_groups42_occurrences",groups===26&&occurrences===42&&d.total_groups===26&&d.total_occurrences===42);
 ck("exact24_unchanged_function_spans",spans.length===24&&d.unchanged_function_count===24);

 ck("exact_source_cut_binding",pp(i.source_selection,load("c23SourceCutPins")));
 ck("exact_independent_selection_binding",pp(i.independent_selection_review,load("c23SourceIndependentReviewPins"))&&pp(i.root_selection_binding,load("c23RootFinalSourceDataReviewPins")));
 ck("exact_parent_scope",i.parent.commit==="6d58c5cbfa0938769f9c0f50c2cc77dae7928272"&&i.parent.root_tree==="ba2cf9c41f6e4715067bdda8db7b76af7da3037c");
 ck("fixed360_12_36",eq(i.scope,{accepted_pairs:360,input_files:720,raw_input_bytes:249570148,targets:12,prints:36,groups:{opening:[1,3],structural:[1,3],five_five:[10,30]}}));
 const cut=load("c23SourceCut");
 ck("exact_registry_module_map",pp(cut.accepted_registry,load("acceptedCap360RegistryPins"))&&pp(cut.accepted_module_metadata,load("c23AcceptedModuleMapPins")));
 const layer=i.new_layer,lr=load("c23AppendLayerRootReview");
 ck("external_complete_layer_seal",lr.status==="PASS_COMPLETE_INDEPENDENT_SOURCE_AND_ORIGINAL_DATA_REVIEW_HYDRATION_PENDING"&&lr.all_checks_pass&&lr.total_checks===381&&lr.activation===false);
 ck("exact_layer_source_manifest",pp(layer.helper,lr.helper)&&pp(layer.manifest,lr.manifest)&&pp(layer.intake,lr.intake)&&pp(layer.source_delta,lr.delta));
 ck("layer_count_interface",eq(layer.final_contract,{accepted_pairs:360,added_pairs:3,members:720,member_bindings_length:720,raw_member_bytes:249570148,base_raw_member_bytes:247258796,added_raw_member_bytes:2311352,proof_invocations:0,accepted_proof_rebuilds:0}));
 ck("all15_restoration_stages",eq(d.restoration_layers,[299,310,312,316,318,322,327,331,334,335,339,343,345,357,360])&&i.restoration_call_order.length===15&&i.original14_helper_implementations_unchanged);
 const boot=load("c23NarrowCurrent_bootstrapBody"),oldboot=load("c23NarrowBaseline_bootstrapBody");
 const at=boot.indexOf('delta3_357_360_result=delta3_357_360_hydrator.hydrate('),restored=boot.indexOf('record.update(status="accepted_inputs_restored"'),runtime=boot.indexOf('utility=import_pinned("continuation23_unchanged_strict_utility"');
 ck("new_layer_before_restored_state_and_runtime",at>=0&&at<restored&&restored<runtime);
 ck("intermediate357_controls_bound",boot.includes('assert sha(controls/"accepted357_registry.json")=="ac91c0555aafb6ef0924de4d15316685f3d83de02a140c39871d30faf91e82b9"'));
 ck("old357_layer_argument_exact",boot.includes('controls/"accepted345_registry.json",controls/"accepted357_registry.json"'));
 ck("old357_result_still357",boot.includes('delta12_345_357_result["new_registry_sha256"]=="ac91c0555aafb6ef0924de4d15316685f3d83de02a140c39871d30faf91e82b9"'));
 ck("new_layer_sole_call",positions(boot,'delta3_357_360_hydrator.hydrate(').length===1);
 ck("caller_five_argument_API",boot.includes('controls/"accepted_delta3_357_360_manifest.json",\n            controls/"accepted357_registry.json",controls/"ACCEPTED_PAIR_REGISTRY.json",\n            host/"accepted_inputs",host/"delta3_357_360-hydration-receipt.json"'));
 ck("integer_members_and_binding_list",boot.includes('delta3_357_360_result["members"]==720 and len(delta3_357_360_result["member_bindings"])==720'));
 ck("same_disk_formula_current_raw_total",boot.includes("4*249570148+64*1024**2")&&oldboot.includes("4*247258796+64*1024**2"));
 ck("unchanged_strict_limits",eq(cut.strict_limits_unchanged,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,min_free_output_bytes:67108864}));
 const actualCalls=[...boot.matchAll(/^        ([a-z0-9_]+)=([a-z0-9_]+)\.hydrate\(/gm)].map(m=>({result:m[1],hydrator:m[2]}));
 ck("all15_actual_call_order",eq(actualCalls,i.restoration_call_order));
 ck("external_author_review_qualification",layer.independent_implementation_review_status==="PENDING_ROOT_REVIEW_SEPARATE"&&load("c23AppendLayerRootReviewPins").blob==="757c41f36fe21e89693b3c1de1e1901766399439");
 store("c23RootNarrowChecks",checks);store("c23RootNarrowUnchangedSpans",spans);
 return{check_count:checks.length,all_pass:checks.every(x=>x.pass),groups,occurrences,unchanged_spans:spans.length};
}
