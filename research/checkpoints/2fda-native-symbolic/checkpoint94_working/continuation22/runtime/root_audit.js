function auditC22Narrow(){
 const pin=eval("("+load("rootTextPinsFastHelper")+")"),d=load("c22NarrowRuntimeDelta"),i=load("c22NarrowRuntimeIntake"),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pp=(a,b)=>["blob","sha256","bytes"].every(k=>a?.[k]===b?.[k]);
 const ck=(check,pass,detail={})=>{checks.push({check,pass:!!pass,...detail});if(!pass){store("c22RootNarrowChecks",checks);throw Error(check+" "+JSON.stringify(detail));}};
 function positions(s,q){const out=[];let p=0;while((p=s.indexOf(q,p))>=0){out.push(p);p+=q.length;}return out;}
 const spans=[];
 function block(s,n){const re=/^(?:def [A-Za-z_][A-Za-z_0-9]*\(|if __name__)/gm,marks=[...s.matchAll(re)];const k=marks.findIndex(x=>x[0]==="def "+n+"(");if(k<0)throw Error("Missing function "+n);return s.slice(marks[k].index,k+1<marks.length?marks[k+1].index-1:s.length);}
 let groups=0,occurrences=0;
 for(const role of ["controller","collector","bootstrap"]){
  const old=load("c22NarrowBaseline_"+role+"Body"),neu=load("c22NarrowCurrent_"+role+"Body"),f=d.files[role],ctx={role};
  ck("exact_baseline_code",pp(pin(old),f.baseline)&&pp(f.baseline,i.baseline.code[role]),ctx);
  ck("exact_current_code",pp(pin(neu),f.current)&&pp(f.current,i.current_code[role]),ctx);
  let x=old;
  for(const c of f.changes){const ps=positions(x,c.from);ck("exact_forward_occurrences",eq(ps,c.positions)&&ps.length===c.occurrences,{...ctx,name:c.name});x=x.split(c.from).join(c.to);ck("exact_changed_offsets",c.to_positions.every(p=>x.slice(p,p+c.to.length)===c.to)&&c.to_positions.length===c.occurrences,{...ctx,name:c.name});occurrences+=c.occurrences;groups++;}
  ck("complete_forward_reconstruction",x===neu,ctx);
  for(const c of [...f.changes].reverse()){for(const p of [...c.to_positions].reverse()){ck("exact_reverse_span",x.slice(p,p+c.to.length)===c.to,{...ctx,name:c.name,offset:p});x=x.slice(0,p)+c.from+x.slice(p+c.to.length);}}
  ck("complete_positional_reverse_reconstruction",x===old,ctx);
  for(const rec of d.unchanged_functions[role].unchanged_functions){const a=block(old,rec.name),b=block(neu,rec.name);ck("unchanged_function_exact",a===b&&pp(pin(a),rec.baseline)&&pp(pin(b),rec.current),{...ctx,name:rec.name});spans.push({role,name:rec.name,pins:pin(a)});}
 }
 ck("exact26_groups42_occurrences",groups===26&&occurrences===42&&d.total_groups===26&&d.total_occurrences===42);
 ck("exact24_unchanged_function_spans",spans.length===24&&d.unchanged_function_count===24);
 ck("exact_source_cut_binding",pp(i.source_selection,load("c22SourceCutPins"))&&pp(i.source_compact,load("c22CompactPins")));
 ck("exact_independent_selection_binding",pp(i.independent_selection_review,load("c22SourceIndependentReviewPins")));
 ck("exact_parent_scope",i.parent.commit==="234b38cd8a3c2d707cba85cb733349a698660aac"&&i.parent.root_tree==="bc6e5f096623b49c5bcbec9d039d29a9f408ecce");
 ck("fixed357_7_11",eq(i.scope,{accepted_pairs:357,input_files:714,raw_input_bytes:247258796,targets:7,endpoint_symbols:11,groups:{opening:{targets:4,prints:8},crop:{targets:3,prints:3}}}));
 ck("exact_registry_module_map",pp(i.accepted_registry,load("acceptedCap357RegistryPins"))&&pp(i.accepted_module_metadata,load("c22AcceptedModuleMapPins")));
 const layer=i.restoration.new_layer,lr=load("c22AppendLayerRootReview");
 ck("exact_complete_layer_seal",pp(layer.complete_root_review,load("c22AppendLayerRootReviewPins"))&&lr.status==="PASS_COMPLETE_SOURCE_DATA_AND_CALLER_API_REVIEW");
 ck("exact_layer_source_manifest",pp(layer.helper,lr.helper)&&pp(layer.manifest,lr.manifest));
 ck("layer_count_interface",eq(layer.final_contract,{accepted_pairs:357,added_pairs:12,members:714,member_bindings_length:714,raw_member_bytes:247258796,base_raw_member_bytes:231498533,added_raw_member_bytes:15760263,proof_invocations:0,accepted_proof_rebuilds:0}));
 ck("all14_restoration_stages",eq(i.restoration.ordered_pair_counts,[299,310,312,316,318,322,327,331,334,335,339,343,345,357])&&i.restoration.stage_count===14);
 const boot=load("c22NarrowCurrent_bootstrapBody"),oldboot=load("c22NarrowBaseline_bootstrapBody");
 const firstRestore=boot.indexOf('delta12_345_357_result=delta12_345_357_hydrator.hydrate('),restored=boot.indexOf('record.update(status="accepted_inputs_restored"'),runtime=boot.indexOf('record.update(status="runtime_ready"');
 ck("new_layer_before_restored_state",firstRestore>=0&&firstRestore<restored);
 ck("intermediate345_controls_bound",boot.includes('assert sha(controls/"accepted345_registry.json")=="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"'));
 ck("old345_layer_argument_exact",boot.includes('controls/"accepted343_registry.json",controls/"accepted345_registry.json"'));
 ck("old345_result_still345",boot.includes('delta2_343_345_result["new_registry_sha256"]=="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"'));
 ck("new_layer_sole_call",positions(boot,'delta12_345_357_hydrator.hydrate(').length===1);
 ck("caller_five_argument_API",boot.includes('controls/"accepted_delta12_345_357_manifest.json",\n            controls/"accepted345_registry.json",controls/"ACCEPTED_PAIR_REGISTRY.json",\n            host/"accepted_inputs",host/"delta12_345_357-hydration-receipt.json"'));
 ck("integer_members_and_binding_list",boot.includes('delta12_345_357_result["members"]==714 and len(delta12_345_357_result["member_bindings"])==714'));
 ck("same_disk_formula_current_raw_total",boot.includes("4*247258796+64*1024**2")&&oldboot.includes("4*231498533+64*1024**2"));
 ck("unchanged_strict_limits",eq(i.strict,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,min_free_bytes:67108864}));
 store("c22RootNarrowChecks",checks);store("c22RootNarrowUnchangedSpans",spans);
 return{check_count:checks.length,all_pass:checks.every(x=>x.pass),groups,occurrences,unchanged_spans:spans.length};
}
