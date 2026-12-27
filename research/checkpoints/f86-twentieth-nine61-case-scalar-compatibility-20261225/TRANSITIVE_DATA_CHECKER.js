function verifyNative61ScalarCompatibility(files,H){
 const records=[],j=p=>JSON.parse(files[p]),fp=p=>H.fingerprint(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b),js=x=>JSON.stringify(x,null,2)+"\n";
 function check(id,pass){records.push({id,pass:!!pass});}
 const recipe=j("DATA_INPUT_RECIPE.json");
 check("unique_recipe",new Set(recipe.paths).size===recipe.paths.length);
 for(const p of recipe.paths){const a=fp(p),e=recipe.bindings[p];check("whole_input:"+p,a.bytes===e.bytes&&a.sha256===e.sha256&&a.git_blob_sha1===e.git_blob_sha1);}
 const iface=j("UPSTREAM_SOURCE_INTERFACE.json"),d=j("METADATA_TRANSITIVE_DELTA.json"),old=j("prior_native61/PREPARATION_DATA_CHECKS.json"),c60=j("scalar60/CASE_SCALAR_SOURCE_COMPATIBILITY.json"),old60=j("scalar60/SCALAR_COMPATIBILITY_DATA_CHECKS.json");
 check("old197_retained_not_rerun",old.checks===197&&old.failed===0&&iface.native61.reexecuted===false&&d.old197_checks_reexecuted===false);
 check("old324_retained_not_rerun",old60.check_count===324&&old60.failed===0&&iface.native60_compatibility.reexecuted===false&&d.old324_562_checks_reexecuted===false);
 check("same_actual59",iface.current_accepted_pool===59&&c60.current_accepted_inputs===59);
 check("same_case_source_authorities",iface.current_Case.source_commit===c60.current_selected_pending_case.commit&&iface.current_Case.source_review===c60.current_selected_pending_case.source_review.commit&&iface.current_Case.root_source_authentication===c60.current_selected_pending_case.root_source_authentication.commit);
 check("source_only_no_Case_acceptance",iface.Case_object===null&&iface.Case_admission===null&&iface.current_Case.Case_native_admission===null&&iface.current_Case.Case_original_object===null);
 check("Twentieth_not_admitted",iface.Twentieth_object===null&&iface.Twentieth_admission===null);
 check("no_invented60_or61_manifest",iface.accepted60_manifest===null&&iface.accepted61_manifest===null);
 check("unchanged_transitive_scope",eq(iface.prospective_scope,{accepted_inputs:61,new_modules:1,endpoints:1,native_stages:3})&&eq(iface.prospective_graph,{nodes:62,project_edges:99,standard_edges:5}));
 check("six_operations_four_metadata_copies",d.groups.length===4&&d.operation_count===6);
 for(const g of d.groups){
  const a=files[g.historical_file],b=files[g.current_file],o=JSON.parse(a),n=JSON.parse(b);
  check("before_pin:"+g.current_file,fp(g.historical_file).sha256===g.before.sha256);
  check("after_pin:"+g.current_file,fp(g.current_file).sha256===g.after.sha256);
  for(const op of g.operations){const key=op.path.slice(1);check("additive_unique:"+g.current_file+":"+key,!Object.hasOwn(o,key)&&op.op==="add"&&op.before_present===false);o[key]=op.after;check("inverse_value:"+g.current_file+":"+key,eq(n[key],op.after));delete n[key];}
  check("whole_forward:"+g.current_file,js(o)===b);
  check("whole_inverse:"+g.current_file,js(n)===a);
 }
 const target=j("prior_native61/TARGETS.json").targets[0],ep=j("prior_native61/ENDPOINTS.json").endpoints[0],r=j("prior_native61/twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json"),rb=j("prior_native61/twentieth_nine_review/INDEPENDENT_BINDINGS.json"),root=j("prior_native61/twentieth_nine_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 check("exact8116_current_source",r.candidate.commit==="8116aece4109f227756450cec7b0d808813494a1"&&root.source.commit===r.candidate.commit&&rb.candidate.commit===r.candidate.commit);
 check("unchanged_source_body",fp("prior_native61/"+target.source_file).sha256===target.source_sha256&&r.source.sha256===target.source_sha256);
 check("unchanged_literal_audit_body",fp("prior_native61/"+target.audit_file).sha256===target.audit_sha256&&r.audit.sha256===target.audit_sha256);
 check("genuine_f32_bridge_unchanged",root.genuine_source_review.commit==="f32a8c779daa8cd2c304458f6d93b49abc874ce4"&&root.genuine_source_review.sha256===fp("prior_native61/twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json").sha256);
 check("full17_14_five_unchanged",r.original_binders===17&&r.original_premises===14&&r.original_conclusion_implications===5&&ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5);
 check("no_new_public_premises",r.additional_public_premises===0&&Array.isArray(r.new_public_premises)&&r.new_public_premises.length===0&&ep.additional_public_premises===0);
 check("whole_source_type_join",r.complete_source_type===root.complete_source_type&&r.complete_source_type===ep.literal_type);
 check("whole_audit_type_join",r.complete_literal_audit_type===root.complete_literal_audit_type&&r.complete_literal_audit_type===ep.audit_literal_type);
 check("source_only_distinct_schema",r.status==="PASS_UNCOMPILED"&&r.compiled===false&&r.native_acceptance===null&&root.source_only_uncompiled===true&&root.native_acceptance===false);
 const adm=j("prepared/TWENTIETH60_ADMISSION_BINDING.json"),dep=j("prepared/DEPENDENCY_ADMISSION_RESOLUTION.json"),status=j("prepared/PREPARATION_STATUS.json"),scope=j("prepared/PREPARATION_SCOPE.json");
 check("immediate_supplier_Twentieth_same",adm.required_source_commit===c60.unchanged_twentieth.source_commit&&adm.required_source.sha256===c60.unchanged_twentieth.source.sha256&&adm.required_audit.sha256===c60.unchanged_twentieth.audit.sha256);
 check("required_supplier_unresolved",adm.resolved===false&&adm.object===null&&adm.root_admission===null&&adm.actual_accepted_now===59&&adm.Case_supplier_also_pending===true);
 check("two_pending_admissions",dep.Case_admission===null&&dep.Twentieth_admission===null&&dep.current_accepted_input_count===59&&dep.required_accepted_input_count===61);
 check("original_source_authorities_kept",dep.genuine_alias_bridge==="f32a8c779daa8cd2c304458f6d93b49abc874ce4"&&dep.Root_source_authentication==="4f0bc50bf4868b288bab2eafc0c80e35334b5ea9");
 check("native61_disabled",status.enabled===false&&status.currently_genuine_accepted_inputs===59&&Object.values(status.unresolved).every(v=>v===null));
 check("original_source_scope_kept",scope.actual_accepted_inputs===59&&scope.native_provider_interface_complete===false&&scope.source_authority_interface_complete===true);
 const control=j("later_Case_controls/INDEPENDENT_CONTROL_REVIEW.json"),join=j("LATER_CASE_CONTROL_JOIN.json");
 check("later_genuine_Case_controls_whole",fp("later_Case_controls/INDEPENDENT_CONTROL_REVIEW.json").sha256===join.current_genuine_controls.sha256);
 check("later_Case_control_candidate",control.candidate.commit==="0d106300ef46d21ea0a2ca0413605beab671b2e2"&&control.candidate.commit===join.current_Case_gate);
 check("later_Case_control_status",control.status==="PASS_EIGHTEENTH_CASE_SCALAR_PROJECTION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&control.control_approval===true);
 check("control_is_not_admission",control.native_acceptance===null&&control.compiled===false&&join.native_admission===null&&join.actual_run===null&&join.object===null);
 check("old_ec7_null_control_label_preserved",c60.current_scalar_gate.current_independent_review===null);
 const raw=j("NATIVE61_ORIGINAL_GIT_CONTEXT.json");
 check("native61_raw_identity",raw.raw_commit.sha===iface.native61.commit&&raw.raw_commit.tree.sha===iface.native61.whole_tree);
 check("old4215_tree_identity",raw.actual_recursive_packet.sha===iface.native61.packet_tree&&!raw.actual_recursive_packet.truncated&&raw.actual_recursive_packet.tree.filter(x=>x.type==="blob").length===4215);
 const rows=new Map(raw.actual_recursive_packet.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const row of raw.selected_whole_readbacks){check("actual_old_leaf:"+row.path,rows.get(row.path)?.sha===row.git_blob_sha1&&rows.get(row.path)?.size===row.bytes&&row.pass===true);}
 const native=j("prior_native61/NATIVE_UNIT_BOUNDARY.json");
 check("native3921_descriptor_unchanged",native.bytes===3921&&native.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("no_source_code_schema_resource_mutation",d.original_native61_packet_modified===false&&d.source_controller_workflow_modified===false&&d.authority_schema_modified===false&&d.resources_modified===false);
 check("no_execution_or_acquisition",iface.new_native_executions===0&&iface.new_original_requests===0&&iface.ref_actions===0);
 return {schema:1,status:records.every(x=>x.pass)?"PASS_BLOCKED_NATIVE61_SCALAR_TRANSITIVE_COMPATIBILITY_DATA":"FAIL_BLOCKED_NATIVE61_SCALAR_TRANSITIVE_COMPATIBILITY_DATA",check_count:records.length,failed:records.filter(x=>!x.pass).length,records,current_accepted:59,required_future_accepted:61,Case_admission:null,Twentieth_admission:null,old197_324_562_suites_reexecuted:false,current_native_approval:false,original_requests:0,native_executions:0};
}