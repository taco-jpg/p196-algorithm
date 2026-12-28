function buildProfilePilotPrograms(){
 const hash=eval("("+load("p196_hash_utf8_function")+")"),gh=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")");
 const input=load("profile_pilot:BASELINE_PROGRAM_INPUT"), C=load("profile_pilot:CONFIG"), B=input.config, order=load("profile_pilot:ORDER"), targets=load("profile_pilot:TARGETS"), inv=load("profile_pilot:SOURCE_INVENTORY_PUBLIC_PIN"), oldInv=input.inventory.pin;
 const context=load("profile_pilot:SELECTED424_pin"), prior=load("next33:RUNTIME").context, group=load("next33:COPY_GROUP");
 const status="BOUND_EXACT_GENERIC_SEVENTEEN_ONE_PROFILE_SOURCE02_PILOT_CALLER", oldStatus="BOUND_EXACT_REMAINING33_GENERIC_NINTH_TAIL_SOURCE03_CALLER";
 const orderSha=load("profile_pilot:ORDER_HASH"), oldOrderSha=input.order_sha256;
 const paths={selected_hosted_helper:"copy_selected_hosted_dual2.py",selected_adjacent_helper:"copy_selected_hosted_adjacent.py",publication_helper:"accepted_object_publication_profile_pilot_envelope.py",publication_preflight:"publication_preflight.py",report:"make_report.py",publisher:"publish_report.py",wrapper:"restore_accepted424.py",gate:"gate.py"}, programs={};
 function start(role){
  const baseline=input.programs[role].current;let text=baseline.text,edits=[];
  function replace(oldValue,newValue,label,expected=1){let count=0,at=0;while((at=text.indexOf(oldValue,at))>=0){count++;at+=oldValue.length;}if(count!==expected)throw Error(role+" "+label+" count "+count+" expected "+expected);let next=0;for(let i=0;i<count;i++){let index=text.indexOf(oldValue,next);edits.push({index,old:oldValue,new:newValue,label});text=text.slice(0,index)+newValue+text.slice(index+oldValue.length);next=index+newValue.length;}}
  function finish(){const pin={blob:gh(text),...hash(text),path:C.package+"/"+paths[role]};let inverse=text;for(const e of [...edits].reverse()){if(inverse.slice(e.index,e.index+e.new.length)!==e.new)throw Error(role+" inverse mismatch");inverse=inverse.slice(0,e.index)+e.old+inverse.slice(e.index+e.new.length);}if(inverse!==baseline.text)throw Error(role+" inverse not complete");const delta={schema:"p196.exact-text-forward-inverse-delta.v1",name:"GENERIC_SEVENTEEN_PROFILE_PILOT_"+role.toUpperCase(),baseline:baseline.pin,current:pin,index_unit:"UTF-16 code units; each edit index is relative to the sequential forward state",edits,forward_exact:true,inverse_exact:true};programs[role]={baseline,current:{pin,text},delta:{body:delta}};return pin;}
  return {replace,finish,get:()=>text};
 }
 let a=start("selected_hosted_helper");a.replace(B.copy_operation_id,C.copy_operation_id,"fresh_dual_operation");a.finish();
 a=start("selected_adjacent_helper");a.replace(B.adjacent_copy_operation_id,C.adjacent_copy_operation_id,"fresh_adjacent_operation");a.replace(B.guard,C.guard,"fresh_adjacent_guard");a.finish();
 a=start("publication_helper");
 a.replace(oldStatus,status,"current_envelope_status");a.replace(B.guard,C.guard,"current_envelope_guard");a.replace(oldInv.blob,inv.blob,"current_exact_inventory");
 a.replace("len(order) == 33 and len(set(order)) == 33","len(order) == 1 and len(set(order)) == 1","exact_one_selection");
 a.replace(oldOrderSha,orderSha,"exact_one_order_digest");
 a.replace('value["endpoint_audit_count"] == 52, "Remaining33 selection envelope mismatch"','value["endpoint_audit_count"] == 2, "Profile pilot selection envelope mismatch"',"exact_two_envelope_audits");
 a.replace('for n in selections) == 52','for n in selections) == 2',"exact_two_caller_audits");
 a.replace("externally bound remaining33 order","externally bound single-profile pilot order","selection_scope");
 a.replace('"selected_count": 33','"selected_count": 1',"published_selection_count");a.finish();
 a=start("publication_preflight");a.replace(oldStatus,status,"current_envelope_status");a.replace(B.guard,C.guard,"fresh_guard");a.replace(oldInv.blob,inv.blob,"exact_inventory");a.replace("len(order) == len(set(order)) == 33","len(order) == len(set(order)) == 1","exact_one_selection");a.replace(oldOrderSha,orderSha,"exact_one_order_digest");a.replace('envelope["endpoint_audit_count"] == 52','envelope["endpoint_audit_count"] == 2',"exact_two_audits");a.replace("accepted_object_publication33_envelope.py",paths.publication_helper,"exact_current_helper_path");a.finish();
 a=start("report");a.replace(B.package,C.package,"current_package");a.replace(B.output_prefix,C.output_prefix,"current_output_and_report",2);a.replace(oldStatus,status,"current_envelope_status");a.replace(B.guard,C.guard,"fresh_guard");a.replace("len(pins['target_order']) == 33","len(pins['target_order']) == 1","exact_one_target");a.replace("envelope['endpoint_audit_count'] == 52","envelope['endpoint_audit_count'] == 2","exact_two_envelope_audits");a.replace("for name in pins['target_order']) == 52","for name in pins['target_order']) == 2","exact_two_caller_audits");a.replace("accepted421-mixed-recovery.json","accepted424-mixed-recovery.json","current_restoration_metadata");a.replace(input.programs.publication_helper.current.pin.sha256,programs.publication_helper.current.pin.sha256,"exact_current_helper_hash");a.finish();
 a=start("publisher");a.replace(B.branch,C.branch,"exact_fresh_branch");a.replace(B.report_prefix,C.report_prefix,"exact_new_report_prefix");a.replace("Record actual Query22 remaining33 generic NinthTail source03 verification ","Record actual Query22 GenericSeventeenOneProfile source02 pilot verification ","receipt_description");a.replace(B.output_prefix,C.output_prefix,"current_output");a.finish();
 a=start("wrapper");
 a.replace('"""Copy-only421 after independent byte admission; exactly33 reviewed pending sources are new."""','"""Copy-only424 after independent byte admission; exactly one reviewed SOURCE02 profile is new."""',"current_scope");
 a.replace("CONTEXT_SHA = '"+prior.sha256+"'","CONTEXT_SHA = '"+context.sha256+"'\nBASE421_SHA = '"+prior.sha256+"'","current_and_historical_context");
 a.replace("DUAL_HELPER_SHA = '"+input.programs.selected_hosted_helper.current.pin.sha256+"'","DUAL_HELPER_SHA = '"+programs.selected_hosted_helper.current.pin.sha256+"'","current_dual_helper");
 a.replace("ADJACENT_HELPER_SHA = '"+input.programs.selected_adjacent_helper.current.pin.sha256+"'","ADJACENT_HELPER_SHA = '"+programs.selected_adjacent_helper.current.pin.sha256+"'","current_adjacent_helper");
 a.replace('PUBLISHER_SHA = "'+input.programs.publication_helper.current.pin.sha256+'"','PUBLISHER_SHA = "'+programs.publication_helper.current.pin.sha256+'"',"current_publication_helper");
 let txt=a.get(),begin=txt.indexOf("ADDED = set("),end=txt.indexOf("\n])",begin)+3,oldAdded=txt.slice(begin,end),arr=JSON.parse(oldAdded.slice("ADDED = set(".length,-1));
 for(const m of group.modules){if(arr.includes(m))throw Error("Group module already present");arr.push(m);}
 a.replace(oldAdded,"ADDED = set("+JSON.stringify(arr,null,2)+")","append_exact_three_accepted_modules");
 txt=a.get();begin=txt.indexOf("NEW = [");end=txt.indexOf("\n]\n",begin)+3;const oldNew=txt.slice(begin,end);
 a.replace(oldNew,"REMAINING33_PREFIX3 = set("+JSON.stringify(group.modules)+")\nNEW = "+JSON.stringify(order,null,2)+"\n","exact_one_target_and_three_completed_set");
 const constants="REMAINING33_INPUTS_SHA = '"+group.original_publication_helper.sha256+"'\nREMAINING33_CALLER_SHA = '"+group.inputs_requirement.original_source_pins.sha256+"'\nREMAINING33_ENVELOPE_SHA = '"+group.original_caller_envelope.sha256+"'\nREMAINING33_OUTPUT = '"+group.original_output+"'\n";
 a.replace("OBJECT_LIMIT = 32 * 1024**2\n",constants+"OBJECT_LIMIT = 32 * 1024**2\n","exact_historical33_constants");
 a.replace("    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base421_raw = public(c['base421_context'])\n    assert digest(base421_raw) == BASE421_SHA\n    base421 = json.loads(base421_raw)\n    assert len(base421['modules']) == 421 and len(base421['files']) == 1022\n","read_exact_historical421");
 a.replace("len(ctx['modules']) == 421","len(ctx['modules']) == 424","current424_modules");
 a.replace("len(ctx['files']) == 1022","len(ctx['files']) == 1028","current1028_files");
 a.replace(" - PILOT_NINTH_MODULES)"," - PILOT_NINTH_MODULES - REMAINING33_PREFIX3)","historical365_excludes_new_three");
 a.replace("    assert set(ctx['modules']) == set(base420['modules']) | PILOT_NINTH_MODULES\n","    assert set(base421['modules']) == set(base420['modules']) | PILOT_NINTH_MODULES\n    assert not REMAINING33_PREFIX3 & set(base421['modules'])\n    assert set(ctx['modules']) == set(base421['modules']) | REMAINING33_PREFIX3\n","exact421_plus_three_relation");
 a.replace("base412, base414, base420):","base412, base414, base420, base421):","literal421_record_preservation");
 a.replace("Copy four originals and90 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage33 new sources.","Copy four originals and93 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage one new profile source.","operative_copy_scope_comment");
 a.replace("len(c['accepted_after322_groups']) == 36","len(c['accepted_after322_groups']) == 37","exact37_original_groups",2);
 const join=`    remaining33_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING33_OUTPUT]
    assert len(remaining33_groups) == 1
    assert set(remaining33_groups[0]['modules']) == REMAINING33_PREFIX3
    assert remaining33_groups[0]['original_receipt_commit'] == '${group.original_receipt_commit}'
    assert remaining33_groups[0]['original_dependency_count'] == 421
    assert remaining33_groups[0]['original_master_status'] == 'failed'
    assert remaining33_groups[0]['original_caller_envelope'] == c['original33_caller_envelope']
    assert remaining33_groups[0]['original_publication_helper'] == c['original33_inputs_api']
    assert remaining33_groups[0]['original_publication_exit_code'] == 0
    remaining33_inputs_raw = public(c['original33_inputs_api'])
    assert digest(remaining33_inputs_raw) == REMAINING33_INPUTS_SHA
    remaining33_envelope_raw = public(c['original33_caller_envelope'])
    assert digest(remaining33_envelope_raw) == REMAINING33_ENVELOPE_SHA
    remaining33_inputs_api = runpy.run_path(str(repo / c['original33_inputs_api']['path']),
                                           run_name='exact_original_remaining33_inputs_only')
`;
 a.replace("    ordinary_inputs = publisher['Inputs']\n",join+"    ordinary_inputs = publisher['Inputs']\n","exact_original33_group_helper_join");
 const dispatch=`        if root == Path(REMAINING33_OUTPUT):
            bound_inputs = remaining33_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING33_ENVELOPE_SHA,
                                            pins_sha256=REMAINING33_CALLER_SHA, recovered=[])
            envelope = remaining33_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining33_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING33_CALLER_SHA)
            remaining33_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
`;
 a.replace("        return ordinary_inputs(root)\n",dispatch+"        return ordinary_inputs(root)\n","isolated_original33_52_envelope_dispatch");
 a.replace("independently checked full421 wrapper","independently checked full424 wrapper","current_wrapper_comment");
 a.replace("# Stage only the33 reviewed pending sources; no accepted source is compiled.","# Stage only the one reviewed profile source; no accepted source is compiled.","single_new_source_staging");
 a.replace("len(expected_files) == 1055","len(expected_files) == 1029","exact1028_plus_one_staged_map");
 a.replace("EXACT_419_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_422_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","current_restoration_status");
 a.replace("'hosted_accepted_pairs': 419","'hosted_accepted_pairs': 422","current_hosted_count");
 a.replace("'accepted_context_sha256': digest(context_raw),","'accepted_context_sha256': digest(context_raw),\n        'base421_context_sha256': digest(base421_raw),","historical421_result_binding");
 a.replace("'pilot_ninth_envelope_sha256': digest(pilot_ninth_envelope_raw),","'pilot_ninth_envelope_sha256': digest(pilot_ninth_envelope_raw),\n        'remaining33_inputs_sha256': digest(remaining33_inputs_raw),\n        'remaining33_envelope_sha256': digest(remaining33_envelope_raw),","original33_result_bindings");
 a.replace("accepted421-mixed-recovery.json","accepted424-mixed-recovery.json","current_restoration_filename");a.finish();
 a=start("gate");
 a.replace('"""Exactly33 reviewed pending targets; accepted421 dependencies are restored copy-only."""','"""Exactly one reviewed profile target; accepted424 dependencies are restored copy-only."""',"current_scope");
 a.replace(B.package,C.package,"current_package");a.replace(prior.sha256,context.sha256,"current_context_hash");
 a.replace(input.programs.publication_helper.current.pin.sha256,programs.publication_helper.current.pin.sha256,"current_publication_helper_hash");
 for(const [name,value] of Object.entries({TARGET_SOURCE_PINS:Object.fromEntries(order.map(m=>[m,targets[m].source_sha256])),TARGET_ENDPOINTS:Object.fromEntries(order.map(m=>[m,targets[m].endpoints])),TARGET_AUDIT_NAMESPACES:Object.fromEntries(order.map(m=>[m,targets[m].audit_namespace])),LANE_TARGETS:{chain:order}})){
  txt=a.get();begin=txt.indexOf(name+" = {");end=txt.indexOf("\n}\n",begin)+3;if(begin<0||end<3)throw Error("Missing "+name);a.replace(txt.slice(begin,end),name+" = "+JSON.stringify(value,null,2)+"\n","exact_"+name);
 }
 a.replace("c['verified_dependency_count'] == 421","c['verified_dependency_count'] == 424","current424_dependencies");
 a.replace(B.output_prefix,C.output_prefix,"current_output");
 a.replace("accepted421_mixed_recovery=recovery","accepted424_mixed_recovery=recovery","current_restoration_record_key");
 a.replace("'verified_dependency_count': 421","'verified_dependency_count': 424","current_preflight_count");a.finish();
 return programs;
}
