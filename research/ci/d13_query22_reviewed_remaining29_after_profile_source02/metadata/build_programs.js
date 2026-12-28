function buildRemaining29ProgramsV2(){
 const hash=eval("("+load("p196_hash_utf8_function")+")"),gh=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")");
 const input=load("profile_pilot:PROGRAM_INPUT"), C=load("remaining29:CONFIG"), B=input.config, order=load("remaining29:ORDER"), targets=load("remaining29:TARGETS"), inv=load("remaining29:SOURCE_INVENTORY_PUBLIC_PIN"), oldInv=input.inventory.pin;
 const context=load("remaining29:SELECTED425_pin"), prior=input.context.pin, group=load("profile_pilot:COPY_GROUP");
 const status="BOUND_EXACT_REMAINING29_AFTER_PROFILE_SOURCE02_CALLER", oldStatus="BOUND_EXACT_GENERIC_SEVENTEEN_ONE_PROFILE_SOURCE02_PILOT_CALLER";
 const orderSha=load("remaining29:ORDER_HASH"), oldOrderSha=input.order_sha256;
 const paths={selected_hosted_helper:"copy_selected_hosted_dual2.py",selected_adjacent_helper:"copy_selected_hosted_adjacent.py",publication_helper:"accepted_object_publication29_envelope.py",publication_preflight:"publication_preflight.py",report:"make_report.py",publisher:"publish_report.py",wrapper:"restore_accepted425.py",gate:"gate.py"}, programs={};
 function start(role){
  const baseline=input.programs[role].current;let text=baseline.text,edits=[];
  function replace(oldValue,newValue,label,expected=1){let count=0,at=0;while((at=text.indexOf(oldValue,at))>=0){count++;at+=oldValue.length;}if(count!==expected)throw Error(role+" "+label+" count "+count+" expected "+expected);let next=0;for(let i=0;i<count;i++){let index=text.indexOf(oldValue,next);edits.push({index,old:oldValue,new:newValue,label});text=text.slice(0,index)+newValue+text.slice(index+oldValue.length);next=index+newValue.length;}}
  function finish(){const pin={blob:gh(text),...hash(text),path:C.package+"/"+paths[role]};let inverse=text;for(const e of [...edits].reverse()){if(inverse.slice(e.index,e.index+e.new.length)!==e.new)throw Error(role+" inverse mismatch");inverse=inverse.slice(0,e.index)+e.old+inverse.slice(e.index+e.new.length);}if(inverse!==baseline.text)throw Error(role+" inverse not complete");const delta={schema:"p196.exact-text-forward-inverse-delta.v1",name:"REMAINING29_AFTER_PROFILE_"+role.toUpperCase(),baseline:baseline.pin,current:pin,index_unit:"UTF-16 code units; each edit index is relative to the sequential forward state",edits,forward_exact:true,inverse_exact:true};programs[role]={baseline,current:{pin,text},delta:{body:delta}};return pin;}
  return {replace,finish,get:()=>text};
 }
 let a=start("selected_hosted_helper");a.replace(B.copy_operation_id,C.copy_operation_id,"fresh_dual_operation");a.finish();
 a=start("selected_adjacent_helper");a.replace(B.adjacent_copy_operation_id,C.adjacent_copy_operation_id,"fresh_adjacent_operation");a.replace(B.guard,C.guard,"fresh_adjacent_guard");a.finish();
 a=start("publication_helper");
 a.replace(oldStatus,status,"current_envelope_status");a.replace(B.guard,C.guard,"current_envelope_guard");a.replace(oldInv.blob,inv.blob,"current_exact_inventory");
 a.replace("len(order) == 1 and len(set(order)) == 1","len(order) == 29 and len(set(order)) == 29","exact29_selection");
 a.replace(oldOrderSha,orderSha,"exact29_order_digest");
 a.replace('value["endpoint_audit_count"] == 2, "Profile pilot selection envelope mismatch"','value["endpoint_audit_count"] == 44, "Remaining29 selection envelope mismatch"',"exact44_envelope_audits");
 a.replace('for n in selections) == 2','for n in selections) == 44',"exact44_caller_audits");
 a.replace("externally bound single-profile pilot order","externally bound remaining29 order","selection_scope");
 a.replace('"selected_count": 1','"selected_count": 29',"published_selection_count");a.finish();
 a=start("publication_preflight");a.replace(oldStatus,status,"current_envelope_status");a.replace(B.guard,C.guard,"fresh_guard");a.replace(oldInv.blob,inv.blob,"exact_inventory");a.replace("len(order) == len(set(order)) == 1","len(order) == len(set(order)) == 29","exact29_selection");a.replace(oldOrderSha,orderSha,"exact29_order_digest");a.replace('envelope["endpoint_audit_count"] == 2','envelope["endpoint_audit_count"] == 44',"exact44_audits");a.replace("accepted_object_publication_profile_pilot_envelope.py",paths.publication_helper,"exact_current_helper_path");a.finish();
 a=start("report");a.replace(B.package,C.package,"current_package");a.replace(B.output_prefix,C.output_prefix,"current_output_and_report",2);a.replace(oldStatus,status,"current_envelope_status");a.replace(B.guard,C.guard,"fresh_guard");a.replace("len(pins['target_order']) == 1","len(pins['target_order']) == 29","exact29_targets");a.replace("envelope['endpoint_audit_count'] == 2","envelope['endpoint_audit_count'] == 44","exact44_envelope_audits");a.replace("for name in pins['target_order']) == 2","for name in pins['target_order']) == 44","exact44_caller_audits");a.replace("accepted424-mixed-recovery.json","accepted425-mixed-recovery.json","current_restoration_metadata");a.replace(input.programs.publication_helper.current.pin.sha256,programs.publication_helper.current.pin.sha256,"exact_current_helper_hash");a.finish();
 a=start("publisher");a.replace(B.branch,C.branch,"exact_fresh_branch");a.replace(B.report_prefix,C.report_prefix,"exact_new_report_prefix");a.replace("Record actual Query22 GenericSeventeenOneProfile source02 pilot verification ","Record actual Query22 remaining29 after profile source02 verification ","receipt_description");a.replace(B.output_prefix,C.output_prefix,"current_output");a.finish();
 a=start("wrapper");
 a.replace('"""Copy-only424 after independent byte admission; exactly one reviewed SOURCE02 profile is new."""','"""Copy-only425 after independent byte admission; exactly29 reviewed unstarted sources are new."""',"current_scope");
 a.replace("CONTEXT_SHA = '"+prior.sha256+"'","CONTEXT_SHA = '"+context.sha256+"'\nBASE424_SHA = '"+prior.sha256+"'","current_and_historical_context");
 a.replace("DUAL_HELPER_SHA = '"+input.programs.selected_hosted_helper.current.pin.sha256+"'","DUAL_HELPER_SHA = '"+programs.selected_hosted_helper.current.pin.sha256+"'","current_dual_helper");
 a.replace("ADJACENT_HELPER_SHA = '"+input.programs.selected_adjacent_helper.current.pin.sha256+"'","ADJACENT_HELPER_SHA = '"+programs.selected_adjacent_helper.current.pin.sha256+"'","current_adjacent_helper");
 a.replace('PUBLISHER_SHA = "'+input.programs.publication_helper.current.pin.sha256+'"','PUBLISHER_SHA = "'+programs.publication_helper.current.pin.sha256+'"',"current_publication_helper");
 let txt=a.get(),begin=txt.indexOf("ADDED = set("),end=txt.indexOf("\n])",begin)+3,oldAdded=txt.slice(begin,end),arr=JSON.parse(oldAdded.slice("ADDED = set(".length,-1));
 for(const m of group.modules){if(arr.includes(m))throw Error("Group module already present");arr.push(m);}
 a.replace(oldAdded,"ADDED = set("+JSON.stringify(arr,null,2)+")","append_exact_accepted_profile_module");
 txt=a.get();begin=txt.indexOf("NEW = [");end=txt.indexOf("\n]\n",begin)+3;
 a.replace(txt.slice(begin,end),"PROFILE_PILOT_MODULES = set("+JSON.stringify(group.modules)+")\nNEW = "+JSON.stringify(order,null,2)+"\n","exact29_targets_and_profile_set");
 const constants="PROFILE_PILOT_INPUTS_SHA = '"+group.original_publication_helper.sha256+"'\nPROFILE_PILOT_CALLER_SHA = '"+group.inputs_requirement.original_source_pins.sha256+"'\nPROFILE_PILOT_ENVELOPE_SHA = '"+group.original_caller_envelope.sha256+"'\nPROFILE_PILOT_OUTPUT = '"+group.original_output+"'\n";
 a.replace("OBJECT_LIMIT = 32 * 1024**2\n",constants+"OBJECT_LIMIT = 32 * 1024**2\n","exact_historical_profile_constants");
 a.replace("    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base424_raw = public(c['base424_context'])\n    assert digest(base424_raw) == BASE424_SHA\n    base424 = json.loads(base424_raw)\n    assert len(base424['modules']) == 424 and len(base424['files']) == 1028\n","read_exact_historical424");
 a.replace("len(ctx['modules']) == 424","len(ctx['modules']) == 425","current425_modules");
 a.replace("len(ctx['files']) == 1028","len(ctx['files']) == 1030","current1030_files");
 a.replace(" - PILOT_NINTH_MODULES - REMAINING33_PREFIX3)"," - PILOT_NINTH_MODULES - REMAINING33_PREFIX3 - PROFILE_PILOT_MODULES)","historical365_excludes_new_profile");
 a.replace("    assert set(ctx['modules']) == set(base421['modules']) | REMAINING33_PREFIX3\n","    assert set(base424['modules']) == set(base421['modules']) | REMAINING33_PREFIX3\n    assert not PROFILE_PILOT_MODULES & set(base424['modules'])\n    assert set(ctx['modules']) == set(base424['modules']) | PROFILE_PILOT_MODULES\n","exact424_plus_profile_relation");
 a.replace("base414, base420, base421):","base414, base420, base421, base424):","literal424_record_preservation");
 a.replace("Copy four originals and93 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage one new profile source.","Copy four originals and94 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage29 new sources.","operative_copy_scope_comment");
 a.replace("len(c['accepted_after322_groups']) == 37","len(c['accepted_after322_groups']) == 38","exact38_original_groups",2);
 const join=`    profile_pilot_groups = [g for g in c['accepted_after322_groups']
                           if g['original_output'] == PROFILE_PILOT_OUTPUT]
    assert len(profile_pilot_groups) == 1
    assert set(profile_pilot_groups[0]['modules']) == PROFILE_PILOT_MODULES
    assert profile_pilot_groups[0]['original_receipt_commit'] == '${group.original_receipt_commit}'
    assert profile_pilot_groups[0]['original_dependency_count'] == 424
    assert profile_pilot_groups[0]['original_master_status'] == 'passed'
    assert profile_pilot_groups[0]['original_caller_envelope'] == c['original_profile_pilot_caller_envelope']
    assert profile_pilot_groups[0]['original_publication_helper'] == c['original_profile_pilot_inputs_api']
    assert profile_pilot_groups[0]['original_publication_exit_code'] == 0
    profile_pilot_inputs_raw = public(c['original_profile_pilot_inputs_api'])
    assert digest(profile_pilot_inputs_raw) == PROFILE_PILOT_INPUTS_SHA
    profile_pilot_envelope_raw = public(c['original_profile_pilot_caller_envelope'])
    assert digest(profile_pilot_envelope_raw) == PROFILE_PILOT_ENVELOPE_SHA
    profile_pilot_inputs_api = runpy.run_path(str(repo / c['original_profile_pilot_inputs_api']['path']),
                                             run_name='exact_original_profile_pilot_inputs_only')
`;
 a.replace("    ordinary_inputs = publisher['Inputs']\n",join+"    ordinary_inputs = publisher['Inputs']\n","exact_original_profile_group_helper_join");
 const dispatch=`        if root == Path(PROFILE_PILOT_OUTPUT):
            bound_inputs = profile_pilot_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=PROFILE_PILOT_ENVELOPE_SHA,
                                            pins_sha256=PROFILE_PILOT_CALLER_SHA, recovered=[])
            envelope = profile_pilot_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(profile_pilot_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', PROFILE_PILOT_CALLER_SHA)
            profile_pilot_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
`;
 a.replace("        return ordinary_inputs(root)\n",dispatch+"        return ordinary_inputs(root)\n","isolated_original_profile_1_2_dispatch");
 a.replace("independently checked full424 wrapper","independently checked full425 wrapper","current_wrapper_comment");
 a.replace("# Stage only the one reviewed profile source; no accepted source is compiled.","# Stage only the29 reviewed unstarted sources; no accepted source is compiled.","exact29_source_staging");
 a.replace("len(expected_files) == 1029","len(expected_files) == 1059","exact1030_plus29_staged_map");
 a.replace("EXACT_422_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_423_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","current_restoration_status");
 a.replace("'hosted_accepted_pairs': 422","'hosted_accepted_pairs': 423","current_hosted_count");
 a.replace("'accepted_context_sha256': digest(context_raw),","'accepted_context_sha256': digest(context_raw),\n        'base424_context_sha256': digest(base424_raw),","historical424_result_binding");
 a.replace("'remaining33_envelope_sha256': digest(remaining33_envelope_raw),","'remaining33_envelope_sha256': digest(remaining33_envelope_raw),\n        'profile_pilot_inputs_sha256': digest(profile_pilot_inputs_raw),\n        'profile_pilot_envelope_sha256': digest(profile_pilot_envelope_raw),","original_profile_result_bindings");
 a.replace("accepted424-mixed-recovery.json","accepted425-mixed-recovery.json","current_restoration_filename");a.finish();
 a=start("gate");
 a.replace('"""Exactly one reviewed profile target; accepted424 dependencies are restored copy-only."""','"""Exactly29 reviewed unstarted targets; accepted425 dependencies are restored copy-only."""',"current_scope");
 a.replace(B.package,C.package,"current_package");a.replace(prior.sha256,context.sha256,"current_context_hash");
 a.replace(input.programs.publication_helper.current.pin.sha256,programs.publication_helper.current.pin.sha256,"current_publication_helper_hash");
 for(const [name,value] of Object.entries({TARGET_SOURCE_PINS:Object.fromEntries(order.map(m=>[m,targets[m].source_sha256])),TARGET_ENDPOINTS:Object.fromEntries(order.map(m=>[m,targets[m].endpoints])),TARGET_AUDIT_NAMESPACES:Object.fromEntries(order.map(m=>[m,targets[m].audit_namespace])),LANE_TARGETS:{chain:order}})){
  txt=a.get();begin=txt.indexOf(name+" = {");end=txt.indexOf("\n}\n",begin)+3;if(begin<0||end<3)throw Error("Missing "+name);a.replace(txt.slice(begin,end),name+" = "+JSON.stringify(value,null,2)+"\n","exact_"+name);
 }
 a.replace("c['verified_dependency_count'] == 424","c['verified_dependency_count'] == 425","current425_dependencies");
 a.replace(B.output_prefix,C.output_prefix,"current_output");
 a.replace("accepted424_mixed_recovery=recovery","accepted425_mixed_recovery=recovery","current_restoration_record_key");
 a.replace("'verified_dependency_count': 424","'verified_dependency_count': 425","current_preflight_count");a.finish();
 return programs;
}
