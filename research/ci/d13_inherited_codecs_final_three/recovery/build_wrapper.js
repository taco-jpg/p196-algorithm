async function buildCopy548Wrapper(){
 const P=eval("("+load("p196_put_raw_helper")+")"),H=eval("("+load("p196_hash_utf8_function")+")"),old=load("remaining03_base_restore_accepted547.py_text");let s=old;const edits=[],checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 function one(name,before,after){const at=s.indexOf(before);ck(name+"_unique",at>=0&&s.indexOf(before,at+1)<0);edits.push({name,at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}
 function all(name,before,after){const count=s.split(before).length-1;ck(name+"_present",count>0);let from=0;for(let i=0;i<count;i++){const at=s.indexOf(before,from);edits.push({name,at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);from=at+after.length;}}
 const pkg="research/ci/d13_inherited_codecs_final_three",ctx=load("binary03_context548_identity"),baseCtx=load("binary03_actual_context547_identity"),helper=load("remaining03_baseline_runtime").artifacts["restore_accepted547.py"];
 one("header",'"""Copy547 accepted pairs: exact545 delegate, original accepted two, remaining four sources."""','"""Copy548 accepted pairs: exact547 delegate, original accepted Binary, three remaining sources."""');
 one("context_digest",`CONTEXT_SHA = '${baseCtx.sha256}'`,`CONTEXT_SHA = '${ctx.sha256}'`);
 one("base_digest","BASE545_SHA = 'f46fef81be3ba17e7a4ee197140389c3bd1fa3594f72987b611a2019c3f9c28c'",`BASE547_SHA = '${baseCtx.sha256}'`);
 all("base_digest_name","BASE545_SHA","BASE547_SHA");
 one("delegate_digest","BASE_HELPER_SHA = '39cfd3f88c8639146320c4c4fe3794f7d3d2d1dd73fc8c41cf132c962424690b'",`BASE_HELPER_SHA = '${helper.sha256}'`);
 const addedline=s.split("\n").find(x=>x.startsWith("ADDED_ORDER = "));
 one("single_binary_addition",addedline,"ADDED_ORDER = ['P196.UniformSixRelaxationProbe.FiniteBinaryLastIntervalCodec']");
 all("base_variable_and_binding","base545","base547");
 one("current_module_count","len(ctx['modules']) == 547","len(ctx['modules']) == 548");
 one("current_file_count","len(ctx['files']) == 1274","len(ctx['files']) == 1276");
 one("prior_counts","len(base547['modules']) == 545 and len(base547['files']) == 1270","len(base547['modules']) == 547 and len(base547['files']) == 1274");
 one("delegate_comment","# Delegate the exact original six-target caller without rewriting its metadata.\n    # Only its first two outputs were accepted; four source slots remain unaccepted.","# Delegate the exact original four-target caller without rewriting its metadata.\n    # Only its Binary output was accepted; three source slots remain unaccepted.");
 one("group_dependency_count","group['original_dependency_count'] == 545","group['original_dependency_count'] == 547");
 one("prior_dependency_count","old_plan['verified_dependency_count'] == 545","old_plan['verified_dependency_count'] == 547");
 one("accepted_prefix_count","old_plan['target_order'][:2] == ADDED_ORDER","old_plan['target_order'][:1] == ADDED_ORDER");
 all("unaccepted_tail_slice","old_plan['target_order'][2:]","old_plan['target_order'][1:]");
 one("prior_target_count","len(old_plan['target_order']) == len(old_plan['targets']) == 6","len(old_plan['target_order']) == len(old_plan['targets']) == 4");
 one("delegate_run_name","unchanged_accepted545_original_six_source_staging","unchanged_accepted547_original_four_source_staging");
 all("delegate_recovery_name","recovery545","recovery547");
 one("delegate_recovery_status","recovery547['status'] == 'EXACT_545_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'","recovery547['status'] == 'EXACT_547_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'");
 one("delegate_recovery_chain","base_recovery = recovery547['base541_recovery']","base_recovery = recovery547['base545_recovery']['base541_recovery']");
 one("source_tail_comment","# Replace only four unaccepted source slots staged by the exact old caller.","# Replace only three unaccepted source slots staged by the exact old caller.");
 one("source_stage_comment","# Stage only the four current sources after all accepted copies.","# Stage only the three current sources after all accepted copies.");
 one("total_input_count","len(expected_files) == 1274 + len(c['target_order'])","len(expected_files) == 1276 + len(c['target_order'])");
 one("new_recovery_status","'status': 'EXACT_547_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'","'status': 'EXACT_548_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'");
 one("old_copied_count","'copied_original_pairs': 545","'copied_original_pairs': 547");
 one("new_recovery_filename","out / 'accepted547-recovery.json'","out / 'accepted548-recovery.json'");
 let f=old;for(const e of edits){ck(e.name+"_forward",f.slice(e.at,e.at+e.before.length)===e.before);f=f.slice(0,e.at)+e.after+f.slice(e.at+e.before.length);}ck("forward_exact",f===s);
 let r=s;for(const e of [...edits].reverse()){ck(e.name+"_inverse",r.slice(e.at,e.at+e.after.length)===e.after);r=r.slice(0,e.at)+e.before+r.slice(e.at+e.after.length);}ck("inverse_exact",r===old);
 const first="    for entry in groups:\n        group = entry['group']\n        label = group['label']",last="    assert set(recovered) == ADDED";const before=old.slice(old.indexOf(first),old.indexOf(last)),after=s.slice(s.indexOf(first),s.indexOf(last));ck("whole_original_group_validator_exact",before===after);ck("validator_includes_all_original_receipt_checks",before.includes("publisher['new_target']")&&before.includes("originals.unchanged()"));
 await P("codecs_three_wrapper",s);const current={path:pkg+"/restore_accepted548.py",...load("codecs_three_wrapper_identity")};
 const delta={schema:"p196-copy548-binary-source03-delta.v1",status:"PREPARED_UNINVOKED",original:helper,current,edit_groups:edits,edit_count:edits.length,forward_exact:true,inverse_exact:true,validator:{original:H(before),current:H(after),byte_exact:true},checks,helpers_invoked:0,old_object_decodes:0,proof_calls:0};
 await P("codecs_three_wrapper_delta",JSON.stringify(delta,null,2)+"\n");const result={source:current,delta:{path:pkg+"/WRAPPER_DELTA.json",...load("codecs_three_wrapper_delta_identity")},edit_count:edits.length,checks:checks.length,validator:delta.validator};store("codecs_three_wrapper_result",result);return result;
}
