"use strict";
function verifyCarryAuthorityPreparation(files,H){
 const fp=H.fingerprint,canon=H.canon,J=p=>JSON.parse(files[p]),records=[],C=(id,passed)=>records.push({id,passed:!!passed}),eq=(a,b)=>canon(a)===canon(b);
 const old=files["run_gate.py.fence1.txt"],cur=files["run_gate.py.new.txt"],d=J("FENCE_DELTA.json"),s=J("DATA_CHECKER_SELECTOR_DELTA.json"),p=J("PREPARATION.json"),claim=J("ACTUAL_NATIVE_CLAIM.json").task,lease=J("ROOT_ISSUANCE.json"),review=J("ORIGINAL_FENCE1_REVIEW.json");
 C("complete_review_pin",fp(files["ORIGINAL_FENCE1_REVIEW.json"]).sha256==="87489422393f8d34e9b0b17ed9f7eaa00aa13edae4d7acefd63e055bd821125b");
 C("complete_root_issuance_pin",fp(files["ROOT_ISSUANCE.json"]).sha256==="d7a2db9cf9f7487c13ced90d0afa2cf973483a2b4852114fb93a8652623aed73");
 C("actual_same_task_fence2",eq(claim,lease.claims[7].newClaim)&&eq(claim,p.actual_current_claim)&&claim.fence===2&&claim.taskId==="p196-r64-seventeenth-carry-modulo-native-57-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798342623640&&claim.expiresAt===1798343523640);
 C("genuine_original_candidate",review.candidate.commit===p.baseline_candidate&&review.status==="PASS_SEVENTEENTH_CARRY_MODULO57_SOURCE_CONTROL_REVIEW_INACTIVE"&&review.approved_claim_snapshot.fence===1);
 C("later_expiry_explicit",review.later_authority_expiry_notice.Root_reports_fence1_expired===true&&review.later_authority_expiry_notice.Root_reports_no_carry57_activation===true&&review.later_authority_expiry_notice.current_review_does_not_authorize_stale_fence_activation===true);
 C("controller_old_whole_pin",eq(fp(old),d.before)&&fp(old).sha256===review.approved_code_sha256["run_gate.py"]);
 C("controller_new_whole_pin",eq(fp(cur),d.after)&&fp(cur).sha256==="c5536d9c760fc50478b892d6e9c0adc3737bb81e706e8336728342825abb0a7c");
 C("one_controller_group_two_literals",d.groups.length===1&&d.operative_changes===2);
 const g=d.groups[0];C("unique_before_span",old.split(g.before).length===2);C("unique_after_span",cur.split(g.after).length===2);C("complete_controller_forward",old.replace(g.before,g.after)===cur);C("complete_controller_inverse",cur.replace(g.after,g.before)===old);
 C("strict_claim_guard",cur.includes('type(claim.get("fence")) is int and claim["fence"] == 2')&&!cur.includes('claim["fence"] == 1'));
 C("strict_pin_guard",cur.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 2')&&!cur.includes('pins["native_task_fence"] == 1'));
 const span=t=>t.slice(t.indexOf("        def stage("),t.indexOf('        need(len(record["targets"])',t.indexOf("        def stage(")+1)),native=span(cur);
 C("native3921_unchanged",native===span(old)&&fp(native).bytes===3921&&fp(native).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 C("same_scope",eq(p.scope,{accepted_inputs:57,new_modules:1,new_endpoints:1,native_stages:3}));
 C("three_selector_groups",s.groups.length===3);C("full_checker_old_pin",eq(fp(files["prior_author_checker.js"]),s.before));C("full_checker_new_pin",eq(fp(files["current_author_checker.js"]),s.after));
 let text=files["prior_author_checker.js"];for(let i=0;i<s.groups.length;i++){const x=s.groups[i];C("unique_checker_before_"+i,text.split(x.before).length===2);text=text.replace(x.before,x.after);}C("checker_complete_forward",text===files["current_author_checker.js"]);for(const x of [...s.groups].reverse())text=text.replace(x.after,x.before);C("checker_complete_inverse",text===files["prior_author_checker.js"]);
 C("historical_full_report_not_reexecuted",s.original_full_report_reexecuted===false);
 C("explicit_unsealed_disabled",p.status==="EARLY_DISABLED_AUTHORITY_ONLY_PREPARATION_NOT_FINAL_GATE"&&p.final_maps_and_current_independent_review_pending===true&&p.activation===false);
 C("compact_export_separate_pending",p.compact_export_amendment_separate_pending_Root_authorship_and_Uniform_review===true&&p.workflow_unchanged_in_this_preparation===true);
 C("other_material_exact",p.source_audit_runtime_accepted57_resources_native3921_unchanged===true);
 for(const k of ["controller_execution","native_execution","original_requests","ref_updates"])C("zero_"+k,p[k]===0);
 C("Cloud_DATA_not_local",p.Cloud_DATA_only===true&&p.local_execution===false);
 const failed=records.filter(r=>!r.passed);return{schema:1,status:failed.length?"FAIL_AUTHORITY_PREPARATION_DATA":"PASS_EARLY_AUTHORITY_PREPARATION_DATA_ONLY",checks:records.length,failed:failed.length,final_gate_sealed:false,independent_approval:false,records};
}
