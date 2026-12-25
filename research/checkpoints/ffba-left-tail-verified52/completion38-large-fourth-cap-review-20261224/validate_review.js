function review(p,H){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
const old=p["author_packet/history/original_source.lean.txt"],mid=p["author_packet/history/candidate_804204.lean.txt"],cur=p["author_packet/RootEightPhaseFourteenLargeFourth.lean"];
const log=p["author_packet/original_compile.log"],receipt=JSON.parse(p["author_packet/original_builder_receipt.json"]);
const d0=JSON.parse(p["author_packet/repair_delta.json"]),d1=JSON.parse(p["author_packet/repair_successor_delta.json"]);
for(const [name,s,sha,size]of [["original",old,"f023b2f68e24a92726673041343038fa1b4e1e2877acef366e6101b6e6dbeff7",5902],["unexecuted_candidate",mid,"8042047341e35f7ffcfad036dd8a4cf08d212146650f1d5fcb422b4e332fc72d",6015],["current",cur,"95fc6d4811568157c2e9678774c31cdbab1bc5303fb56ff4079473129588ab58",5989]]){ck(name+"_hash",H.sha256(s)===sha);ck(name+"_bytes",H.utf8(s).length===size);}
ck("original_source_receipt",receipt.source_sha256===H.sha256(old)&&receipt.source_unchanged===true);
ck("complete_original_log",receipt.steps[0].log_sha256===H.sha256(log)&&H.utf8(log).length===1623);
ck("original_compile_failed",receipt.passed===false&&receipt.steps.length===1&&receipt.steps[0].exit_code===1);
ck("two_observed_goals",(log.match(/error: unsolved goals/g)||[]).length===2);
ck("actual_first_residual",log.includes("⊢ (8 + (f + exitCarry H.reverse 0) / 10) / 10 = 0"));
ck("actual_second_residual",log.includes("⊢ (4 + (8 + (f + exitCarry H.reverse 0) / 10) / 10) / 10 = 0"));
ck("original_not_accepted",log.includes("sorryAx")&&receipt.passed===false);
function replace(s,changes,inverse){for(const [i,x]of (inverse?[...changes].reverse():changes).entries()){const a=inverse?x.after:x.before,b=inverse?x.before:x.after;ck("unique_delta_"+(inverse?"inverse":"forward")+"_"+i+"_"+H.sha256(a).slice(0,8),s.split(a).length===2);s=s.replace(a,b);}return s;}
ck("two_original_proof_changes",d0.changes.length===2);
ck("original_to_candidate",replace(old,d0.changes,false)===mid);
ck("candidate_to_original",replace(mid,d0.changes,true)===old);
ck("two_preflight_suffix_deletions",d1.changes.length===2);
ck("candidate_to_current",replace(mid,d1.changes,false)===cur);
ck("current_to_candidate",replace(cur,d1.changes,true)===mid);
const oi=H.inspectLeanSource(old),mi=H.inspectLeanSource(mid),ci=H.inspectLeanSource(cur);
ck("four_headers",Object.keys(ci.declarations).length===4);
for(const[n,d]of Object.entries(oi.declarations))ck("unchanged_header:"+n,d.header===mi.declarations[n]?.header&&d.header===ci.declarations[n]?.header);
ck("imports_exact",JSON.stringify(oi.imports)===JSON.stringify(ci.imports));
ck("two_audits_exact",ci.audits.length===2&&JSON.stringify(oi.audits)===JSON.stringify(ci.audits));
ck("all_options_exact",JSON.stringify(old.match(/^set_option .+$/gm))===JSON.stringify(cur.match(/^set_option .+$/gm)));
ck("limits_unchanged",cur.includes("set_option maxRecDepth 10000")&&cur.includes("set_option maxHeartbeats 4000000"));
ck("h8_folded_scalar",cur.includes("have hq : (8+exitCarry (f::H).reverse 0)/10=0 := by\n      rw [hr]\n    simpa only [List.reverse_cons,exit_append,exitCarry] using hq"));
ck("h4_folded_scalar",cur.includes("have hq : (4+exitCarry (8::f::H).reverse 0)/10=0 := by\n      rw [h8r]\n    simpa only [List.reverse_cons,exit_append,exitCarry] using hq"));
ck("no_trailing_decide",!cur.includes("\n      decide"));
ck("no_new_admission_or_execution",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide|run_tac|evalTactic)(\s|$)/m.test(cur));
const api=JSON.parse(p["accepted_api_binding.json"]);
ck("exact_accepted_source",H.sha256(p[api.source_path])===api.tuple.source_sha256&&api.tuple.source_sha256==="063d65b53644fe57fe41b0aa98fea59dca58783e482e2a7a20ded17f2c5472e4");
ck("accepted_object_tuple_only",api.tuple.object_sha256==="df8a4893fb7f09f8529e0d29b07262162a395d1c6e576e0dcae9f4aa75736ea9"&&!api.object_read&&!api.proof_rerun);
ck("original_math_review_exact",H.sha256(p["adopted_original_math_review.json"])==="b454e51bba418e93120fbd81a287d30607edf9f0876f42b421062bcbca33c9ba");
ck("full_terminal_unchanged",cur.includes("(hmap : phase14Prefix U=(11::B)++[16])"));
ck("current_delta_native_pending",d1.status==="SOURCE_ONLY_NATIVE_PENDING");
return{schema:"p196-independent-proof-delta-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,checks,execution:{native:0,lean:0,proof:0,intake:0,object_reads:0,numerical_queries:0,ref_mutations:0}};
}
