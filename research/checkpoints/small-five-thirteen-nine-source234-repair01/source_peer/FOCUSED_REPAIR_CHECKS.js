function review234Repair(B,H){
 const rows=[],ck=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pin=(s,p)=>{const q=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1"].every(k=>q[k]===p[k]);};
 const old=B.original_source,newS=B.current_source,audit=B.audit,D=JSON.parse(B.delta),prior=JSON.parse(B.prior_peer),hook=JSON.parse(B.failure_hook),failure=JSON.parse(B.failure_observation);
 ck("original15557_pin",pin(old,D.original_source)&&pin(old,prior.current_source)&&H.fingerprint(old).git_blob_sha1==="90e303ba76367e9b06dd3dc5a65dab1a5a927c68");
 ck("current15689_pin",pin(newS,D.repaired_source)&&H.fingerprint(newS).git_blob_sha1==="f06cb9b650216937202ee01665349e9544f52d90");
 ck("audit18086_exact_previous",pin(audit,D.unchanged_full_audit)&&pin(audit,prior.current_full_literal_audit)&&H.fingerprint(audit).git_blob_sha1==="b5f43db181900c69c02a05058c7baede445c9b95");
 ck("two_spans_plus132",D.operations.length===2&&H.fingerprint(newS).bytes-H.fingerprint(old).bytes===132);
 let forward=old,back=newS;
 for(const op of D.operations){const n=forward.split(op.before).length-1;ck("forward_span:"+op.id,n===1&&op.occurrences===1);forward=forward.split(op.before).join(op.after);}
 for(const op of [...D.operations].reverse()){const n=back.split(op.after).length-1;ck("inverse_span:"+op.id,n===1);back=back.split(op.after).join(op.before);}
 ck("whole_forward",forward===newS);ck("whole_inverse",back===old);
 function declarations(s){
   const starts=[...s.matchAll(/^(?:private )?(?:theorem|lemma|def) ([A-Za-z0-9_]+)/gm)];
   return starts.map((m,i)=>{const end=starts[i+1]?.index??s.search(/^#check /m);const block=s.slice(m.index,end<0?s.length:end),j=block.indexOf(":=");if(j<0)throw Error("No declaration assignment "+m[1]);return{name:m[1],header:block.slice(0,j),body:block};});
 }
 const od=declarations(old),nd=declarations(newS),changed="same_seven_eight_nine_low011_successor";
 ck("all12_declarations",od.length===12&&nd.length===12&&od.map(x=>x.name).join("|")===nd.map(x=>x.name).join("|"));
 for(let i=0;i<od.length;i++){ck("header:"+od[i].name,od[i].header===nd[i].header);if(od[i].name!==changed)ck("whole_unchanged_declaration:"+od[i].name,od[i].body===nd[i].body);}
 ck("only_one_containing_body_changed",od.filter((x,i)=>x.body!==nd[i].body).length===1&&od.find(x=>x.name===changed).body!==nd.find(x=>x.name===changed).body);
 ck("all_three_public_predicate_bodies_exact",["SevenEightNineLow011Entry","SevenEightNineNextPhase","SevenEightNineSuccessorSupport"].every(n=>od.find(x=>x.name===n).body===nd.find(x=>x.name===n).body));
 ck("whole_original17_adapter_exact",od.find(x=>x.name==="same_small_low110_five_thirteen_nine_successor").body===nd.find(x=>x.name==="same_small_low110_five_thirteen_nine_successor").body);
 const cmds=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 ck("four_source_queries_unchanged",JSON.stringify(cmds(old))===JSON.stringify(cmds(newS))&&cmds(newS).length===4);
 ck("four_literal_queries",cmds(audit).length===4&&(audit.match(/^theorem literal_/gm)||[]).length===2);
 ck("sole228_import_exact",old.split("\n")[0]===newS.split("\n")[0]&&newS.split("\n")[0]==="import OneEightLow111SmallSurvivorSuccessor");
 ck("options_and_namespace_unchanged",old.slice(0,old.indexOf("private theorem"))===newS.slice(0,newS.indexOf("private theorem")));
 ck("old18_17_type_authority_retained",JSON.stringify(prior.public_arities)==="[18,17]"&&prior.full_input_types===35&&prior.full_literal_results===2&&prior.independent_current_observations===141&&prior.proof_interface_assessments===18);
 const scope=nd.find(x=>x.name===changed).body;
 ck("same_j_definition",scope.includes("let j := i+1"));
 ck("same_actual_phase",scope.includes("change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨\n    (LowerMismatch P W j ∧ U j+1=base) ∨\n    (UpperMismatch P W j ∧ U j=base+10)) at phase"));
 ck("same_base_cases",scope.includes("rcases bases with seven | eight")&&scope.includes("refine Or.inr ⟨seven,?_⟩")&&scope.includes("refine Or.inl ⟨eight,?_⟩"));
 ck("direct_seven_equality",scope.includes("Nat.add_right_cancel (show U j+1=6+1 from emission.trans seven)"));
 ck("direct_eight_equality",scope.includes("Nat.add_right_cancel (show U j+1=7+1 from emission.trans eight)"));
 ck("same_lower_witness_two_sites",D.operations.every(op=>op.before.includes("Or.inr ⟨nextLower,")&&op.after.includes("Or.inr ⟨nextLower,")));
 ck("no_added_helper_or_assumption",D.new_declarations===0&&D.public_contract_change===false&&od.every((x,i)=>x.header===nd[i].header));
 ck("no_new_sorry_axiom_or_admit",!/\b(?:sorry|admit|axiom)\b/.test(newS)&&!/\b(?:sorry|admit|axiom)\b/.test(audit));
 ck("old_failure_lines_exact",old.split("\n")[260].trim()==="· exact Or.inr ⟨nextLower,by omega⟩"&&old.split("\n")[267].trim()==="· exact Or.inr ⟨nextLower,by omega⟩");
 ck("hook_actual_lines",hook.log_excerpt.includes(".lean:261:35: error: omega")&&hook.log_excerpt.includes(".lean:268:35: error: omega"));
 ck("hook_two_actual_errors",(hook.log_excerpt.match(/: error: omega/g)||[]).length===2&&hook.returncode===1);
 ck("actual_alias_diagnostic",hook.log_excerpt.includes("p := ↑(U (i + 1))")&&hook.log_excerpt.includes("k := ↑(T j)")&&hook.log_excerpt.includes("l := ↑(R j)"));
 ck("failed_sorryAx_not_admission",hook.log_excerpt.includes("sorryAx")&&failure.error_generated_sorryAx_rejected===true&&Array.isArray(failure.admitted_modules)&&failure.admitted_modules.length===0);
 ck("actual_failure_identity",failure.run_id===52552285774&&failure.job_id===162597471848&&failure.head==="14a82e808154f7a4eefaf9bf84fc33e9ce554107"&&failure.artifact_id===18157971155);
 ck("whole_failure_observation_matches_delta",JSON.stringify(D.actual_failure)===JSON.stringify(failure));
 ck("leaf_not_whole",failure.leaf_seconds==="7.527931779"&&hook.stage_elapsed_ns===7527931779&&failure.whole_wrapper_cost===null&&hook.charge_scope==="closed_leaf_stage");
 ck("raw_not_reconstructed",failure.full_hook_log_bytes===2950&&hook.source_log_bytes_total===2950&&hook.source_log_bytes_read===2950&&hook.excerpt_truncated===false&&failure.raw_log_not_reconstructed===true);
 ck("replay_audit_unrun",failure.default_replay==="UNRUN"&&failure.full_literal_audit==="UNRUN");
 ck("source_only_no_new_execution",D.native_execution===0&&D.old_source_peer_repeated===false&&D.status==="SOURCE_ONLY_UNCOMPILED_GENUINE_PEER_PENDING");
 return{schema:"p196-source234repair01-independent-focused-comparisons-v1",count:rows.length,pass:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,records:rows,failed_records:rows.filter(r=>!r.pass),rendered_excerpt_pin:H.fingerprint(hook.log_excerpt),qualification:"Rendered hook text is separately fingerprinted; no raw log is reconstructed. Complete old141/18 mathematical/type comparisons are reused, not rerun."};
}
