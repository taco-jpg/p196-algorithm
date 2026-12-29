function verifyRepair233(files,H){
 const records=[],ok=(id,pass,detail)=>records.push({id,pass:!!pass,detail});
 const old=files["reference/ORIGINAL_SOURCE.lean"],now=files["source/OneEightLow111SmallThreeTripleNineExit.lean"],audit=files["source/OneEightLow111SmallThreeTripleNineExitAudit.lean"];
 const delta=JSON.parse(files["PROOF_DELTA.json"]),hook=JSON.parse(files["failure/ORIGINAL_COMPILE_HOOK.json"]);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [id,raw,pin]of [["original",old,delta.original_source],["current",now,delta.current_source],["audit",audit,delta.unchanged_full_audit]])ok(id+"_whole_pin",same(H.fingerprint(raw),pin));
 let forward=old;
 for(const[i,p]of delta.operations.entries()){ok("delta_forward_occurrence_"+i,forward.split(p.before).length-1===p.count);forward=forward.split(p.before).join(p.after);}
 ok("whole_forward",forward===now);
 for(const[i,p]of [...delta.operations].reverse().entries()){ok("delta_inverse_occurrence_"+i,forward.split(p.after).length-1===p.count);forward=forward.split(p.after).join(p.before);}
 ok("whole_inverse",forward===old);
 ok("exact334_bytes",H.fingerprint(now).bytes-H.fingerprint(old).bytes===334);
 ok("exact_three_operations",delta.operations.length===3);
 function decls(s){const hits=[...s.matchAll(/^(?:(private)\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)];return hits.map((x,i)=>({name:x[3],private:!!x[1],kind:x[2],body:s.slice(x.index,i+1<hits.length?hits[i+1].index:s.length)}));}
 const a=decls(old),b=decls(now),m=Object.fromEntries(b.map(x=>[x.name,x]));
 ok("eighteen_old_declarations",a.length===18);
 ok("one_new_private_declaration",b.length===19&&b.filter(x=>!a.some(z=>z.name===x.name)).length===1);
 for(const d of a){const c=m[d.name];ok("retained_header_"+d.name,!!c&&c.body.slice(0,c.body.indexOf(":="))===d.body.slice(0,d.body.indexOf(":=")));if(d.name!=="three_six_run_step")ok("retained_whole_"+d.name,c.body===d.body);}
 const helper=m.three_six_complement_scalar;
 ok("new_helper_private",helper.private&&helper.kind==="theorem");
 ok("new_helper_exact_contract",helper.body.startsWith("private theorem three_six_complement_scalar (base nextBase : Nat)\n    (choices : base=3 ∨ base=6) (sum : base+nextBase=9) :\n    nextBase=3 ∨ nextBase=6 := by\n"));
 ok("isolated_scalar_cases",helper.body.includes("rcases choices with h | h\n  · right\n    omega\n  · left\n    omega"));
 ok("caller_actual_equality",m.three_six_run_step.body.includes("obtain ⟨nextBase,_bound,nextMatched,emission⟩ := normal"));
 ok("caller_emission_type",m.three_six_run_step.body.includes("U j=base+nextBase"));
 ok("nine_branch_same",m.three_six_run_step.body.includes("rcases ranges with ⟨nine,nextTNine,nextRNine,qZero,aOne,bZero,cOne⟩"));
 ok("sum_trans_exact",m.three_six_run_step.body.includes("three_six_complement_scalar base nextBase baseChoices\n        (emission.symm.trans nine)"));
 ok("same_edge_exact",m.three_six_run_step.body.includes("⟨base,nextBase,baseChoices,emission.symm.trans nine,matched,nextMatched⟩"));
 ok("exact_edge_definition",m.ThreeSixNineEdge.body.includes("∃ base nextBase,(base=3 ∨ base=6) ∧ base+nextBase=9 ∧\n    Matched P W i base ∧ Matched P W (i+1) nextBase"));
 ok("same_next_state_witness",m.three_six_run_step.body.includes("⟨room,⟨nextBase,nextChoices,nextMatched⟩,Or.inr nine,"));
 ok("same_j_alias",m.three_six_run_step.body.includes("let j := i+1"));
 ok("full_audit_byte_exact",audit===files["reference/ORIGINAL_AUDIT.lean"]);
 ok("source_queries_unchanged",same(now.split("\n").filter(x=>x.startsWith("#")),old.split("\n").filter(x=>x.startsWith("#"))));
 ok("six_source_outputs",now.split("\n").filter(x=>x.startsWith("#")).length===6);
 ok("six_full_audit_outputs",audit.split("\n").filter(x=>x.startsWith("#")).length===6);
 ok("three_literal_declarations",(audit.match(/^theorem literal_/gm)||[]).length===3);
 ok("sole_parent_import_unchanged",same(now.split("\n").filter(x=>x.startsWith("import ")),old.split("\n").filter(x=>x.startsWith("import ")))&&now.startsWith("import OneEightLow111SmallSurvivorSuccessor\n"));
 ok("options_unchanged",same(now.split("\n").filter(x=>x.startsWith("set_option ")),old.split("\n").filter(x=>x.startsWith("set_option "))));
 ok("no_added_sorry_or_axiom",!/\b(sorry|admit|axiom)\b/.test(delta.operations.map(x=>x.after).join("\n")));
 ok("failure_exact_line",hook.log_excerpt.includes("OneEightLow111SmallThreeTripleNineExit.lean:304:53: error: application type mismatch"));
 ok("failure_exists_choose_observed",hook.log_excerpt.includes("Exists.choose"));
 ok("old_line304_exact",old.split("\n")[303]==="    have nextChoices : nextBase=3 ∨ nextBase=6 := by omega");
 ok("failure_read_all_reported",hook.excerpt_truncated===false&&hook.source_log_bytes_read===6075&&hook.source_log_bytes_total===6075);
 ok("stripped_excerpt6074_not_raw6075",H.fingerprint(hook.log_excerpt).bytes===6074);
 ok("failure_actual_return1",hook.returncode===1&&hook.status==="FAILED_ACTUAL_STAGE");
 ok("leaf_cost_not_whole",hook.stage_elapsed_ns===8845073793&&hook.stage_elapsed_seconds==="8.845073793"&&delta.original_whole_cost===null);
 ok("failure_queries_sorryAx_no_acceptance",hook.log_excerpt.includes("sorryAx")&&delta.native233_failed===true&&delta.native_repair_admission===null);
 ok("replay_audit_unrun",delta.replay==="UNRUN"&&delta.audit_gate==="UNRUN");
 ok("prior_genuine_peer_pin",H.fingerprint(files["reference/PRIOR_SOURCE_REVIEW.json"]).git_blob_sha1==="54c86a2f7a3c2047c6d4599be96db503098b1d3b");
 ok("prior165_20_reused",delta.retained_source_peer.comparisons===165&&delta.retained_source_peer.assessments===20&&delta.retained_source_peer.not_rerun===true);
 return {schema:"p196-233repair01-genuine-current-source-comparisons-v1",status:records.every(x=>x.pass)?"PASS_CURRENT_NARROW_SOURCE_DELTA":"FAILED_CURRENT_COMPARISON",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass),records,old165_suite_repeated:false,native_execution:false};
}
