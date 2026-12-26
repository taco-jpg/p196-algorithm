function validateFiveFollowing(input,H) {
  const checks=[]; const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  const s=input.source, inspect=H.inspectLeanSource(s), rows=Object.values(input.sources), core=JSON.parse(input.coreText);
  add("source_sha256",H.sha256(s)==="86d30c3b789388530afab7092ace162095ffb04015120f38f955bec19d048c39");
  add("source_bytes",H.utf8(s).length===8310);
  add("two_direct_imports",JSON.stringify(inspect.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSameJ","P196.UniformCapLeftTailDynamics.ShiftedNinePrefix"]));
  add("five_bodies",Object.keys(inspect.declarations).length===5);
  add("two_in_module_audits",inspect.audits.length===2);
  add("unchanged_frozen_headers",JSON.stringify(inspect.declarations)===JSON.stringify(input.headers));
  add("no_unproved_or_evaluated_source",!/\b(sorry|admit|axiom|native_decide)\b|#eval/.test(s));
  add("core607_hash",H.sha256(input.coreText)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
  add("exact607_count",core.accepted_count===607&&core.pairs.length===607);
  add("twenty_one_full_sources",rows.length===21);
  let accepted=0,pending=0;
  for(const x of rows) {
    add("source_hash:"+x.module,H.sha256(x.text)===x.sha256);
    add("source_bytes:"+x.module,H.utf8(x.text).length===x.utf8_bytes);
    const t=core.pairs.find(p=>p.module===x.module);
    if(x.status==="ACCEPTED_IN_EXACT607"){
      accepted++;
      add("accepted_source:"+x.module,t&&t.source_sha256===x.sha256);
      add("accepted_object:"+x.module,t&&x.accepted_tuple.object_sha256===t.object_sha256);
      add("accepted_imports:"+x.module,t&&JSON.stringify(x.accepted_tuple.imports)===JSON.stringify(t.imports));
    } else {
      pending++; add("pending_not_accepted:"+x.module,!t&&/NATIVE_PENDING/.test(x.status));
    }
  }
  add("eighteen_accepted_three_pending",accepted===18&&pending===3);
  add("forty_complete_contracts",input.contracts.length===40);
  for(const a of input.contracts){
    const x=input.sources[a.module];
    add("contract_source:"+a.module+"."+a.name,x&&x.sha256===a.source_sha256&&x.git_blob===a.source_git_blob);
    add("contract_literal:"+a.module+"."+a.name,x&&x.text.includes(a.full_text));
  }
  const parentInspect=H.inspectLeanSource(input.parent);
  const oldh=Object.values(parentInspect.declarations).find(x=>x.header.startsWith("theorem returning_phase43_three_same_j")).header;
  const newh=Object.values(inspect.declarations).find(x=>x.header.startsWith("theorem returning_phase43_three_five_following")).header;
  const marker=" :\n    Head12CompleteTrace";
  const oldargs=oldh.slice(oldh.indexOf("\n"),oldh.indexOf(marker));
  const newargs=newh.slice(newh.indexOf("\n"),newh.indexOf(marker));
  const oldbody=oldh.slice(oldh.indexOf(marker)+4).replace(/\s*:=$/,"");
  const newbody=newh.slice(newh.indexOf(marker)+4).replace(/\s*:=$/,"");
  add("physical_same_parameters",oldargs===newargs);
  add("literal_eleven_field_prefix",newbody.startsWith(oldbody+" ∧"));
  add("new_twelfth_condition_only",newbody===oldbody+" ∧\n      ((Q 53).tail.headD 0=5 →\n        exitCarry (Q 53).tail.tail.reverse 1=1)");
  add("one_same_parent_call",(s.match(/:= returning_phase43_three_same_j Q h hsix hp hk3/g)||[]).length===1);
  add("eleven_old_constructor_entries",s.includes("exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,\n    hSeven,hSame,hfollowing⟩"));
  const raw=Object.values(inspect.declarations).find(x=>x.header.startsWith("theorem phase52_nine_five_following")).header;
  add("raw_retains_full_terminal10",raw.includes("phase52FifteenResidual (9::D)=(5::R)++[10] ∧"));
  add("raw_both_actual_reverse_ports",raw.includes("exitCarry D.reverse 1=0 ∧ exitCarry R.reverse 1=1"));
  add("raw_no_new_nonempty_premise",!raw.includes("≠ []")&&!raw.includes("≠[]")&&!raw.includes(".length"));
  add("actual_low1_high1_factor",s.includes("(digits D 1++[4+exitCarry D 1])")&&s.includes("(9::(digits D.reverse 1).reverse)"));
  add("literal_fourteen_six_bridge",s.includes("ShiftedNinePrefix.word (14::D.reverse) 6"));
  add("complete_two_terminal_tens",s.includes("10::(R++[10]).reverse"));
  add("explicit_local_alias_before_rewrite",s.includes("change ShiftedNinePrefix.word (14::D.reverse) 6=10::F.reverse at hstep\n    rw [hF] at hstep"));
  add("accepted_shifted_zero_to_one_call",s.includes("ShiftedNinePrefix.source_zero_target_one\n    (14::D.reverse) 6 hsource hsource0 htarget"));
  add("same_Q53_transport",s.includes("simpa only [h53,List.tail_cons] using hraw.2.2"));
  add("existing_Y_nil_boundary",s.includes("| nil => exact False.elim (hYne rfl)"));
  add("existing_S_nil_boundary",s.includes("| nil => exact False.elim (hSne rfl)"));
  add("explicit_symbolic_zero_add",s.includes("Nat.zero_add"));
  const reset=rows.find(x=>x.module.endsWith("RootEightPhaseFourteenHeadFourteenReset"));
  add("accepted_standard_list_call_pattern_only",reset&&reset.role==="STANDARD_LIST_CALL_PATTERN_ONLY_NOT_NEW_IMPORT"&&reset.text.includes("List.reverse_zipWith hlen")&&reset.text.includes("List.zipWith_comm")&&!inspect.imports.includes(reset.module));
  add("parent878d_exact",H.sha256(input.parent)==="878d8c18d691a74ea34251ffa88f6701ad2d262a644a9bc819d3a934ec26a0f6");
  add("parent_full_env_peer_exact",H.sha256(input.envPeerText)==="3e7e9ffa9089cd5d7a38b3a5d650b6a27948b47e7c50c3b5414c9da891666dff");
  return {schema:"p196-source-data-checks-v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAIL_DATA_ONLY",checks_count:checks.length,checks,execution:{lean_calls:0,compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,proof_replays:0,finite_word_queries:0}};
}