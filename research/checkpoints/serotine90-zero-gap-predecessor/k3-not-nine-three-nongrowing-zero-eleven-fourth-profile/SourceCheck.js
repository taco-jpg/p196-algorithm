function reviewOriginalZeroU2ElevenSource436(I,U) {
 const checks=[]; const ck=(name,p)=>checks.push({name,pass:p===true});
 const b=role=>I.pool[I.roles[role]].body;
 try {
  ck("Exact new bounded source input",I.schema==="p196-r179-436-zero-u2eleven-source-input-v1" && Object.keys(I.pool).length===21 && I.complete_body_count===21);
  for(const [git,w] of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(w.body,33554432));ck("Whole direct body "+git,r.computed_git_blob===git && r.computed_git_blob===w.record.computed_git_blob && r.bytes===w.record.bytes && r.sha256===w.record.sha256);}
  const s=b("source"),a=b("audit"),P=b("parent_source"),E=I.expected;
  ck("Exact two imports",s.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients\nimport P196.Direct196Nongrowth.GrowingMatchedOffset\n"));
  ck("Literal original8 header",s.includes("theorem "+E.endpoint+E.parent_header+" :\n"));
  ck("Whole selected parent retained",P.includes(E.parent_result+" := by\n") && s.includes("    (\n"+E.parent_result+"\n    ) ∧\n"));
  ck("Exact returned witness and selection",s.includes(E.returned_binders+E.returned_result));
  ck("Single new public theorem",(s.match(/^theorem /gm)||[]).length===1);
  ck("Exact26 private declarations",(s.match(/^private theorem /gm)||[]).length===26);
  for(const d of E.copied_helpers)ck("Literal copied helper "+d.name,s.includes(d.body) && I.pool[d.donor].body.includes(d.body));
  ck("Complete new scalar/assembly block",s.includes(E.new_scalar_block));
  ck("Literal reused outer/first-column proof",s.includes(E.copied_outer_span) && b("Incoming1710Source").includes(E.copied_outer_span));
  ck("Private incoming full7 interface",s.includes(E.incoming_private_header));
  ck("Exact offset6 then5 source span",s.includes(E.changed_offset_span) && (s.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===2);
  ck("Lower4 retains both reflected bit bounds",s.includes("(hb : b≤1) (hn : n≤1)") && s.includes("(hLow : 10*c≤a+b) (hHigh : a+b≤9+10*c)") && s.includes("4≤u ∧ u≤15") && s.includes("(backCarry_bounded a N 2 ha.2.2.1)\n    (backCarry_bounded a N 3 ha.2.2.1)"));
  ck("Both ordinary windows use current low3",s.includes("rw [hFive.2] at hLow hHigh"));
  const donor=b("fourth_ten_donor"),cs=donor.indexOf("  obtain ⟨a,N,ha,hLower,_hUpperWidth⟩ :="),ce=donor.indexOf("  have hUpper := incoming_one_seven_ten_fourth_upper",cs);
  ck("Literal actual canonical predecessor and width map",cs>=0 && ce>cs && s.includes(donor.slice(cs,ce)));
  ck("Same current U2eleven supplies incoming h2",s.includes("((hActualMap 2 (index_two_lt L hL3)).trans hUEleven)") && s.includes("rw [hActualMap 3 hI3] at hIncoming"));
  ck("Exact complete public proof",s.includes(E.public_proof));
  ck("ThirdData is specialized only under G2eleven",s.includes("intro hGEleven") && s.includes("rw [hQEleven2] at hThirdEleven") && s.includes("hThirdEleven\n    have hTLow3"));
  ck("Three physical reflected windows preserve orientation",s.includes("hUWindow.symm hTWindow.symm hRWindow.symm hUEmit hTEmit"));
  ck("Physical upper1 contradicts actual lower4",s.includes("exact eleven_incoming_conflict (u 3) hIncoming.1 hSmall"));
  ck("Existing U2eleven set narrows without new callers",s.includes("eleven_remaining_set (columnSum g W 2) (hSets.2.1 hUEleven) hNoEleven"));
  ck("Full8 imported audit is literal",a.includes("example"+E.parent_header+" :\n"+E.full_result+" :=\n  "+E.endpoint+" t ell W d e g hCommon hK3"));
  ck("Full17 imported audit is literal",a.includes("example"+E.parent_header+E.full17_binders+" :\n"+E.returned_result+" :=\n") && a.includes("p L hHistory hEleven hcU hcT hcR hZero hUEleven"));
  ck("Two full audits and one axiom query",(a.match(/^example/gm)||[]).length===2 && (a.match(/^#print axioms /gm)||[]).length===1 && a.includes("#print axioms "+E.module+"."+E.endpoint));
  ck("No placeholder proof",!/\b(sorry|admit|axiom)\b/.test(s));
  const adm=JSON.parse(b("IncomingOffsetExistingAdmission"));
  ck("Existing exact full14 admission reused",adm.decision==="ADMIT_EXACT_CONDITIONAL_FULL14" && I.roles.IncomingOffsetExistingFull14==="915632d984e9d9d1b0cc9ec3d93acb56a58064be");
  const inv=JSON.parse(b("inverse"));
  ck("Complete inverse2/3/3/4",inv.counts.pairs===2 && inv.counts.stages===3 && inv.counts.positions===3 && inv.counts.unique_complete_bodies===4);
  for(const pair of inv.pairs){
   let x=inv.pool[pair.initial].body,ok=true;
   for(const z of pair.stages){ok=ok && x===inv.pool[z.before].body && x.slice(z.offset,z.offset+z.old_text.length)===z.old_text;x=x.slice(0,z.offset)+z.new_text+x.slice(z.offset+z.old_text.length);ok=ok && x===inv.pool[z.after].body;}
   ck("Forward whole "+pair.name,ok && x===inv.pool[pair.final].body);
   ok=true;
   for(const z of [...pair.stages].reverse()){ok=ok && x===inv.pool[z.after].body && x.slice(z.offset,z.offset+z.new_text.length)===z.new_text;x=x.slice(0,z.offset)+z.old_text+x.slice(z.offset+z.new_text.length);ok=ok && x===inv.pool[z.before].body;}
   ck("Reverse whole "+pair.name,ok && x===inv.pool[pair.initial].body);
  }
  const hist=JSON.parse(b("history"));
  ck("Rejected lower5 and valid lower4 preserved before source",hist.pre_source_mathematical_correction.false_proposal==="5≤U3" && hist.pre_source_mathematical_correction.correct_bound==="4≤U3≤15" && hist.pre_source_mathematical_correction.pre_source_dispatches===0);
  ck("No ancestor/native execution",hist.ancestor_gate_replays===0 && hist.lean_or_native_calls===0 && I.new_native_invocations===0);
  return {schema:"p196-r179-436-zero-u2eleven-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_BOUNDED_SOURCE_ONLY":"FAIL_BOUNDED_SOURCE_ONLY",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,selected:I.selected,lean_or_native_invocations:0,ancestor_gate_replays:0};
 } catch(e){return {schema:"p196-r179-436-zero-u2eleven-source-checks-v1",status:"ERROR",error:String(e),count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,selected:I.selected,lean_or_native_invocations:0,ancestor_gate_replays:0};}
}
