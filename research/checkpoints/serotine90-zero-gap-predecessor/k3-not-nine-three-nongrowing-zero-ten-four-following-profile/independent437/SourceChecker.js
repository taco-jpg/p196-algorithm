function verifyZeroTenFourPeer437(I,U){
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const norm=s=>s.replace(/\s+/g,"");
 const ident=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const unparen=s=>{s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
 const conjunction=s=>{s=unparen(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("Missing top-level conjunction");};
 try{
  add("selected peer schema",I.schema==="p196-zero-ten-four-independent437-input-v1");
  for(const[k,w]of Object.entries(I.evidence))add("whole evidence "+k,same(ident(w),w.record));
  const A=JSON.parse(I.evidence.author_input.body),M=JSON.parse(A.pool[A.roles.map].body),V=JSON.parse(A.pool[A.roles.inverse].body),Man=JSON.parse(I.evidence.manual.body);
  add("author input exact",I.evidence.author_input.record.computed_git_blob==="9d185ac570b7c736979d37eed33aef62eb42fb94");
  add("33 complete direct bodies",Object.keys(A.pool).length===33);
  for(const[pin,w]of Object.entries(A.pool))add("complete pooled body "+pin,same(ident(w),w.record)&&w.record.computed_git_blob===pin&&(!w.record.git_blob||w.record.git_blob===pin));
  add("all source roles resolve",Object.values(A.roles).every(pin=>A.pool[pin]));
  const S=A.pool[A.roles.source].body,B=A.pool[A.roles.audit].body,parent=A.pool[A.roles.parent_source].body;
  add("exact selected source",A.roles.source==="b38f3b938fb61c89a355cffd996b8daa5d91bd65"&&same(I.selected.source,A.pool[A.roles.source].record));
  add("exact selected audit",A.roles.audit==="0388db366b2593637c14bc93355c03794be877f4"&&same(I.selected.audit,A.pool[A.roles.audit].record));
  const P=Function(I.evidence.source_parser.body+";return parseDH16Declaration;")(),AP=Function(I.evidence.direct_audit_parser.body+";return parseZeroSixteenAudits437;")();
  const name="global_not_nine_three_nongrowing_zero_ten_four_following_profile",parentName="global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile",D=P(S,name),PD=P(parent,parentName),parts=conjunction(D.result),parentParts=conjunction(PD.result),audits=AP(B);
  add("original8 header literal",D.header===PD.header&&norm(D.header)===norm(M.header)&&D.args.length===8);
  add("whole5772 result retained",norm(unparen(parts[0]))===norm(unparen(PD.result)));
  add("map whole parent correct",norm(unparen(M.whole_parent_result))===norm(unparen(PD.result)));
  add("old selected existential retained literally",norm(M.old_selected_tail)===norm(parentParts[1])&&norm(parts[1])===norm(M.old_selected_tail+" ∧ "+M.added_result));
  add("one original parent call",norm(D.proof).split(norm(parentName+" t ell W d e g hCommon hK3")).length-1===1&&D.proof.includes("refine ⟨hParent,?_⟩"));
  add("returned selector only",D.proof.includes("intro p L hHistory hEleven hcU hcT hcR hZero hGTen")&&norm(M.added_result).startsWith("(columnSumpLj=4→"));
  add("two full imported audits",audits.length===2&&audits.map(a=>a.args.length).join(",")==="8,17");
  const call=name+" t ell W d e g hCommon hK3",selectedResult=parts[1].slice(parts[1].indexOf("∃"));
  add("full8 audit header",norm(audits[0].header)===norm(D.header));
  add("full8 audit entire type",norm(audits[0].result)===norm(D.result));
  add("full8 audit exact call",norm(audits[0].proof)===norm(call));
  add("full17 audit full header",norm(audits[1].header)===norm(M.header+"\n"+M.full17_binders));
  add("full17 audit full existential",norm(audits[1].result)===norm(selectedResult));
  add("full17 audit exact ordered call",norm(audits[1].proof)===norm("("+call+").2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  add("both axiom queries unrun",B.includes("#print axioms "+name)&&S.includes("#print axioms "+name));
  const obtainStart=D.proof.indexOf("obtain ⟨a,N"),obtainEnd=D.proof.indexOf("⟩ :=",obtainStart);
  const taken=D.proof.slice(obtainStart+"obtain ⟨".length,obtainEnd).split(",").map(x=>x.trim());
  const retStart=D.proof.lastIndexOf("exact ⟨a,N"),retEnd=D.proof.lastIndexOf("⟩");
  const returned=D.proof.slice(retStart+"exact ⟨".length,retEnd).split(",").map(x=>x.trim());
  add("SAME witness and complete old tuple returned",returned.length===taken.length+1&&taken.every((x,i)=>returned[i]===x)&&returned.at(-1)==="hFollowing");
  const rowStart=S.indexOf("def ZeroTenFourFollowingRows"),rowEnd=S.indexOf("private theorem ",rowStart),rowBody=S.slice(rowStart,rowEnd).trim();
  add("literal ten-row predicate",rowBody===M.row_predicate.trim()&&(rowBody.match(/^\s*\(x=/gm)||[]).length===10);
  add("new row bit bounds exported",["backCarry (columnSum p L) L (j+2)≤1","backCarry (T (columnSum p L) L) L (j+2)≤1","backCarry (R (columnSum p L) L) L (j+2)≤1"].every(x=>norm(M.added_result).includes(norm(x))));
  add("six literal declarations",M.copies.length===6);
  for(const c of M.copies)add("literal copy "+c.name,P(S,c.name).declaration===P(A.pool[c.donor].body,c.name).declaration);
  const privates=[...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),old=new Set(M.copies.map(x=>x.name)),fresh=privates.filter(x=>!old.has(x));
  add("18 scalar plus one assembly manual coverage",fresh.length===19&&Man.declarations.length===19&&fresh.every(n=>Man.declarations.some(m=>m.name===n)));
  for(const m of Man.declarations)add("exact manually assessed "+m.name,P(S,m.name).declaration===m.complete_declaration&&m.assessment.length>0);
  add("seven-Nat assembly solver-free",P(S,"four_rows").header.startsWith("(x y z w h b n : Nat)")&&!/\bomega\b/.test(P(S,"four_rows").proof));
  add("public scalar solver zero",!/\bomega\b/.test(D.proof));
  add("same W L orientation",D.proof.includes("have hWL : W=L := hWidth.symm.trans hWidthZero"));
  add("same ell L orientation",D.proof.includes("have hEll : L+1=ell :="));
  add("finite following rooms supplied",D.proof.includes("four_rooms N L ell j hWidthA hEll hNextRoom"));
  add("three selected departure reflected bits",D.proof.includes("four_departure_ports")&&D.proof.includes("⟨hTj,hRj,hGj,hBU,hBT,hBR⟩"));
  add("next U upper from reflected zero",D.proof.includes("four_reflected_zero_upper")&&D.proof.includes("hUUpper"));
  add("next U lower from same inherited incoming",D.proof.includes("simpa only [hUFour] using hNextLower"));
  add("following nongrowing equations exact",["post_nongrowing_balance u L (j+1)","post_nongrowing_balance (T u L) L (j+1)","post_nongrowing_balance (R u L) L (j+1)"].every(s=>D.proof.includes(s)));
  add("folded indices explicit",["exit_back_index L (j+1)","exit_back_index L j"].every(x=>D.proof.includes(x)));
  add("next actual E profile internal",D.proof.includes("hProfile.three (by rfl) (j+1) hRoom.2.2")&&D.proof.includes("rw [hELNext,Nat.zero_add] at hGuardNext"));
  add("actual G E exclusions feed row bits",D.proof.includes("hCoarse hENextNot3 hENextNot13 hENextNot18")&&D.proof.includes("hUBack.symm hRBack.symm hUT hTR hRQ hExclude.1 hExclude.2.1 hExclude.2.2"));
  add("boundary uses same parent mirror",D.proof.includes("have hm := hAMirror")&&D.proof.includes("rw [hIndices.1] at hm")&&D.proof.includes("rw [hABIndex,hIndices.2]"));
  add("boundary uses ordinary output plus incoming",D.proof.includes("four_boundary_contradiction (u (j+1)) (output A (j+1))")&&D.proof.includes("hUUpper hLowEquation hBoundaryIncoming"));
  add("half-width only returned under Uj4",norm(M.added_result).startsWith("(columnSumpLj=4→2*j+4≤L∧"));
  add("repeated-four phase explicit",D.proof.includes("four_incoming_zero (A (j+1))")&&D.proof.includes("(hA.2.2.1 (j+1) hNextRoom) hInc hAColumn hABNext"));
  add("repeated E equality uses same G bit",D.proof.includes("Nat.add_right_cancel (hNineNext.2.2.trans hOldEquality.symm)"));
  const expectedOffsets=[[2,"7"],[3,"8"],[4,"9"]];
  for(const[c,child]of expectedOffsets)add("positive offset "+c+" for child"+child,norm(D.proof).includes(norm("A N (j+1) 5 "+c+" 1 hA ⟨Nat.succ_pos j,hNextRoom⟩ hGrowA")));
  add("three full14 offset calls only",(D.proof.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===3);
  const off=P(A.pool[A.roles.IncomingOffsetExistingFull14].body,"physical_matched_growing_offset");
  add("accepted positive-offset contract full14",off.args.length===14&&off.header.includes("(hOffset : 1≤c ∧ c≤8)")&&off.header.includes("(hRoom : 0<i ∧ i<L)"));
  add("no new induction or ray application",!/\bNat\.(?:find|strongRecOn)\b/.test(D.proof)&&!/\bgrowing_matched_nine\b/.test(D.proof)&&S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile"));
  add("manual ray distinction retained",Man.topics.some(t=>t.topic==="Ray boundary"&&t.assessment.includes("child4")));
  const fields=[
   "2*j+4≤L","columnSum p L (j+1)=4 ∨ columnSum p L (j+1)=7 ∨ columnSum p L (j+1)=8 ∨ columnSum p L (j+1)=9",
   "carry (columnSum p L) (j+1)=0","carry (T (columnSum p L) L) (j+1)=0","carry (R (columnSum p L) L) (j+1)=0",
   "backCarry (columnSum p L) L (j+1)=0","backCarry (T (columnSum p L) L) L (j+1)=1","backCarry (R (columnSum p L) L) L (j+1)=1",
   "columnSum g W (j+1)≠3","columnSum g W (j+1)≠8","columnSum g W (j+1)≠12",
   "columnSum a N (j+1)=9 ∧ output (columnSum a N) (j+1)=0","carry (columnSum a N) (j+2)=1",
   "backCarry (columnSum a N) N (j+1)=0","backCarry (columnSum a N) N (j+2)=0","columnSum e ell (j+1)=columnSum e ell j"];
  fields.forEach((f,i)=>add("literal consequence field "+i,norm(M.added_result).includes(norm(f))));
  add("inverse counts2 10 10 11",V.counts.pairs===2&&V.counts.stages===10&&V.counts.positions===10&&V.counts.whole_bodies===11);
  for(const[pin,w]of Object.entries(V.pool))add("inverse whole body "+pin,same(ident(w),w.record)&&w.record.computed_git_blob===pin);
  let stages=0,positions=0;
  for(const pair of V.pairs){
   let previous=pair.before;
   for(const stage of pair.stages){
    const before=V.pool[stage.before].body,after=V.pool[stage.after].body;
    add("stage chain "+stage.after,previous===stage.before);
    add("one exact positioned span "+stage.after,stage.positions.length===1);
    const p=stage.positions[0],at=p.offset_utf16;
    add("forward span "+stage.after,Number.isSafeInteger(at)&&at>=0&&before.slice(at,at+p.before.length)===p.before&&before.slice(0,at)+p.after+before.slice(at+p.before.length)===after);
    add("reverse span "+stage.after,after.slice(at,at+p.after.length)===p.after&&after.slice(0,at)+p.before+after.slice(at+p.after.length)===before);
    previous=stage.after;stages++;positions+=stage.positions.length;
   }
   add("pair final joins selected "+pair.after,previous===pair.after&&[A.roles.source,A.roles.audit].includes(pair.after));
  }
  add("inverse actual stage position counts",stages===10&&positions===10);
  const R=JSON.parse(I.evidence.author_review.body),C=JSON.parse(I.evidence.author_correction.body),PR=JSON.parse(I.evidence.parent_peer_review.body);
  add("author first57 and1 preserved",R.source_comparison.first_passed===57&&R.source_comparison.first_failed===1&&same(I.evidence.author_first_checks.record,R.source_comparison.first_result));
  add("author one focused identity result retained",R.source_comparison.focused_passed===1&&same(I.evidence.author_focused_checks.record,R.source_comparison.focused_result)&&same(I.evidence.author_correction.record,R.source_comparison.correction));
  add("author corrected whole uninvoked",R.source_comparison.corrected_whole_checker_invocations===0&&C.selected_source_changed===false);
  add("late parent whole source join",I.evidence.parent_peer_review.record.computed_git_blob==="6ec645c23e7a069f24f89d15d0b1134b59277e0e"&&PR.selected.source.computed_git_blob===A.roles.parent_source&&PR.selected.audit.computed_git_blob===A.roles.parent_audit);
  add("late parent exact index",I.evidence.parent_peer_index.record.computed_git_blob==="b498878116eefa4db76199978f7fc8df23d5430c");
  add("frozen pending parent preserved",R.parent_bindings.peer==="PENDING_AT_MAP_FREEZE");
  add("18 substantive manual topics",Man.topics.length===18);
  add("precomparison observer error retained",I.preparation_history.some(x=>x.error==="ReferenceError: I is not defined"&&x.source_comparison_entries===0));
  add("source-only operations",Object.values(I.operations).every(x=>x===0));
  return {schema:"p196-zero-ten-four-independent437-checks-v1",status:checks.every(x=>x.ok)?"PASS_SOURCE_ONLY_NATIVE_UNRUN":"FAIL_SOURCE_ONLY",selected:I.selected,total:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,qualification:"Byte, source and interface observations with separate manual mathematics; no Lean elaboration or native theorem acceptance."};
 }catch(error){return{schema:"p196-zero-ten-four-independent437-checks-v1",status:"ERROR_SOURCE_ONLY",selected:I.selected,total_returned:checks.length,passed_returned:checks.filter(x=>x.ok).length,failed_returned:checks.filter(x=>!x.ok).length,error:String(error),checks,qualification:"Only the returned prefix is observed; no whole replay is authorized."};}
}
