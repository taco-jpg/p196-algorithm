function reviewZeroTenEightMidpoint436(input,U) {
  const checks=[];
  const sameRecord=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const check=(name,fn)=>{
    try {const ok=fn()===true;checks.push({name,status:ok?"PASS":"FAIL"});}
    catch(e){checks.push({name,status:"ERROR",error:String(e&&e.message||e)});}
  };
  const A=JSON.parse(input.author_input.body),pool=A.pool,roles=A.roles;
  const get=r=>pool[roles[r]].body;
  const source=get("source"),audit=get("audit"),C=JSON.parse(get("construction"));
  const parent=get("parent_source"),PC=JSON.parse(get("parent_construction"));
  const original=get("original_global"),profile=get("actual_profile");
  const global=input.supplements.global_frontier.body;
  const inverse=JSON.parse(get("inverse"));
  const rootReview=JSON.parse(input.supplements.current_author_review.body);
  const rootChecks=JSON.parse(input.supplements.current_author_checks.body);
  const parentReview=JSON.parse(get("parent_peer_review"));
  const endpoint="global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion";
  const parentEndpoint="global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile";
  function publicParts(s,name) {
    const mark="theorem "+name+"\n";
    const at=s.indexOf(mark);
    if(at<0)throw Error("Missing public declaration "+name);
    const hs=at+mark.length,he=s.indexOf(" :\n",hs),ps=s.indexOf(" := by",he),end=s.lastIndexOf("\nend ");
    if(he<0||ps<0||end<ps)throw Error("Public declaration boundaries unavailable");
    return {header:s.slice(hs,he).trim(),result:s.slice(he+3,ps).trim(),proof:s.slice(ps+6,end).trim()};
  }
  const pub=publicParts(source,endpoint),old=publicParts(parent,parentEndpoint);
  const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
  function auditParts(n) {
    const block=audit.slice(starts[n],n+1<starts.length?starts[n+1]:audit.indexOf("#print axioms",starts[n]));
    const hs="example".length,he=block.indexOf(" :\n",hs),ps=block.indexOf(" :=\n",he);
    if(he<0||ps<0)throw Error("Audit boundaries unavailable");
    return {header:block.slice(hs,he).trim(),result:block.slice(he+3,ps).trim(),term:block.slice(ps+4).trim()};
  }
  const aud8=auditParts(0),aud17=auditParts(1);
  const expectedHeader="(t ell W : Nat) (d e g : Nat → Nat)\n    (hCommon : CommonFrame t ell d)\n    (hK3 : K3NotNine t ell W d e g)";
  const extra="(p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)\n    (hEleven : columnSum g W 0=11)\n    (hcU : carry (columnSum p L) L=0)\n    (hcT : carry (T (columnSum p L) L) L=0)\n    (hcR : carry (R (columnSum p L) L) L=0)\n    (hZero : columnSum g W 1=0)\n    (hGTen : columnSum g W 2=10)";
  const helperNames=["eight_center_room","eight_a_mirror","eight_a_back","eight_center_index","eight_center_back","eight_center_emission","eight_row_formulas","eight_exit_fifteen","eight_e_seven","eight_e_width","eight_e_rooms","eight_e_center_mirror","eight_e_previous_mirror","eight_e_clock","eight_twelve_carry","eight_guard_conflict","eight_strict"];
  const actualHelpers=[...C.new_helpers.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
  const sameList=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);
  const hasAll=(s,parts)=>parts.every(t=>s.includes(t));
  const apply=(s,step)=>{
    const b=U.utf8Encode(s,33554432),d=U.utf8Encode(step.delete,33554432),ins=U.utf8Encode(step.insert,33554432),at=step.at_utf8;
    if(!Number.isSafeInteger(at)||at<0||at+d.length>b.length)throw Error("Invalid UTF-8 span");
    if(!U.equalBytes(b.slice(at,at+d.length),d))throw Error("Exact deleted bytes do not match");
    const out=new Uint8Array(b.length-d.length+ins.length);
    out.set(b.slice(0,at),0);out.set(ins,at);out.set(b.slice(at+d.length),at+ins.length);
    return U.utf8Decode(out,33554432);
  };
  check("Whole frozen author input identity",()=>sameRecord(id(input.author_input.body),input.author_input.record)&&input.author_input.record.computed_git_blob==="1393877c60185d22095527de09d6de485215eb2c");
  check("All 37 inherited complete bodies authenticate",()=>Object.keys(pool).length===37&&Object.entries(pool).every(([git,w])=>sameRecord(id(w.body),w.record)&&w.record.computed_git_blob===git));
  check("Four complete supplemental bodies authenticate",()=>Object.keys(input.supplements).length===4&&Object.values(input.supplements).every(w=>sameRecord(id(w.body),w.record)));
  check("Selected source and audit match exact pinned bytes",()=>sameRecord(id(source),input.selected.source)&&sameRecord(id(audit),input.selected.audit)&&input.selected.source.computed_git_blob==="23d6a0081b4df3b99a8e5e517aaa14b580e00030"&&input.selected.audit.computed_git_blob==="a3d5d36df8cf16ac1172cce9fae51e095d0626d3");
  check("Current construction is c5407 and materializes the pair",()=>roles.construction==="c5407d4069a95890e08f6e071f3832b8fa00124c"&&C.source===source&&C.audit===audit);
  check("Legacy parent role provenance stays explicit",()=>roles.author_index==="a3020885d679340a04897b2214d19d0946df1945"&&roles.author_review==="88017904b177ef9265bd57fd95cba1fa146c7dee"&&roles.construction_packet===roles.parent_construction&&input.role_provenance.current_construction==="construction"&&input.role_provenance.no_legacy_role_relabeling===true);
  check("Late current Root author evidence is retained without rerun",()=>input.supplements.current_author_index.record.computed_git_blob==="2122b1e038075057849d4a230edd677492fd6c48"&&rootReview.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&rootReview.source_checks.invocations===1&&rootReview.source_checks.passed===37&&rootReview.source_checks.failed===0&&rootChecks.passed===37&&rootChecks.failed===0);
  check("Closed parent peer is the exact source-only receipt",()=>roles.parent_peer_index==="b498878116eefa4db76199978f7fc8df23d5430c"&&roles.parent_peer_review==="6ec645c23e7a069f24f89d15d0b1134b59277e0e"&&parentReview.status==="PASS_SOURCE_ONLY_UNCOMPILED");
  check("Source imports only the exact parent module",()=>sameList([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile"]));
  check("Original8 full public header is literal",()=>pub.header===expectedHeader&&old.header===expectedHeader&&C.header===expectedHeader);
  check("Whole parent result is retained as the first conjunct",()=>C.parent_result.trim()===old.result&&C.parent_result.trim()===PC.full_result.trim()&&pub.result===C.full_result.trim()&&pub.result.startsWith("(\n"+C.parent_result));
  check("Only the returned midpoint implication extends the selected tail",()=>C.added_result===" ∧\n        (columnSum p L j=8 → 2*j+4≤L)"&&C.new_selected_tail===C.old_selected_tail+C.added_result&&C.selected_consequence===PC.selected_consequence+C.added_result&&pub.result.includes(C.new_selected_tail));
  check("Complete public proof is preserved in construction",()=>pub.proof===C.public_proof.trim());
  check("One existing existential is obtained and the same witnesses returned",()=>hasAll(C.public_proof,["refine ⟨hParent,?_⟩","hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen","exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap","hIncoming,hLower,hUpper,hNoSix,hRemaining,hEightBound⟩"])&&(C.public_proof.match(/obtain ⟨a,N,/g)||[]).length===1);
  check("Width transport retains the exact three nongrowth inlets",()=>hasAll(C.public_proof,["simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]","have hWL : W=L := hWidth.symm.trans hWidthZero","clear hWidth\n  subst W","simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm"]));
  check("The sole copied growing balance is literal in both sources",()=>C.copies.length===1&&C.copies[0].name==="exit_growing_balance"&&C.copies[0].donor===roles.parent_source&&source.includes(C.copies[0].body)&&parent.includes(C.copies[0].body));
  check("All 17 new private helper bodies and manual assessments are complete",()=>sameList(actualHelpers,helperNames)&&source.includes(C.new_helpers)&&sameList(input.helper_assessments.map(x=>x.name),helperNames)&&input.helper_assessments.every(x=>x.status==="MANUAL_SOURCE_IMPLICATION_CHECKED_NOT_COMPILED")&&[...source.matchAll(/^private theorem /gm)].length===18);
  check("No public solver or new axiom is introduced",()=>!/\b(?:omega|aesop|native_decide|decide)\b/.test(C.public_proof)&&!/^(?:axiom|opaque)\s/m.test(source)&&!/\b(?:sorry|admit)\b/.test(source));
  check("Midpoint A reflection and incoming equality use inherited ports",()=>hasAll(C.public_proof,["rw [eight_a_mirror L j hMid] at hs","exact hs.trans (by simpa only [hEight] using hAValue)","rw [eight_a_back N L j hWidthA hMid]","exact hANextLow","simpa only [hEight,hAOutput,hABNext] using hIncoming"]));
  check("All three centered emissions use the supplied zero terminal carry",()=>hasAll(C.public_proof,["eight_center_emission u L j hu hMid hcU","eight_center_emission (T u L) L j hT hMid hcT","eight_center_emission (R u L) L j hR hMid hcR"])&&C.new_helpers.includes("folded_emission_no_overflow q L (j+1)\n    (eight_center_room L j h) hq.2.2.2.1 hz"));
  check("Current departure formulas retain all free reflected bits until fixed",()=>C.new_helpers.includes("y=17+h ∧ z=14+2*h+k ∧ w=8+4*h+2*k+n")&&hasAll(C.public_proof,["hPorts.1","hPorts.2.1","hPorts.2.2","have hGCurrent : G j=15","have hGNext : G (j+1)=10"]));
  check("The next growing E equation uses the exact original map and range",()=>hasAll(C.public_proof,["exit_growing_balance G L (j+1) hG\n      (Nat.succ_pos j) hNextL hgrow","rw [hMapE (j+1) hERoom.2.1] at hENextEquation","rw [hGLOut,hGBCurrent,hGNext,hGCurrent,hGLNext,hGBNext] at hENextEquation","eight_e_seven (E (j+1)) hENextEquation"]));
  check("Original hLater clock and canonical signature are exact",()=>hasAll(original,["110 ≤ T ∧ Canonical (orbit 196 T) D ell","T - 3 < s → s ≤ T → ∀ (f : Digits) (K : Nat)","Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0"])&&hasAll(global,["structure NongrowthRun (t L k : Nat) (d e : Nat → Nat) : Prop where","start : Canonical (orbit 196 (t - k + 1)) e L"])&&profile.includes("run : NongrowthRun t L k d e"));
  check("Selected E-zero derivation uses only the original hLater",()=>C.public_proof.includes("hLater (t-3+1) (Nat.lt_succ_self (t-3)) (eight_e_clock t hCommon.1)\n        e ell hProfile.run.start")&&!C.public_proof.includes("literal_carries"));
  check("All E symmetry indices and low-carry steps are literal",()=>hasAll(C.public_proof,["eight_e_width L ell j hEll hMid","eight_e_rooms ell j hEllMid","hE.2.2.2.1 (j+1) hERoom.2.1","eight_e_center_mirror ell j hEllMid","have hELNext : carry E (j+1)=0","have hELSecond : carry E (j+2)=0","have hELThird : carry E (j+3)=0"]));
  check("Both V emissions and bounded ordinary carry retain their premises",()=>hasAll(C.public_proof,["folded_emission_no_overflow E ell j hERoom.1 hE.2.2.2.1 hcE","have hVCurrent : V j=12","have hVNext : V (j+1)=14","carry_bounded V ell hV.2.2.1 j (Nat.le_of_lt hERoom.1)","have hVLSecond : carry V (j+2)=1"]));
  check("The original in-range guard closes at fixed7/0/2",()=>hasAll(C.public_proof,["(hProfile.three (by rfl) (j+1) hERoom.2.1).1","(carry E (j+1)+carry E (j+2))","(carry V (j+1)+carry V (j+2))","rw [hENext,hELNext,hELSecond,hVLNext,hVLSecond] at hGuardNext","exact eight_guard_conflict hGuardNext"])&&C.new_helpers.includes("private theorem eight_guard_conflict (h : DoubleLowGuard 7 0 2) : False"));
  check("The final inequality uses the existing half-width premise only",()=>C.public_proof.includes("exact eight_strict L j hHalf (hNoMidEight hEight)")&&C.new_helpers.includes("(hw : 2*j+3≤L) (hn : L≠2*j+3) :\n    2*j+4≤L"));
  check("The audit has exactly two full unspecialized examples",()=>starts.length===2&&aud8.header===expectedHeader&&aud17.header===expectedHeader+"\n    "+extra&&C.full17_binders.trim()===extra);
  check("Full8 audit result and ordered application are exact",()=>aud8.result===C.full_result.trim()&&aud8.term===endpoint+" t ell W d e g hCommon hK3");
  check("Full17 audit result and all ordered operands are exact",()=>aud17.result===C.selected_consequence.trim()&&aud17.term==="("+endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen");
  check("Audit import, namespace, and axiom query cover the selected theorem",()=>sameList([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[C.module])&&audit.includes("open "+C.namespace)&&sameList([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint]));
  check("Complete inverse has exactly2/15/15/16",()=>inverse.pair_count===2&&inverse.stage_count===15&&inverse.position_count===15&&inverse.whole_body_count===16&&inverse.pairs.length===2&&inverse.pairs.reduce((n,p)=>n+p.stages.length,0)===15&&Object.keys(inverse.pool).length===16);
  check("Every pooled intermediate body authenticates",()=>Object.entries(inverse.pool).every(([git,w])=>sameRecord(id(w.body),w.record)&&w.record.computed_git_blob===git));
  for(const pair of inverse.pairs) {
    check("Complete forward UTF-8 inverse: "+pair.role,()=>{
      let s=inverse.pool[pair.before.computed_git_blob].body;
      if(!sameRecord(id(s),pair.before))return false;
      for(const step of pair.stages) {
        if(!sameRecord(id(s),step.before))return false;
        s=apply(s,step);
        if(!sameRecord(id(s),step.after)||s!==inverse.pool[step.after.computed_git_blob].body)return false;
      }
      return sameRecord(id(s),pair.after)&&s===(pair.role==="source"?source:audit);
    });
    check("Complete reverse UTF-8 inverse: "+pair.role,()=>{
      let s=inverse.pool[pair.after.computed_git_blob].body;
      if(pair.reverse.length!==pair.stages.length)return false;
      for(let i=0;i<pair.reverse.length;i++) {
        const reverse=pair.reverse[i],forward=pair.stages[pair.stages.length-1-i];
        if(reverse.at_utf8!==forward.at_utf8||reverse.delete!==forward.insert||reverse.insert!==forward.delete)return false;
        s=apply(s,reverse);
        if(!sameRecord(id(s),forward.before))return false;
      }
      return sameRecord(id(s),pair.before)&&s===inverse.pool[pair.before.computed_git_blob].body;
    });
  }
  check("First complete pair remains the earlier3139 source and unchanged audit",()=>{
    const first=JSON.parse(get("first_complete"));
    return first.source.record.computed_git_blob==="3139b1cc6587f17eef99b1d8aac7e308d878c8e5"&&sameRecord(id(first.source.body),first.source.record)&&first.source.body===inverse.pool[first.source.record.computed_git_blob].body&&first.audit.body===audit&&sameRecord(id(first.audit.body),first.audit.record);
  });
  check("All three exact source-preparation histories remain complete",()=>hasAll(get("rw_history"),["3139b1cc6587f17eef99b1d8aac7e308d878c8e5","ff7ef05218f616897a4f14d17951f8cab6b233fe"])&&hasAll(get("width_history"),["ff7ef05218f616897a4f14d17951f8cab6b233fe","c838991f5320808b03a670cdb235b3ac118af131","clear hWidth"])&&hasAll(get("direct_zero_history"),["c838991f5320808b03a670cdb235b3ac118af131","23d6a0081b4df3b99a8e5e517aaa14b580e00030","eight_e_clock","literal_carries"]));
  check("Manual coverage and reviewer conflicts are explicit",()=>input.manual_topics.length===17&&input.helper_assessments.length===17&&input.reviewer_roles.includes("Author of the exact 5772 postdeparture parent")&&input.comparison_history.independent_invocations_before_this_input===0);
  check("Source-only boundaries and closed-gate reuse stay explicit",()=>Object.values(input.restrictions).every(v=>v===0)&&A.native_calls===0&&A.finite_search_calls===0&&A.ancestor_replays===0&&input.comparison_history.automatic_whole_replay_authorized===false);
  const passed=checks.filter(x=>x.status==="PASS").length,failed=checks.filter(x=>x.status==="FAIL").length,errors=checks.filter(x=>x.status==="ERROR").length;
  return {schema:"p196-436-zero-ten-eight-midpoint-independent-source-checks-v1",status:failed===0&&errors===0?"PASS_SOURCE_COMPARISONS_ONLY":"QUALIFIED_SOURCE_COMPARISON_FAILURE",first_invocation:true,check_count:checks.length,passed,failed,errors,checks,selected:input.selected,manual_topics:input.manual_topics.length,helper_assessments:input.helper_assessments.length,native_calls:0,finite_search_calls:0,ancestor_replays:0,author_replays:0,lean_calls:0,limitations:"Literal comparisons and manual source review do not establish Lean elaboration or native admission."};
}
