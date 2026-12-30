function buildZ3Sources(data) {
  const out={};
  const ns="W20ScalarT240";
  const prefix=data.source_prefix;
  const list=q=>"["+q.join(",")+"]";
  function tree(xs){if(xs.length===0)return ".empty";const m=Math.floor(xs.length/2);return "(.node "+tree(xs.slice(0,m))+" "+list(xs[m])+" "+tree(xs.slice(m+1))+")";}
  const stages=data.guarded_stages;
  const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n";
  let levels="import P196.W20ScalarT240.PrefixTreeMembership\nimport P196.W20ScalarT240.HeadDomains\n\nnamespace "+ns+".Terminal20TwelfthThreeLevels\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\n"+opts+"\n";
  levels+="/-- Only the existing head domain, original phase27 inequality, and original phase36 fifth15 are imposed. -/\n";
  levels+="def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  (decide (headDigit q ∈ headDomain s) &&\n  (if s = 27 then decide (q.getD 6 0 ≠ 10) else true)) &&\n  (if s = 36 then decide (q.getD 4 0 = 15) else true)\n\n";
  for(const st of stages){levels+="def tree"+st.phase+" : PrefixTree := "+tree(st.states)+"\n\ndef at"+st.phase+" : List (List Nat) := members tree"+st.phase+"\n\n";}
  levels+="/-- The original terminal guard has no surviving saved successor. -/\ndef tree36 : PrefixTree := .empty\n\ndef at36 : List (List Nat) := members tree36\n\n";
  levels+="theorem seedCover : ∀ v : Fin 19,\n    contains ("+list(prefix)+" ++ [v.val]) tree20 = true := by\n  decide +kernel\n\n#print axioms seedCover\nend "+ns+".Terminal20TwelfthThreeLevels\n";
  out["Terminal20TwelfthThreeLevels.lean.txt"]=levels;
  const chunks=[];
  for(const st of stages){
    const s=st.phase,parts=[];for(let i=0;i<st.states.length;i+=8)parts.push(st.states.slice(i,i+8));chunks.push({phase:s,source_count:st.states.length,parts:parts.map((p,i)=>({name:"part"+String(i).padStart(3,"0"),start:8*i,count:p.length,rows:p}))});
    const mod="Terminal20TwelfthThreeStep"+s;
    let src="import P196.W20ScalarT240.Terminal20TwelfthThreeLevels\n\nnamespace "+ns+"."+mod+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership Terminal20TwelfthThreeLevels\n"+opts+"\n";
    for(const [i,p]of parts.entries()){
      const name="part"+String(i).padStart(3,"0");
      src+="private def "+name+" : List (List Nat) :=\n  ["+p.map(list).join(",\n   ")+"]\n\n";
      src+="private theorem "+name+"_step : treeStepClaim "+s+" "+name+" tree"+(s+1)+" (targetGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
    }
    const names=parts.map((_,i)=>"part"+String(i).padStart(3,"0"));
    const joined=names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,"");
    const proof=names.map(n=>n+"_step c").reduceRight((a,n)=>a?"⟨"+n+", "+a+"⟩":n,"");
    src+="theorem step"+s+" : treeStepClaim "+s+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+") := by\n";
    src+="  have partition : at"+s+" = "+joined+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+proof+"\n\n#print axioms step"+s+"\nend "+ns+"."+mod+"\n";
    out[mod+".lean.txt"]=src;
  }
  let support=stages.map(s=>"import P196.W20ScalarT240.Terminal20TwelfthThreeStep"+s.phase).join("\n")+"\n\nnamespace "+ns+".Terminal20TwelfthThreeSupport\nopen PrefixTreeMembership Terminal20TwelfthThreeLevels\n"+opts+"\n";
  for(const st of stages){const s=st.phase;support+="theorem step"+s+" : treeStepClaim "+s+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+") :=\n  Terminal20TwelfthThreeStep"+s+".step"+s+"\n\n";}
  support+=stages.map(s=>"#print axioms step"+s.phase).join("\n")+"\nend "+ns+".Terminal20TwelfthThreeSupport\n";
  out["Terminal20TwelfthThreeSupport.lean.txt"]=support;
  let actual="import P196.W20ScalarT240.Terminal20TwelfthThreeSupport\nimport P196.W20ScalarT240.Terminal20TwelveWidthTwelve\nimport P196.W20ScalarT240.Terminal20LowTwelveSources\n\nnamespace "+ns+".Terminal20TwelveTwelfthThreeCut\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen Terminal20TwelfthThreeLevels Terminal20TwelfthThreeSupport\nopen Terminal20ThreeFiveFourteenLowCoreSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 100000\n\n";
  actual+="private theorem width_thirteen_of_twelve_ne (width : Nat)\n    (hle : 12 ≤ width) (hne : width ≠ 12) : 13 ≤ width := by\n  omega\n\n";
  actual+="/-- Same actual rows, with the thirteenth coefficient and every inward carry retained. -/\ntheorem caps_phase20_three_prefix_impossible\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw13 : 13 ≤ width)\n    (h20 : (rows.getD (b+20) []).take 12 = "+list(prefix)+")\n    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)\n    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) : False := by\n";
  actual+="  let Q (s : Nat) := rows.getD (b+s) []\n  change (Q 20).take 12 = "+list(prefix)+" at h20\n  change (Q 27).getD 6 0 ≠ 10 at h27\n  change (Q 36).getD 4 0 = 15 at h36\n";
  for(const k of [12,11,10,9])actual+="  have hw"+k+" : "+k+" ≤ width := Nat.le_trans (by decide : "+k+" ≤ 13) hw13\n";
  actual+="  have hlen (s : Nat) (hs : s ≤ 36) : (Q s).length = width :=\n    (caps_head_data width rows hc (b+s)\n      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length\n";
  actual+="  have crop (s k j : Nat) (hs : s ≤ 36) (hk : k ≤ width) (hj : j < k) :\n      ((Q s).take k).getD j 0 = (Q s).getD j 0 := by\n    exact (retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj\n";
  actual+="  have actualHead (s k : Nat) (hs : s ≤ 36) (hk0 : 0 < k) (hk : k ≤ width)\n      (ports : headDomain (b+s) = headDomain s) :\n      headDigit ((Q s).take k) ∈ headDomain s := by\n    unfold headDigit\n    rw [crop s k 0 hs hk hk0]\n    have original := caps_head_domain width rows hc (b+s)\n      (by rcases hb with rfl | rfl | rfl <;> omega)\n    change (Q s).getD 0 0 ∈ headDomain (b+s) at original\n    rw [ports] at original\n    exact original\n";
  for(let s=21;s<=36;s++){
    const k=s===36?9:stages.find(x=>x.phase===s).states[0].length;
    actual+="  have head"+s+" : headDigit ((Q "+s+").take "+k+") ∈ headDomain "+s+" :=\n    actualHead "+s+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n";
    actual+="  have guard"+s+" : targetGuard "+s+" ((Q "+s+").take "+k+") = true := by\n";
    if(s===27){actual+="    have seventh : ((Q 27).take "+k+").getD 6 0 ≠ 10 := by\n      rw [crop 27 "+k+" 6 (by decide) hw"+k+" (by decide)]\n      exact h27\n    change (decide (headDigit ((Q 27).take "+k+") ∈ headDomain 27) &&\n      decide (((Q 27).take "+k+").getD 6 0 ≠ 10)) && true = true\n    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using And.intro head27 seventh\n";}
    else if(s===36){actual+="    have fifth : ((Q 36).take 9).getD 4 0 = 15 := by\n      rw [crop 36 9 4 (by decide) hw9 (by decide)]\n      exact h36\n    change (decide (headDigit ((Q 36).take 9) ∈ headDomain 36) && true) &&\n      decide (((Q 36).take 9).getD 4 0 = 15) = true\n    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using And.intro head36 fifth\n";}
    else actual+="    change (decide (headDigit ((Q "+s+").take "+k+") ∈ headDomain "+s+") && true) && true = true\n    simpa only [Bool.and_true, decide_eq_true_eq] using head"+s+"\n";
  }
  actual+="  let v := (Q 20).getD 12 0\n  have prefix13 : (Q 20).take 13 = "+list(prefix)+" ++ [v] := by\n    simpa only [h20] using take_succ_getD (Q 20) 12\n      (by rw [hlen 20 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 12 < 13) hw13)\n";
  actual+="  let inward := (norm ((Q 20).drop 13).reverse (scalarCarry (b+20))).2\n  have edge := caps_window_partial_edge width rows hc b hb 20 (by decide)\n    13 (by decide) hw13\n  have bounded := partial_bounds 20 ((Q 20).take 13) ((Q 21).take 12) inward edge\n  have hv : v ≤ 18 := bounded.1 v (by rw [prefix13]; simp)\n  let V : Fin 19 := ⟨v, Nat.lt_succ_of_le hv⟩\n  have reach20 : (Q 20).take 13 ∈ at20 := by\n    rw [prefix13]\n    exact contains_mem _ _ (seedCover V)\n";
  for(const st of stages){const s=st.phase,k=st.states[0].length,nextK=s===35?9:stages.find(x=>x.phase===s+1).states[0].length;actual+="  have reach"+(s+1)+" : (Q "+(s+1)+").take "+nextK+" ∈ at"+(s+1)+" := by\n    exact caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+k+" (by decide) hw"+k+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+")\n      reach"+s+" guard"+(s+1)+" step"+s+"\n";}
  actual+="  simpa only [at36, tree36, members, List.not_mem_nil] using reach36\n\n";
  actual+="/-- The original LOW/N12 contract excludes twelfth coefficient3.\nWidth13 is derived only inside that contrary case from the accepted scalar tail. -/\ntheorem caps_phase20_low_twelve_twelfth_not_three\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw11 : 11 ≤ width)\n    (h20 : (rows.getD (b+20) []).take 4 = [12,15,9,3])\n    (hA : (rows.getD (b+20) []).getD 4 0 = 3)\n    (hB : (rows.getD (b+20) []).getD 5 0 = 5 ∨\n      (rows.getD (b+20) []).getD 5 0 = 14)\n    (hC : (rows.getD (b+20) []).getD 6 0 = 2 ∨\n      (rows.getD (b+20) []).getD 6 0 = 11)\n    (hD : (rows.getD (b+20) []).getD 7 0 = 7 ∨\n      (rows.getD (b+20) []).getD 7 0 = 16)\n    (h18 : (rows.getD (b+18) []).take 4 = [1,15,12,8])\n    (hN : (rows.getD (b+20) []).getD 8 0 = 15)\n    (h21 : (rows.getD (b+21) []).getD 8 0 = 12)\n    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)\n    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) :\n    (rows.getD (b+20) []).getD 11 0 ≠ 3 := by\n";
  actual+="  have origin := Terminal20TwelveFiveOneForced.caps_phase20_low_twelve_five_one_forced\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36\n  have hV5 : (rows.getD (b+21) []).getD 9 0 = 5 := congrArg Prod.fst origin\n  have hw12 := Terminal20TwelveWidthTwelve.caps_phase20_low_twelve_five_width_twelve\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5\n  have back := Terminal20TwelveFiveBackward.caps_phase20_low_twelve_five_backward\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5\n  intro h3\n  have not12 : width ≠ 12 := by\n    intro hwidth\n    have tail := caps_scalar_tail width rows hc (b+20)\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n    rw [hwidth] at tail\n    change (rows.getD (b+20) []).getD 11 0 = scalar (b+20) at tail\n    have different : (3 : Nat) ≠ scalar (b+20) := by\n      rcases hb with rfl | rfl | rfl <;> decide\n    exact different (h3.symm.trans tail)\n  have hw13 : 13 ≤ width := width_thirteen_of_twelve_ne width hw12 not12\n  have hlen : (rows.getD (b+20) []).length = width :=\n    (caps_head_data width rows hc (b+20)\n      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length\n  have prefix12 : (rows.getD (b+20) []).take 12 = "+list(prefix)+" := by\n    simpa only [back.1, h3] using take_succ_getD (rows.getD (b+20) []) 11\n      (by rw [hlen]; exact Nat.lt_of_lt_of_le (by decide : 11 < 12) hw12)\n  exact caps_phase20_three_prefix_impossible width rows hc b hb hw13 prefix12 h27 h36\n\n#print axioms width_thirteen_of_twelve_ne\n#print axioms caps_phase20_three_prefix_impossible\n#print axioms caps_phase20_low_twelve_twelfth_not_three\nend "+ns+".Terminal20TwelveTwelfthThreeCut\n";
  out["Terminal20TwelveTwelfthThreeCut.lean.txt"]=actual;
  return {files:out,chunks};
}
