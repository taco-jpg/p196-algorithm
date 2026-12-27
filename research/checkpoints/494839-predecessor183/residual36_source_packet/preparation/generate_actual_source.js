function generateResidual36Actual(saved) {
 const pre="Terminal22Selected16ResidualThrough36";
 const ns="W20ScalarT240."+pre,prior="Terminal22Selected16ResidualThrough27";
 const binders=
  "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
  "    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n"+
  "    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n"+
  "    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n";
 const actualCode=
  "    (code : Fin 8)\n"+
  "    (hcode : code.val=\n"+
  "      highCarry (b+22) (rows.getD (b+22) []) 12+\n"+
  "        2*highCarry (b+23) (rows.getD (b+23) []) 12+\n"+
  "        4*highCarry (b+24) (rows.getD (b+24) []) 12)\n"+
  "    (hhead : (rows.getD (b+22) []).take 13∈\n"+
  "      Terminal22Selected16ResidualProjection.residualHeads)";
 let source="import P196.W20ScalarT240."+pre+"Finite\n"+
   "import P196.W20ScalarT240."+prior+"Actual\n\n"+
   "namespace "+ns+"\n"+
   "open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n"+
   "open JointChargeSupport Terminal22Preimage171Earlier\n"+
   "set_option autoImplicit false\nset_option Elab.async false\n"+
   "set_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n"+
   "theorem seedRows_index (q : List Nat) (hq : q∈seedRows) :\n"+
   "    ∃ i : Fin 6, q=seed i := by\n"+
   "  simp only [seedRows,List.mem_cons] at hq\n"+
   "  rcases hq with h0 | h1 | h2 | h3 | h4 | h5 | hnil\n";
 for(let i=0;i<6;i++)source+="  · exact ⟨⟨"+i+",by decide⟩,h"+i+"⟩\n";
 source+="  · cases hnil\n\n"+
   "/-- Nine consecutive actual edges use the same caps rows and their own\n"+
   "high inlets. The only additional tests are the retained actual guards. -/\n"+
   "theorem caps_seed_endpoint\n"+binders+
   "    (i : Fin 6)\n"+
   "    (hseed : (rows.getD (b+27) []).take 12=seed i) :\n"+
   "    (rows.getD (b+36) []).take 10∈terminalRows i := by\n"+
   "  have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards\n"+
   "    width rows hc b hb hw15 h27 h36\n"+
   "  have at27 : (rows.getD (b+27) []).take 12∈pAt27 i := by\n"+
   "    simpa only [hseed] using seed_mem i\n";
 for(let s=27;s<=35;s++){
   const k=13-Math.floor((s-21)/4),next=13-Math.floor((s+1-21)/4);
   source+="  have hg"+(s+1)+" : oneGuard "+(s+1)+" ((rows.getD (b+"+(s+1)+") []).take "+next+")=true :=\n"+
    "    guards "+(s+1)+" (by decide) (by decide)\n"+
    "  have at"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+next+"∈pAt"+(s+1)+" i := by\n"+
    "    exact caps_forest_forward_mem width rows hc b hb\n"+
    "      "+s+" (by decide) "+k+" (by decide) (by omega)\n"+
    "      (pAt"+s+" i) (pForest"+(s+1)+" i) (oneGuard "+(s+1)+") at"+s+" hg"+(s+1)+" (step"+s+" i)\n";
 }
 source+="  exact terminal_mem i _ at36\n\n"+
  "/-- Compose the previous code4/5 restriction with the new continuation\n"+
  "on the SAME actual rows. No recorded first witness is substituted. -/\n"+
  "theorem caps_residual_code_and_endpoint\n"+binders+actualCode+" :\n"+
  "    (code.val=4 ∨ code.val=5) ∧\n"+
  "      (rows.getD (b+36) []).take 10∈allTerminalRows := by\n"+
  "  have previous := "+prior+".caps_residual_code_and_endpoint\n"+
  "    width rows hc b hb hw15 h27 h36 code hcode hhead\n"+
  "  obtain ⟨i,hseed⟩ := seedRows_index _ (previous_endpoint_mem _ previous.2)\n"+
  "  have terminal := caps_seed_endpoint width rows hc b hb hw15 h27 h36 i hseed\n"+
  "  exact ⟨previous.1,terminal_mem_all i _ terminal⟩\n\n";
 const prints=["seedRows_index","caps_seed_endpoint","caps_residual_code_and_endpoint"];
 if(saved.counts.terminal_nodes===0){
  source+="/-- This exclusion depends on the exact finite empty36 certificate;\n"+
    "it preserves every actual code and original guard premise. -/\n"+
    "theorem caps_residual_impossible\n"+binders+actualCode+" : False := by\n"+
    "  have result := caps_residual_code_and_endpoint width rows hc b hb hw15\n"+
    "    h27 h36 code hcode hhead\n"+
    "  have impossible : (rows.getD (b+36) []).take 10∈([] : List (List Nat)) := by\n"+
    "    simpa only [allTerminalRows_empty] using result.2\n"+
    "  cases impossible\n\n";
  prints.push("caps_residual_impossible");
 }
 for(const n of prints)source+="#print axioms "+n+"\n";
 source+="end "+ns+"\n";
 return {module:"P196.W20ScalarT240."+pre+"Actual",text:source,prints,
  data_only:"Source rendering from the terminal count only; no physical arithmetic evaluated."};
}
