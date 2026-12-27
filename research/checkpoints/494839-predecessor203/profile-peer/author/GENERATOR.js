function buildLive118ProfileSources(literalDraft) {
  const base = "Terminal22Selected16Live118Profile";
  const ns = "W20ScalarT240." + base;
  const dir = "source/P196/W20ScalarT240/";
  const files = [];
  function add(suffix, text) {
    files.push({path: dir + base + suffix + ".lean.txt", module: "P196.W20ScalarT240." + base + suffix, text});
  }
  function header(imports) {
    return imports.map(x => "import P196.W20ScalarT240." + x).join("\n") +
      "\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 10000\n\nnamespace " + ns + "\n\nopen ExceptionalPrefix\n\n";
  }
  function footer(prints) {
    return "\n" + prints.map(n => "#print axioms " + n).join("\n") + "\n\nend " + ns + "\n";
  }
  const oldComment = "/-- Literal projection of the retained original graph. These declarations do not\nby themselves assert realizability by actual rows. The actual forward/backward\nbridge is the outstanding obligation retained with this checkpoint. -/";
  const newComment = "/-- Exact literal projection of the retained original graph. Realizability is not\nasserted by these definitions; the companion finite and actual modules prove\nthe complete forward/backward implications for the SAME actual rows. -/";
  if (literalDraft !== undefined) {
    if (literalDraft.split(oldComment).length !== 2) throw Error("Expected one exact retained draft comment");
    add("Data", literalDraft.replace(oldComment, newComment));
  }
  const support = `def nextPrefix (s : Nat) (q : List Nat) (c : Nat) : List Nat :=
  (partialRaw s q c).drop (advance s)

def actualInward (rows : List (List Nat)) (b s k : Nat) : Nat :=
  (norm ((rows.getD (b + s) []).drop k).reverse (scalarCarry (b + s))).2

def forwardClaim (s : Nat) (srcs dsts : List (List Nat)) : Prop :=
  ∀ c : Fin 2, srcs.all (fun q => decide (
    partialEdgeB s q (nextPrefix s q c.val) c.val = true →
    LatePrefixTransport.headGuard (s + 1) (nextPrefix s q c.val) = true →
    nextPrefix s q c.val ∈ dsts)) = true

def backwardClaim (s : Nat) (srcs liveHere liveNext : List (List Nat))
    (edgeRows : List (List Nat × Nat × List Nat)) : Prop :=
  ∀ c : Fin 2, srcs.all (fun q => decide (
    partialEdgeB s q (nextPrefix s q c.val) c.val = true →
    nextPrefix s q c.val ∈ liveNext →
    q ∈ liveHere ∧ (q, c.val, nextPrefix s q c.val) ∈ edgeRows)) = true

theorem caps_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs0 : 53 ≤ s) (hs1 : s ≤ 78)
    (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width)
    (hnext0 : 0 < k - advance s)
    (srcs dsts : List (List Nat))
    (hsrc : (rows.getD (b + s) []).take k ∈ srcs)
    (hstep : forwardClaim s srcs dsts) :
    (rows.getD (b + (s + 1)) []).take (k - advance s) ∈ dsts := by
  exact LatePrefixTransport.caps_late_guarded_forward_mem
    width rows hc b hb s hs0 hs1 k hk0 hkw srcs dsts
    (LatePrefixTransport.headGuard (s + 1)) hsrc
    (LatePrefixTransport.caps_late_head_guard width rows hc b hb
      (s + 1) (by omega) (by omega) (k - advance s) hnext0)
    hstep

/-- The returned edge uses the SAME actual omitted-suffix carry at b+s. -/
theorem caps_backward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs0 : 53 ≤ s) (hs1 : s ≤ 78)
    (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width)
    (srcs liveHere liveNext : List (List Nat))
    (edgeRows : List (List Nat × Nat × List Nat))
    (hsrc : (rows.getD (b + s) []).take k ∈ srcs)
    (hnext : (rows.getD (b + (s + 1)) []).take (k - advance s) ∈ liveNext)
    (hstep : backwardClaim s srcs liveHere liveNext edgeRows) :
    (rows.getD (b + s) []).take k ∈ liveHere ∧
      ((rows.getD (b + s) []).take k, actualInward rows b s k,
        (rows.getD (b + (s + 1)) []).take (k - advance s)) ∈ edgeRows := by
  let inward := actualInward rows b s k
  have he := LatePrefixTransport.caps_late_partial_edge
    width rows hc b hb s hs0 hs1 k hk0 hkw
  have hf := ActualPrefixForward.partial_edge_forward s _ _ inward he
  let c : Fin 2 := ⟨inward, Nat.lt_succ_of_le hf.1⟩
  have certificate := of_decide_eq_true
    (List.all_eq_true.mp (hstep c) _ hsrc)
  rw [hf.2] at he hnext ⊢
  exact certificate he hnext
`;
  add("Support", header([base + "Data"]) + support + footer(["caps_forward", "caps_backward"]));
  for (const [lo, hi] of [[53,56],[57,60],[61,64],[65,68]]) {
    let body = ""; const prints = [];
    for (let s=lo;s<=hi;s++) {
      body += `theorem forward${s} : forwardClaim ${s} reachable${s} reachable${s+1} := by\n  unfold forwardClaim\n  decide\n\ntheorem backward${s} :\n    backwardClaim ${s} reachable${s} live${s} live${s+1} edges${s} := by\n  unfold backwardClaim\n  decide\n\n`;
      prints.push("forward"+s, "backward"+s);
    }
    add("Finite"+lo+"_"+hi, header([base+"Support"]) + body + footer(prints));
  }
  const depth = s => 13 - Math.floor((s - 21) / 4);
  let actual = `theorem caps_profile_and_carries
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw5 : 5 ≤ width)
    (h53 : (rows.getD (b + 53) []).take 5 = [12,14,12,6,9]) :
    (rows.getD (b + 54) []).take 5 = [5,10,5,14,9] ∧
    (rows.getD (b + 55) []).take 5 = [7,6,6,10,4] ∧
    (rows.getD (b + 56) []).take 5 = [14,12,13,0,9] ∧
    (rows.getD (b + 58) []).take 4 = [16,14,9,1] ∧
    actualInward rows b 53 5 = 1 ∧
    actualInward rows b 54 5 = 0 ∧
    actualInward rows b 55 5 = 0 ∧
    actualInward rows b 56 5 = 1 ∧
    actualInward rows b 57 4 = 1 := by
  have r53 : (rows.getD (b + 53) []).take 5 ∈ reachable53 := by
    simpa only [reachable53, List.mem_cons, List.not_mem_nil, or_false] using h53
`;
  for (let s=53;s<=68;s++) {
    actual += `  have r${s+1} : (rows.getD (b + ${s+1}) []).take ${depth(s+1)} ∈ reachable${s+1} :=\n    caps_forward width rows hc b hb ${s} (by decide) (by decide)\n      ${depth(s)} (by decide) (by omega) (by decide)\n      reachable${s} reachable${s+1} r${s} forward${s}\n`;
  }
  actual += `  have l69 : (rows.getD (b + 69) []).take 1 ∈ live69 := by\n    simpa only [reachable69, live69] using r69\n`;
  for (let s=68;s>=53;s--) {
    const nxt = s===68 ? "l69" : "back"+(s+1)+".1";
    actual += `  have back${s} := caps_backward width rows hc b hb ${s} (by decide) (by decide)\n    ${depth(s)} (by decide) (by omega) reachable${s} live${s} live${s+1} edges${s}\n    r${s} ${nxt} backward${s}\n`;
  }
  for (const [s,k,row] of [[54,5,"[5,10,5,14,9]"],[55,5,"[7,6,6,10,4]"],[56,5,"[14,12,13,0,9]"],[58,4,"[16,14,9,1]"]]) {
    actual += `  have p${s} : (rows.getD (b + ${s}) []).take ${k} = ${row} := by\n    simpa only [live${s}, List.mem_cons, List.not_mem_nil, or_false] using back${s}.1\n`;
  }
  actual += `  exact ⟨p54, p55, p56, p58,\n    edge53_inlet _ _ _ back53.2, edge54_inlet _ _ _ back54.2,\n    edge55_inlet _ _ _ back55.2, edge56_inlet _ _ _ back56.2,\n    edge57_inlet _ _ _ back57.2⟩\n\ntheorem caps_root118_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw6 : 6 ≤ width)
    (h53 : (rows.getD (b + 53) []).take 5 = [12,14,12,6,9]) : False := by
  have hp := caps_profile_and_carries width rows hc b hb (by omega) h53
  exact Terminal22Selected16Live118Obstruction.caps_profile54_58_excluded
    width rows hc b hb hw6 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
`;
  const imps = [[53,56],[57,60],[61,64],[65,68]].map(([lo,hi])=>base+"Finite"+lo+"_"+hi);
  imps.push("Terminal22Selected16Live118ObstructionActual");
  add("Actual", header(imps) + actual + footer(["caps_profile_and_carries","caps_root118_excluded"]));
  return {files, draftCommentInverse:{before:oldComment,after:newComment}, operations:{transition_evaluations:0,guard_evaluations:0,query_invocations:0,native_invocations:0}};
}
