function generateThirteenFifteenZero(subgraph) {
  if (subgraph.schema !== "p196-phase36-fifteen-zero-one-extension-saved-subgraph-v1")
    throw new Error("Wrong saved subgraph");
  if (subgraph.transition_evaluations !== 0 || subgraph.seed_count !== 19)
    throw new Error("Wrong source selection boundary");
  const levels = subgraph.stages;
  const compact = q => "[" + q.join(",") + "]";
  const list = qs => "[" + qs.map(compact).join(",") + "]";
  if (levels.length !== 10 || levels[0].phase !== 36 || levels[9].phase !== 45)
    throw new Error("Wrong source horizon");
  let finite = "import P196.W20ScalarT240.ActualPrefixForward\n" +
    "import P196.W20ScalarT240.Terminal53Caps\n\n" +
    "namespace W20ScalarT240.Terminal36ThirteenFifteenZeroFinite\n" +
    "open ExceptionalPrefix PrefixWindow45 ActualPrefixForward\n" +
    "set_option autoImplicit false\nset_option Elab.async false\n" +
    "set_option maxHeartbeats 2000000\nset_option maxRecDepth 10000\n\n" +
    "/-! Literal lists selected only from the already retained one-cell graph.\n" +
    "All nineteen possible eighth coefficients are included. The first eight\n" +
    "steps use both inward bits without filtering. The final guard is the SAME\n" +
    "actual phase45 terminal profile. No transition is recomputed by this\n" +
    "source generator; the following certificates await Lean checking. -/\n\n";
  for (const x of levels)
    finite += "def at" + x.phase + " : List (List Nat) :=\n  " + list(x.states) + "\n\n";
  finite += "theorem seed_cover : ∀ d : Fin 19,\n" +
    "    [13,17,3,1,13,15,0,d.val] ∈ at36 := by\n  decide +kernel\n\n";
  for (let s = 36; s < 44; ++s) {
    const next = levels.find(x => x.phase === s + 1);
    finite += "theorem step" + s + " : ∀ c : Fin 2,\n" +
      "    at" + s + ".all (fun q => decide (forwardPrefix " + s +
      " q c.val " + next.states[0].length + " ∈ at" + (s + 1) +
      ")) = true := by\n  decide +kernel\n\n";
  }
  finite += "theorem step44 : ∀ c : Fin 2,\n" +
    "    at44.all (fun q => decide (\n" +
    "      (true : Bool) = true →\n" +
    "      partialEdgeB 44 q ((partialRaw 44 q c.val).drop (advance 44)) c.val = true →\n" +
    "      decide (((partialRaw 44 q c.val).drop (advance 44)).take 4 ∈\n" +
    "        Terminal53.terminalDomain 45) = true →\n" +
    "      (partialRaw 44 q c.val).drop (advance 44) ∈ at45)) = true := by\n" +
    "  decide +kernel\n\n" +
    "theorem final_projection :\n" +
    "    at45.all (fun q => decide (q.take 4 = [4,5,10,9])) = true := by\n" +
    "  decide +kernel\n\n";
  for (const n of ["seed_cover",...Array.from({length:9},(_,i)=>"step"+(36+i)),"final_projection"])
    finite += "#print axioms " + n + "\n";
  finite += "end W20ScalarT240.Terminal36ThirteenFifteenZeroFinite\n";

  let actual = "import P196.W20ScalarT240.Terminal36ThirteenFifteenZeroFinite\n" +
    "import P196.W20ScalarT240.Terminal45TenNineCut\n" +
    "import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport\n\n" +
    "namespace W20ScalarT240.Terminal36ThirteenFifteenZeroCut\n" +
    "open ExceptionalPrefix PrefixWindow45 ActualPrefixForward ActualPrefixGuardedForward\n" +
    "open Terminal36ThirteenFifteenZeroFinite\n" +
    "set_option autoImplicit false\nset_option Elab.async false\n" +
    "set_option maxHeartbeats 2000000\nset_option maxRecDepth 10000\n\n" +
    "/-- The observed seven-prefix already forces the eighth source position:\n" +
    "width seven would identify its final zero with a nonzero scalar tail. -/\n" +
    "theorem caps_phase36_thirteen_fifteen_zero_width_eight\n" +
    "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n" +
    "    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)\n" +
    "    (h36 : (rows.getD (b+36) []).take 7 = [13,17,3,1,13,15,0]) :\n" +
    "    8 ≤ width := by\n" +
    "  have ht : b+36 < 240 := by rcases hb with rfl | rfl | rfl <;> decide\n" +
    "  have hlen : (rows.getD (b+36) []).length = width :=\n" +
    "    (caps_head_data width rows hc (b+36) ht).source_length\n" +
    "  have hprefixlen : ((rows.getD (b+36) []).take 7).length = 7 :=\n" +
    "    congrArg List.length h36\n" +
    "  simp only [List.length_take] at hprefixlen\n" +
    "  have hw7 : 7 ≤ width := by omega\n" +
    "  have hne : width ≠ 7 := by\n" +
    "    intro hw\n" +
    "    have hlen7 : (rows.getD (b+36) []).length = 7 := hlen.trans hw\n" +
    "    have full : (rows.getD (b+36) []).take 7 = rows.getD (b+36) [] := by\n" +
    "      rw [← hlen7]\n      exact List.take_length\n" +
    "    have value : (rows.getD (b+36) []).getD 6 0 = 0 :=\n" +
    "      congrArg (fun q : List Nat => q.getD 6 0) (full.symm.trans h36)\n" +
    "    have tail := caps_scalar_tail width rows hc (b+36) ht\n" +
    "    rw [hw] at tail\n" +
    "    change (rows.getD (b+36) []).getD 6 0 = scalar (b+36) at tail\n" +
    "    have different : (0 : Nat) ≠ scalar (b+36) := by\n" +
    "      rcases hb with rfl | rfl | rfl <;> decide\n" +
    "    exact different (value.symm.trans tail)\n" +
    "  omega\n\n" +
    "/-- A generic original-cap exclusion of this one phase36 seven-prefix.\n" +
    "The eighth coefficient and every inward carry come from the same actual\n" +
    "rows. The terminal contradiction reuses the official TenNineCut object;\n" +
    "there is no N12, phase27, or fifth-fifteen premise. -/\n" +
    "theorem caps_phase36_thirteen_fifteen_zero_impossible\n" +
    "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n" +
    "    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)\n" +
    "    (h36 : (rows.getD (b+36) []).take 7 = [13,17,3,1,13,15,0]) : False := by\n" +
    "  have hw := caps_phase36_thirteen_fifteen_zero_width_eight width rows hc b hb h36\n" +
    "  have ht : b+36 < 240 := by rcases hb with rfl | rfl | rfl <;> decide\n" +
    "  have hlen : (rows.getD (b+36) []).length = width :=\n" +
    "    (caps_head_data width rows hc (b+36) ht).source_length\n" +
    "  let d := (rows.getD (b+36) []).getD 7 0\n" +
    "  have h8 : (rows.getD (b+36) []).take 8 = [13,17,3,1,13,15,0,d] := by\n" +
    "    have h := Terminal20ThreeFiveFourteenLowCoreSupport.take_succ_getD\n" +
    "      (rows.getD (b+36) []) 7 (by omega)\n" +
    "    simpa only [h36, d, List.cons_append, List.nil_append] using h\n" +
    "  have he := caps_window_partial_edge width rows hc b hb 36 (by decide) 8 (by decide) hw\n" +
    "  have bounded := Terminal20ThreeFiveFourteenLowCoreSupport.partial_bounds 36 _ _ _ he\n" +
    "  have hd : d ≤ 18 := bounded.1 d (by rw [h8]; simp)\n" +
    "  have hm36 : (rows.getD (b+36) []).take 8 ∈ at36 := by\n" +
    "    rw [h8]\n" +
    "    exact seed_cover ⟨d, by omega⟩\n";
  for (let s=36;s<44;++s) {
    const k=levels.find(x=>x.phase===s).states[0].length;
    const r=levels.find(x=>x.phase===s+1).states[0].length;
    actual += "  have hm"+(s+1)+" := caps_forward_mem width rows hc b hb\n"+
      "    "+s+" (by decide) "+k+" (by decide) (by omega) "+
      r+" (by decide) at"+s+" at"+(s+1)+" hm"+s+" step"+s+"\n";
  }
  actual += "  have profile := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb\n" +
    "  have terminal45 := profile 45 (by decide) (by decide)\n" +
    "  change (rows.getD (b+45) []).take 4 ∈ Terminal53.terminalDomain 45 at terminal45\n" +
    "  have guard45 : decide (((rows.getD (b+45) []).take 5).take 4 ∈\n" +
    "      Terminal53.terminalDomain 45) = true := by\n" +
    "    apply decide_eq_true\n" +
    "    simpa only [List.take_take, Nat.min_eq_left (by decide : 4 ≤ 5)] using terminal45\n" +
    "  have hm45 := caps_guarded_forward_mem width rows hc b hb\n" +
    "    44 (by decide) 6 (by decide) (by omega) at44 at45\n" +
    "    (fun _ _ => true) (fun q => decide (q.take 4 ∈ Terminal53.terminalDomain 45))\n" +
    "    hm44 rfl guard45 step44\n" +
    "  have projected := of_decide_eq_true (List.all_eq_true.mp final_projection _ hm45)\n" +
    "  have h45 : (rows.getD (b+45) []).take 4 = [4,5,10,9] := by\n" +
    "    simpa only [List.take_take, Nat.min_eq_left (by decide : 4 ≤ 5)] using projected\n" +
    "  exact Terminal45TenNineCut.caps_phase45_ten_nine_impossible width rows hc b hb h45\n\n" +
    "#print axioms caps_phase36_thirteen_fifteen_zero_width_eight\n" +
    "#print axioms caps_phase36_thirteen_fifteen_zero_impossible\n" +
    "end W20ScalarT240.Terminal36ThirteenFifteenZeroCut\n";
  return {finite,actual};
}
