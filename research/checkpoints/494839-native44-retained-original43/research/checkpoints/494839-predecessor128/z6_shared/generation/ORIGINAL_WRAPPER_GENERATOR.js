function buildZ6Wrapper(){
 return `theorem caps_phase20_low_twelve_twelfth_not_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw11 : 11 ≤ width)
    (h20 : (rows.getD (b+20) []).take 4 = [12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0 = 3)
    (hB : (rows.getD (b+20) []).getD 5 0 = 5 ∨
      (rows.getD (b+20) []).getD 5 0 = 14)
    (hC : (rows.getD (b+20) []).getD 6 0 = 2 ∨
      (rows.getD (b+20) []).getD 6 0 = 11)
    (hD : (rows.getD (b+20) []).getD 7 0 = 7 ∨
      (rows.getD (b+20) []).getD 7 0 = 16)
    (h18 : (rows.getD (b+18) []).take 4 = [1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0 = 15)
    (h21 : (rows.getD (b+21) []).getD 8 0 = 12)
    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)
    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) :
    (rows.getD (b+20) []).getD 11 0 ≠ 6 := by
  have origin := Terminal20TwelveFiveOneForced.caps_phase20_low_twelve_five_one_forced
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  have hV5 : (rows.getD (b+21) []).getD 9 0=5 := congrArg Prod.fst origin
  have hw12 := Terminal20TwelveWidthTwelve.caps_phase20_low_twelve_five_width_twelve
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5
  have back := Terminal20TwelveFiveBackward.caps_phase20_low_twelve_five_backward
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5
  have surviving := Terminal20TwelvePhase45Survivor.caps_phase20_low_twelve_correlated_survivor
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  rcases surviving with ⟨_,_,h3615,h360,h37,h45,h49,h536⟩
  intro h6
  have not12 : width≠12 := by
    intro hwidth
    have tail := caps_scalar_tail width rows hc (b+20)
      (base_phase_lt240 b 20 hb (by decide))
    rw [hwidth] at tail
    change (rows.getD (b+20) []).getD 11 0=scalar (b+20) at tail
    have different : (6 : Nat)≠scalar (b+20) := by
      rcases hb with rfl | rfl | rfl <;> decide
    exact different (h6.symm.trans tail)
  have hw13 : 13≤width := width_successor_of_ne 12 width hw12 not12
  let Q (s : Nat) := rows.getD (b+s) []
  let v := (Q 20).getD 12 0
  have hlen (s : Nat) (hs : s≤53) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length
  have prefix12 : (Q 20).take 12=[12,15,9,3,3,14,2,16,15,15,9,6] := by
    simpa only [back.1,h6] using take_succ_getD (Q 20) 11
      (by rw [hlen 20 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 11<12) hw12)
  have prefix13 : (Q 20).take 13=source20 v := by
    simpa only [prefix12,source20] using take_succ_getD (Q 20) 12
      (by rw [hlen 20 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 12<13) hw13)
  let inward13 := (norm ((Q 20).drop 13).reverse (scalarCarry (b+20))).2
  have edge13 := caps_window_partial_edge width rows hc b hb 20 (by decide)
    13 (by decide) hw13
  change partialEdgeB 20 ((Q 20).take 13) ((Q 21).take 12) inward13=true at edge13
  have bounds13 := partial_bounds _ _ _ _ edge13
  have vmem : v∈(Q 20).take 13 := by
    rw [prefix13]
    simp [source20]
  let V : Fin 19 := ⟨v,Nat.lt_succ_of_le (bounds13.1 v vmem)⟩
  let C : Fin 2 := ⟨inward13,Nat.lt_succ_of_le bounds13.2⟩
  have eq13 : (Q 21).take 12=
      (partialRaw 20 (source20 V.val) C.val).drop (advance 20) := by
    simpa only [prefix13] using (partial_edge_forward 20 _ _ _ edge13).2
  have image13 :
      (Q 21).take 12=core21 ++ [((Q 21).take 12).getD 11 0] ∧
      ((Q 21).take 12).getD 11 0∈[6,7,8,9,10,11,12,13,14,15,16] := by
    rw [eq13]
    exact shortImage V C
  have crop11 : ((Q 21).take 12).getD 11 0=(Q 21).getD 11 0 :=
    (retainedLowTenth% getD_take_before) (Q 21) 12 11
      (by rw [hlen 21 (by decide)]; exact hw12) (by decide)
  rw [crop11] at image13
  let w := (Q 21).getD 11 0
  have edge21 := caps_window_partial_edge width rows hc b hb 21 (by decide)
    12 (by decide) hw12
  have bounds21 := partial_bounds _ _ _ _ edge21
  have wmem : w∈(Q 21).take 12 := by
    rw [image13.1]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let W : Fin 19 := ⟨w,Nat.lt_succ_of_le (bounds21.1 w wmem)⟩
  have wgood : w∈goodShort := by
    by_cases hg : w∈goodShort
    · exact hg
    · exact False.elim (caps_phase21_six_bad_twelfth_impossible
        width rows hc b hb hw12 W image13.1 image13.2 hg h27 h36 h3615 h360)
  have sourceChoice : v∈sourceChoices := by
    apply shortSource V C
    rw [←eq13,crop11]
    exact wgood
  have not13 : width≠13 := by
    intro hwidth
    have tail := caps_scalar_tail width rows hc (b+20)
      (base_phase_lt240 b 20 hb (by decide))
    rw [hwidth] at tail
    change v=scalar (b+20) at tail
    have excluded : scalar (b+20)∉sourceChoices := by
      rcases hb with rfl | rfl | rfl <;> decide
    exact excluded (tail ▸ sourceChoice)
  have hw14 : 14≤width := width_successor_of_ne 13 width hw13 not13
  let u := (Q 20).getD 13 0
  have prefix14 : (Q 20).take 14=source20Long v u := by
    simpa only [prefix13,source20Long] using take_succ_getD (Q 20) 13
      (by rw [hlen 20 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 13<14) hw14)
  let inward14 := (norm ((Q 20).drop 14).reverse (scalarCarry (b+20))).2
  have edge14 := caps_window_partial_edge width rows hc b hb 20 (by decide)
    14 (by decide) hw14
  change partialEdgeB 20 ((Q 20).take 14) ((Q 21).take 13) inward14=true at edge14
  have bounds14 := partial_bounds _ _ _ _ edge14
  have umem : u∈(Q 20).take 14 := by
    rw [prefix14]
    change u∈source20 v ++ [u]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let U : Fin 19 := ⟨u,Nat.lt_succ_of_le (bounds14.1 u umem)⟩
  let D : Fin 2 := ⟨inward14,Nat.lt_succ_of_le bounds14.2⟩
  have eq14 : (Q 21).take 13=
      (partialRaw 20 (source20Long V.val U.val) D.val).drop (advance 20) := by
    simpa only [prefix14] using (partial_edge_forward 20 _ _ _ edge14).2
  have crop13 : ((Q 21).take 13).getD 11 0=w :=
    (retainedLowTenth% getD_take_before) (Q 21) 13 11
      (by rw [hlen 21 (by decide)]; exact hw13) (by decide)
  have longCover : (Q 21).take 13∈longSeeds := by
    rw [eq14]
    apply longImage V U D sourceChoice
    rw [←eq14,crop13]
    exact wgood
  have good : (Q 21).take 13∈goodLong := by
    by_cases hg : (Q 21).take 13∈goodLong
    · exact hg
    · exact False.elim (caps_phase21_six_bad_thirteenth_impossible
        width rows hc b hb hw13 longCover hg h27 h36 h3615 h360 h37 h45 h49 h536)
  let r := (Q 21).getD 13 0
  have extended21 : (Q 21).take 14=(Q 21).take 13 ++ [r] :=
    take_succ_getD (Q 21) 13
      (by rw [hlen 21 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 13<14) hw14)
  have edge21Third := caps_window_partial_edge width rows hc b hb 21 (by decide)
    14 (by decide) hw14
  have bounds21Third := partial_bounds _ _ _ _ edge21Third
  have rmem : r∈(Q 21).take 14 := by
    rw [extended21]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let R : Fin 19 := ⟨r,Nat.lt_succ_of_le (bounds21Third.1 r rmem)⟩
  exact caps_phase21_six_remaining_impossible
    width rows hc b hb hw14 ((Q 21).take 13) good R extended21
    h27 h36 h3615 h360 h37 h45 h49 h536
`;
}
