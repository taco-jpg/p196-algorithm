import P196.Boundaries.Scalar240.ClosingEdge239.Row239Application
import P196.Boundaries.Scalar240.PrefixWindows.PrefixPhysical

/-!
The seven observed downstream deletions follow from the already checked
closing-edge cuts and the same actual row0-to-row1 edge. The frozen domain
hypothesis remains explicit. No search state is changed or additional domain
restriction assumed. The suffix inlet comes from the actual omitted source.
-/
namespace W20ScalarT240.Row239Downstream
open JointChargeSupport Row239JointCertificate Row239Application ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- The first twelve actual row0 coefficients; only positions8 and9 remain free. -/
def observedPrefix (x y : Nat) : List Nat := [17,3,1,13,17,11,0,2,x,y,9,3]

private theorem prefix_output_exclusions_fin :
    ∀ x : Fin 19, ∀ y : Fin 19, ∀ c : Fin 2,
      x.val ∉ excludedTarget8 → y.val ∉ excludedTarget9 →
      (norm (observedPrefix x.val y.val) (leftLow 0 (cut 0))).1.getD 8 0 ∉
          [1,3,5,9] ∧
      (partialRaw 0 (observedPrefix x.val y.val) c.val).getD 8 0 ≠ 12 ∧
      (partialRaw 0 (observedPrefix x.val y.val) c.val).getD 10 0 ∉ [2,10] := by
  decide +kernel

/-- Exact finite normalization check. The374 admitted choices include both
possible inward carries; no outer-exit or scalar-tail assumption is added. -/
theorem prefix_output_exclusions (x y c : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (hxcut : x ∉ excludedTarget8) (hycut : y ∉ excludedTarget9) :
    (norm (observedPrefix x y) (leftLow 0 (cut 0))).1.getD 8 0 ∉ [1,3,5,9] ∧
    (partialRaw 0 (observedPrefix x y) c).getD 8 0 ≠ 12 ∧
    (partialRaw 0 (observedPrefix x y) c).getD 10 0 ∉ [2,10] := by
  exact prefix_output_exclusions_fin
    ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨c, by omega⟩ hxcut hycut

private theorem prefix_mask_fin :
    ∀ j : Fin 12, ∀ q : Fin 19,
      j.val ≠ 8 → j.val ≠ 9 → allowed j.val 7 q.val = true →
      q.val = (observedPrefix 0 0).getD j.val 0 := by
  decide +kernel

private theorem observedPrefix_getD (x y j : Nat) (hj : j < 12) :
    (observedPrefix x y).getD j 0 =
      if j = 8 then x else if j = 9 then y
        else (observedPrefix 0 0).getD j 0 := by
  have he : observedPrefix x y = (List.range 12).map (fun i =>
      if i = 8 then x else if i = 9 then y
        else (observedPrefix 0 0).getD i 0) := by rfl
  rw [he]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]
  rfl

private theorem zero_edge (rows : List (List Nat))
    (hc : capsB width rows = true) :
    edgeB width 0 (rows.getD 0 []) (rows.getD 1 []) = true := by
  have h := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact List.all_eq_true.mp h.2 0 (by decide)

private theorem row0_data (rows : List (List Nat))
    (hc : capsB width rows = true) :
    (rows.getD 0 []).length = width ∧
      ∀ j, j < width → (rows.getD 0 []).getD j 0 ≤ 18 := by
  have he := zero_edge rows hc
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, _⟩, hb⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨hlen, ?_⟩
  intro j hj
  have hi : j < (rows.getD 0 []).length := by omega
  have hg : (rows.getD 0 []).getD j 0 = (rows.getD 0 [])[j]'hi := by
    change ((rows.getD 0 [])[j]?).getD 0 = (rows.getD 0 [])[j]'hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hg]
  exact of_decide_eq_true (List.all_eq_true.mp hb _ (List.getElem_mem hi))

/-- The original frozen target-field masks determine the actual source prefix.
The two varying entries are taken from that same actual row. -/
theorem original_row0_prefix (rows : List (List Nat))
    (hc : capsB width rows = true) (hm : DomainsFit rows) :
    (rows.getD 0 []).take 12 = observedPrefix
      ((rows.getD 0 []).getD 8 0) ((rows.getD 0 []).getD 9 0) := by
  let Q := rows.getD 0 []
  have hd := row0_data rows hc
  have hlen : (Q.take 12).length = 12 := by
    rw [List.length_take, hd.1]
    rfl
  apply W20ScalarGauge.list_eq_of_getD _ _ (by
    rw [hlen]
    rfl)
  intro j hj
  have hj12 : j < 12 := by
    change j < (Q.take 12).length at hj
    rwa [hlen] at hj
  have htake : (Q.take 12).getD j 0 = Q.getD j 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj12]
  rw [htake, observedPrefix_getD _ _ j hj12]
  by_cases hj8 : j = 8
  · rw [if_pos hj8]
    exact congrArg (fun i => Q.getD i 0) hj8
  · rw [if_neg hj8]
    by_cases hj9 : j = 9
    · rw [if_pos hj9]
      exact congrArg (fun i => Q.getD i 0) hj9
    · rw [if_neg hj9]
      have hq : Q.getD j 0 ≤ 18 := hd.2 j (by change j < 23; omega)
      have hmj := hm j (by change j < 23; omega) 7 (by decide)
      change allowed j 7 (Q.getD j 0) = true at hmj
      exact prefix_mask_fin ⟨j, hj12⟩ ⟨Q.getD j 0, by omega⟩ hj8 hj9 hmj

/-- Exactly seven further value exclusions on the actual row0-to-row1 edge:
four normalized low digits at U0_8, one target value at X1_7, and two at X1_9.
Only the already checked joint cuts and original frozen-domain hypothesis
are used. The moving crop sends raw positions8/10 to target positions7/9. -/
theorem original_downstream_exclusions (rows : List (List Nat))
    (hc : capsB width rows = true) (hm : DomainsFit rows) :
    lowDigit 0 (rows.getD 0 []) 8 ∉ [1,3,5,9] ∧
    (rows.getD 1 []).getD 7 0 ≠ 12 ∧
    (rows.getD 1 []).getD 9 0 ∉ [2,10] := by
  let Q0 := rows.getD 0 []
  let Q1 := rows.getD 1 []
  let x := Q0.getD 8 0
  let y := Q0.getD 9 0
  let c := (norm (Q0.drop 12).reverse (scalarCarry 0)).2
  have hd := row0_data rows hc
  have hx : x ≤ 18 := hd.2 8 (by decide)
  have hy : y ≤ 18 := hd.2 9 (by decide)
  have hxcut : x ∉ excludedTarget8 := by
    intro hv
    exact original_target8_exclusion rows hc hm x hv rfl
  have hycut : y ∉ excludedTarget9 := by
    intro hv
    exact original_target9_exclusion rows hc hm y hv rfl
  have hpfx : Q0.take 12 = observedPrefix x y := original_row0_prefix rows hc hm
  have hp := edge_partial_prefix width 0 Q0 Q1 12
    (zero_edge rows hc) (by decide) (by decide) (by decide)
  change partialEdgeB 0 (Q0.take 12) (Q1.take 11) c = true at hp
  rw [hpfx] at hp
  have hmove : advance 0 = 1 := by decide
  simp only [partialEdgeB, hmove, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcbit⟩, _⟩, hout⟩
  have hdrop : (partialRaw 0 (observedPrefix x y) c).drop 1 = Q1.take 11 := hout.2
  have houtcome := prefix_output_exclusions x y c hx hy hcbit hxcut hycut
  have hfirst8 : Q0.take 8 = [17,3,1,13,17,11,0,2] := by
    have h := congrArg (fun Q : List Nat => Q.take 8) hpfx
    change (Q0.take 12).take 8 = (observedPrefix x y).take 8 at h
    rw [List.take_take] at h
    change Q0.take 8 = [17,3,1,13,17,11,0,2] at h
    exact h
  have hcarry8 : lowCarry 0 Q0 8 = 0 := by
    unfold lowCarry
    rw [hfirst8]
    decide +kernel
  have hdigit8 : lowDigit 0 Q0 8 =
      (norm (observedPrefix x y) (leftLow 0 (cut 0))).1.getD 8 0 := by
    unfold lowDigit
    rw [hcarry8, Nat.add_zero]
    rfl
  have htarget7 : Q1.getD 7 0 =
      (partialRaw 0 (observedPrefix x y) c).getD 8 0 := by
    have h := congrArg (fun Q : List Nat => Q.getD 7 0) hdrop
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop,
      List.getElem?_take_of_lt (by decide : 7 < 11)] using h.symm
  have htarget9 : Q1.getD 9 0 =
      (partialRaw 0 (observedPrefix x y) c).getD 10 0 := by
    have h := congrArg (fun Q : List Nat => Q.getD 9 0) hdrop
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop,
      List.getElem?_take_of_lt (by decide : 9 < 11)] using h.symm
  change lowDigit 0 Q0 8 ∉ [1,3,5,9] ∧
    Q1.getD 7 0 ≠ 12 ∧ Q1.getD 9 0 ∉ [2,10]
  rw [hdigit8, htarget7, htarget9]
  exact houtcome

#print axioms prefix_output_exclusions
#print axioms original_row0_prefix
#print axioms original_downstream_exclusions

end W20ScalarT240.Row239Downstream
