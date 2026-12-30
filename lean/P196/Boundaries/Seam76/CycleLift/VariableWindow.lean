import P196.Boundaries.Seam76.CycleLift.Window

/-! Exact window cancellation for arbitrary seam widths. The target width is
not assumed; complete raw-list equality must determine it. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

set_option Elab.async false

theorem source_window_factorization_variable (t lo hi : Nat) (X Y : List Nat)
    (hU : (pieces t).U.length = 20) (hV : (pieces t).V.length = 3)
    (hXY : X.length = Y.length) :
    List.zipWith (· + ·)
      (lowBefore t ++ (X ++ lowAfter t lo))
      (highBefore t hi ++ (Y.reverse ++ highAfter t lo)) =
    prefixOut t hi ++ (middleOut t lo hi X Y ++ suffixOut t lo) := by
  have hl : lowBefore t ++ (X ++ lowAfter t lo) =
      lowBefore t ++ ((X ++ lowHead t lo) ++ (lowAfter t lo).drop 1) := by
    simp only [lowHead, List.append_assoc, List.take_append_drop]
  have hh : highBefore t hi ++ (Y.reverse ++ highAfter t lo) =
      (highBefore t hi).take (beforeLength t) ++
        ((highLeft t hi ++ (Y.reverse ++ highRight t lo)) ++
          (highAfter t lo).drop (1 - growth t)) := by
    calc
      highBefore t hi ++ (Y.reverse ++ highAfter t lo) =
          ((highBefore t hi).take (beforeLength t) ++ highLeft t hi) ++
            (Y.reverse ++ (highRight t lo ++
              (highAfter t lo).drop (1 - growth t))) := by
        simp only [highLeft, highRight, List.take_append_drop]
      _ = _ := by simp only [List.append_assoc]
  have hp : (lowBefore t).length =
      ((highBefore t hi).take (beforeLength t)).length := by
    simp only [lowBefore_length, List.length_take, highBefore_length t hi hU]
    omega
  have hm : (X ++ lowHead t lo).length =
      (highLeft t hi ++ (Y.reverse ++ highRight t lo)).length := by
    have hg := growth_bound t
    simp only [List.length_append, List.length_reverse,
      lowHead_length t lo hV, highLeft_length t hi hU, highRight_length t lo hV]
    omega
  rw [hl, hh, List.zipWith_append hp, List.zipWith_append hm]
  rfl

theorem suffixOut_length (t lo : Nat) (hV : (pieces t).V.length = 3) :
    (suffixOut t lo).length = (pieces t).right.length + 2 := by
  have hg := growth_bound t
  simp only [suffixOut, List.length_zipWith, List.length_drop,
    lowAfter_length, highAfter_length, hV]
  omega

theorem targetSuffix_length (t : Nat)
    (hbefore : beforeLength t ≤ (targetBefore t).length)
    (hmove : seamMove t ≤ 1)
    (hbalance : (targetBefore t).length + (targetAfter t).length =
      beforeLength t + (pieces t).right.length + 3) :
    (targetSuffix t).length = (pieces t).right.length + 2 := by
  have hm : beforeLength t + seamMove t = (targetBefore t).length := by
    unfold seamMove
    omega
  simp only [targetSuffix, List.length_drop]
  omega

theorem three_parts_eq_iff_ends {A A' B B' C C' : List Nat}
    (hA : A.length = A'.length) (hC : C.length = C'.length) :
    A ++ (B ++ C) = A' ++ (B' ++ C') ↔ A = A' ∧ B = B' ∧ C = C' := by
  constructor
  · intro h
    obtain ⟨ha, hbc⟩ := List.append_inj h hA
    have hB : B.length = B'.length := by
      have hl := congrArg List.length hbc
      simp only [List.length_append] at hl
      omega
    obtain ⟨hb, hc⟩ := List.append_inj hbc hB
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Equal fixed-border lengths suffice; no target-width premise is added. -/
theorem border_splice_iff_variable (t lo hi : Nat) (X Y Z : List Nat)
    (hU : (pieces t).U.length = 20) (hV : (pieces t).V.length = 3)
    (hXY : X.length = Y.length)
    (hbefore : beforeLength t ≤ (targetBefore t).length)
    (hmove : seamMove t ≤ 1)
    (hbalance : (targetBefore t).length + (targetAfter t).length =
      beforeLength t + (pieces t).right.length + 3) :
    List.zipWith (· + ·)
      (lowBefore t ++ (X ++ lowAfter t lo))
      (highBefore t hi ++ (Y.reverse ++ highAfter t lo)) =
        targetBefore t ++ (Z ++ targetAfter t) ↔
    prefixMatches t hi ∧ middleOut t lo hi X Y = targetMiddle t Z ∧
      suffixMatches t lo := by
  rw [source_window_factorization_variable t lo hi X Y hU hV hXY,
    target_window_factorization]
  apply three_parts_eq_iff_ends
  · rw [prefixOut_length t hi hU, targetPrefix_length t hbefore]
  · rw [suffixOut_length t lo hV,
      targetSuffix_length t hbefore hmove hbalance]

end N76CycleLift

#print axioms N76CycleLift.source_window_factorization_variable
#print axioms N76CycleLift.suffixOut_length
#print axioms N76CycleLift.targetSuffix_length
#print axioms N76CycleLift.three_parts_eq_iff_ends
#print axioms N76CycleLift.border_splice_iff_variable
