import P196.Boundaries.Seam76.CycleLift.BorderData

/-! A raw-list cut retaining every coefficient in the junction output.  The
central window has length 19, including the overflow-dependent alignment. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

theorem growth_bound (t : Nat) : growth t ≤ 1 := by
  unfold growth
  omega

theorem lowBefore_length (t : Nat) :
    (lowBefore t).length = beforeLength t := by
  simp only [lowBefore, beforeLength, mwYU, List.length_append, norm_length]

theorem highBefore_length (t hi : Nat) (hU : (pieces t).U.length = 20) :
    (highBefore t hi).length = beforeLength t + growth t := by
  have hg := growth_bound t
  simp only [highBefore, beforeLength, List.length_append, List.length_reverse,
    List.length_take, norm_length, hU]
  omega

theorem lowAfter_length (t lo : Nat) :
    (lowAfter t lo).length = (pieces t).right.length + (pieces t).V.length := by
  simp only [lowAfter, List.length_append, norm_length]

theorem highAfter_length (t lo : Nat) :
    (highAfter t lo).length =
      (pieces t).right.length + ((pieces t).V.length - growth t) := by
  simp only [highAfter, List.length_append, List.length_reverse,
    List.length_drop, norm_length]

theorem lowHead_length (t lo : Nat) (hV : (pieces t).V.length = 3) :
    (lowHead t lo).length = 1 := by
  simp only [lowHead, List.length_take, lowAfter_length, hV]
  omega

theorem highLeft_length (t hi : Nat) (hU : (pieces t).U.length = 20) :
    (highLeft t hi).length = growth t := by
  simp only [highLeft, List.length_drop, highBefore_length t hi hU]
  omega

theorem highRight_length (t lo : Nat) (hV : (pieces t).V.length = 3) :
    (highRight t lo).length = 1 - growth t := by
  have hg := growth_bound t
  simp only [highRight, List.length_take, highAfter_length, hV]
  omega

theorem prefixOut_length (t hi : Nat) (hU : (pieces t).U.length = 20) :
    (prefixOut t hi).length = beforeLength t := by
  simp only [prefixOut, List.length_zipWith, lowBefore_length,
    List.length_take, highBefore_length t hi hU]
  omega

theorem middleOut_length (t lo hi : Nat) (X Y : List Nat)
    (hU : (pieces t).U.length = 20) (hV : (pieces t).V.length = 3)
    (hX : X.length = 18) (hY : Y.length = 18) :
    (middleOut t lo hi X Y).length = 19 := by
  have hg := growth_bound t
  simp only [middleOut, List.length_zipWith, List.length_append,
    List.length_reverse, hX, hY, lowHead_length t lo hV,
    highLeft_length t hi hU, highRight_length t lo hV]
  omega

/-- Cutting the normalized source loses no endpoint.  Equal prefix and
central lengths justify both applications of `zipWith_append`. -/
theorem source_window_factorization (t lo hi : Nat) (X Y : List Nat)
    (hU : (pieces t).U.length = 20) (hV : (pieces t).V.length = 3)
    (hX : X.length = 18) (hY : Y.length = 18) :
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
    simp only [List.length_append, List.length_reverse, hX, hY,
      lowHead_length t lo hV, highLeft_length t hi hU, highRight_length t lo hV]
    omega
  rw [hl, hh, List.zipWith_append hp, List.zipWith_append hm]
  rfl

theorem target_window_factorization (t : Nat) (Z : List Nat) :
    targetBefore t ++ (Z ++ targetAfter t) =
      targetPrefix t ++ (targetMiddle t Z ++ targetSuffix t) := by
  calc
    targetBefore t ++ (Z ++ targetAfter t) =
        ((targetBefore t).take (beforeLength t) ++ targetLeft t) ++
          (Z ++ (targetRight t ++ targetSuffix t)) := by
      simp only [targetLeft, targetRight, targetSuffix, List.take_append_drop]
    _ = _ := by simp only [targetPrefix, targetMiddle, List.append_assoc]

theorem targetPrefix_length (t : Nat)
    (hbefore : beforeLength t ≤ (targetBefore t).length) :
    (targetPrefix t).length = beforeLength t := by
  simp only [targetPrefix, List.length_take, Nat.min_eq_left hbefore]

theorem targetMiddle_length (t : Nat) (Z : List Nat)
    (hZ : Z.length = 18)
    (hbefore : beforeLength t ≤ (targetBefore t).length)
    (hmove : seamMove t ≤ 1)
    (hbalance : (targetBefore t).length + (targetAfter t).length =
      beforeLength t + (pieces t).right.length + 3) :
    (targetMiddle t Z).length = 19 := by
  have hm : beforeLength t + seamMove t = (targetBefore t).length := by
    unfold seamMove
    omega
  have hr : 1 - seamMove t ≤ (targetAfter t).length := by omega
  simp only [targetMiddle, targetLeft, targetRight, List.length_append,
    List.length_drop, List.length_take, Nat.min_eq_left hr, hZ]
  unfold seamMove at *
  omega

theorem three_parts_eq_iff {A A' B B' C C' : List Nat}
    (hA : A.length = A'.length) (hB : B.length = B'.length) :
    A ++ (B ++ C) = A' ++ (B' ++ C') ↔ A = A' ∧ B = B' ∧ C = C' := by
  constructor
  · intro h
    obtain ⟨ha, hbc⟩ := List.append_inj h hA
    obtain ⟨hb, hc⟩ := List.append_inj hbc hB
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The full splice equality is equivalent to the two border equalities and
the complete 19-coefficient middle equality.  This is equality of raw lists. -/
theorem border_splice_iff (t lo hi : Nat) (X Y Z : List Nat)
    (hU : (pieces t).U.length = 20) (hV : (pieces t).V.length = 3)
    (hX : X.length = 18) (hY : Y.length = 18) (hZ : Z.length = 18)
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
  rw [source_window_factorization t lo hi X Y hU hV hX hY,
    target_window_factorization]
  apply three_parts_eq_iff
  · rw [prefixOut_length t hi hU, targetPrefix_length t hbefore]
  · rw [middleOut_length t lo hi X Y hU hV hX hY,
      targetMiddle_length t Z hZ hbefore hmove hbalance]

#print axioms source_window_factorization
#print axioms target_window_factorization
#print axioms targetMiddle_length
#print axioms border_splice_iff

end N76CycleLift
