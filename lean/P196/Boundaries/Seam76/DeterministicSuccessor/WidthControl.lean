import P196.Boundaries.Seam76.CycleLift.VariableLift

/-! The N76 acceptance criterion permits arbitrary initial seam width, while
each accepted original local edge preserves that width. -/
namespace N76Construction

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

theorem middleOut_length_any (t lo hi : Nat) (X Y : List Nat)
    (hU : (pieces t).U.length = 20) (hV : (pieces t).V.length = 3)
    (hXY : X.length = Y.length) :
    (middleOut t lo hi X Y).length = X.length + 1 := by
  have hg := growth_bound t
  simp only [middleOut, List.length_zipWith, List.length_append,
    List.length_reverse, lowHead_length t lo hV,
    highLeft_length t hi hU, highRight_length t lo hV]
  omega

theorem targetMiddle_length_any (t : Nat) (Z : List Nat)
    (hbefore : beforeLength t ≤ (targetBefore t).length)
    (hmove : seamMove t ≤ 1)
    (hbalance : (targetBefore t).length + (targetAfter t).length =
      beforeLength t + (pieces t).right.length + 3) :
    (targetMiddle t Z).length = Z.length + 1 := by
  have hm : beforeLength t + seamMove t = (targetBefore t).length := by
    unfold seamMove
    omega
  have hr : 1 - seamMove t ≤ (targetAfter t).length := by omega
  simp only [targetMiddle, targetLeft, targetRight, List.length_append,
    List.length_drop, List.length_take, Nat.min_eq_left hr]
  unfold seamMove at *
  omega

/-- No independent source bound or target width is an assumption. -/
theorem accepted_width_eq (t : Nat) (ht : t < 456) (Q Z : List Nat)
    (h : mwedgeOK 10 (localEdge t Q Z) = true) : Z.length = Q.length := by
  have hQ : ∀ v ∈ Q, v ≤ 18 := by
    intro v hv
    have hb := (mwedgeOK_sound h).1.boundJ
    apply hb v
    change v ∈ junction (pieces t) Q
    simp only [junction, List.mem_append]
    exact Or.inl (Or.inr hv)
  have hw := (localEdge_iff_window_variable t ht Q Z hQ).mp h
  have hl := congrArg List.length hw.2.1
  have hg := border_geometry t ht
  rw [middleOut_length_any t (seamLow t Q).2 (seamHigh t Q).2
      (seamLow t Q).1 (seamHigh t Q).1 hg.outer_length hg.inner_length
      (by rw [seamLow_length, seamHigh_length]),
    targetMiddle_length_any t Z hg.before_le_target hg.seamMove_le_one
      hg.length_balance, seamLow_length] at hl
  omega

theorem first76_uniform_width (Q : Nat → List Nat)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ t, t < 76 → (Q t).length = (Q 0).length := by
  intro t
  induction t with
  | zero => intro ht; rfl
  | succ t ih =>
    intro ht
    have ht0 : t < 76 := by omega
    have he : mwedgeOK 10 (localEdge t (Q t) (Q (t + 1))) = true := by
      simpa only [edge, localEdge, Nat.mod_eq_of_lt ht0,
        Nat.mod_eq_of_lt ht] using h t ht0
    exact (accepted_width_eq t (by omega) (Q t) (Q (t + 1)) he).trans (ih ht0)

theorem cyclic_seam_width (Q : Nat → List Nat)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) (t : Nat) :
    (Q (t % 76)).length = (Q 0).length :=
  first76_uniform_width Q h (t % 76) (Nat.mod_lt _ (by decide))

end N76Construction

#print axioms N76Construction.middleOut_length_any
#print axioms N76Construction.targetMiddle_length_any
#print axioms N76Construction.accepted_width_eq
#print axioms N76Construction.first76_uniform_width
#print axioms N76Construction.cyclic_seam_width
