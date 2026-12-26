import P196.Boundaries.Seam76.ResetCaps.CapWindow

namespace N228GuardedCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- Both physical ports and both complete-window borders follow from the
explicit reset caps. The middle word is only required to be bounded. -/
theorem capped_original_guards (t h b z : Nat) (M : List Nat)
    (hf : CapFacts (actualFrame t) h b z) (hM : ∀ v ∈ M, v ≤ 18) :
    seamGuards t (cappedWord h b z M) := by
  have hw := capped_window_guards (actualFrame t) h b z M hf hM
  rcases hf with ⟨hl, hr, hh, hb, hz, hzr, hm, hp, hs, hhead, halign, hleft, hright⟩
  have hQ := cappedWord_bound h b z M hh hb hz hM
  have hlo := capped_low_norm h b z (actualFrame t).lowIn M hh hb hz hl hM
  have hhi := capped_high_norm h b z (actualFrame t).highIn M hb hzr hM
  have hloexit : (seamLow t (cappedWord h b z M)).2 = 0 := by
    exact congrArg Prod.snd hlo
  have hhiexit : (seamHigh t (cappedWord h b z M)).2 = highExit h b := by
    exact congrArg Prod.snd hhi
  have he : highExit h b = 0 ∨ highExit h b = 1 := by
    unfold highExit
    omega
  have hwactual : frameWindow (actualFrame t) (cappedWord h b z M) =
      middleWindow t (cappedWord h b z M) := by
    rcases he with he | he
    all_goals
      rw [he] at hhiexit
      simp only [seamLow, seamHigh] at hloexit hhiexit
      simp only [frameWindow, actualFrame, middleWindow, middleOut,
        seamLow, seamHigh, hloexit, hhiexit, Nat.one_ne_zero, ite_true, ite_false]
  rw [hwactual] at hw
  refine ⟨hQ, ?_, hw.1, hw.2, ?_⟩
  · rw [hhiexit]
    rcases he with he | he
    all_goals
      rw [he] at hp ⊢
      simpa only [actualFrame, Nat.one_ne_zero, ite_true, ite_false,
        decide_eq_true_eq] using hp
  · rw [hloexit]
    simpa only [actualFrame, decide_eq_true_eq] using hs

/-- The existing deterministic acceptance equivalence is applied only after
all original guards have been proved from source caps. -/
theorem capped_original_accepted (t h b z : Nat) (ht : t < 456) (M : List Nat)
    (hf : CapFacts (actualFrame t) h b z) (hM : ∀ v ∈ M, v ≤ 18) :
    mwedgeOK 10 (localEdge t (cappedWord h b z M)
      (nextSeam t (cappedWord h b z M))) = true :=
  guarded_next_accepted t ht _ (capped_original_guards t h b z M hf hM)

def phaseWord (t : Nat) (M : List Nat) : List Nat :=
  cappedWord (headCap t).1 (headCap t).2 (tailCap (frame t)) M

/-- Every canonical physical phase has a sufficient family with an arbitrary
bounded middle. This assertion constructs one edge, not a chain of edges. -/
theorem phaseWord_accepted (t : Fin 76) (M : List Nat)
    (hM : ∀ v ∈ M, v ≤ 18) :
    mwedgeOK 10 (localEdge t.val (phaseWord t.val M)
      (nextSeam t.val (phaseWord t.val M))) = true := by
  have hf := cap_facts t
  have hframe : actualFrame t.val = frame t.val := frames_checked t
  have hf' : CapFacts (actualFrame t.val) (headCap t.val).1 (headCap t.val).2
      (tailCap (frame t.val)) := by
    rw [hframe]
    exact hf
  exact capped_original_accepted t.val _ _ _ (by omega) M hf' hM

theorem phaseWord_width18 (t : Fin 76) (M : List Nat) (hlen : M.length = 14) :
    (phaseWord t.val M).length = 18 ∧
      (nextSeam t.val (phaseWord t.val M)).length = 18 := by
  have hlenQ : (phaseWord t.val M).length = 18 := by
    rw [phaseWord, cappedWord_length, hlen]
  exact ⟨hlenQ, (nextSeam_length t.val (by omega) _).trans hlenQ⟩

#print axioms capped_original_guards
#print axioms capped_original_accepted
#print axioms phaseWord_accepted
#print axioms phaseWord_width18

end N228GuardedCaps
