import P196.Boundaries.Seam76.ResetCaps.CapNorm

/-! The explicit resetting source at phase6 has a forced successor head.
This checks compatibility of the proposed cap family, not all accepted seams. -/
namespace N228GuardedCaps.Transition

open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76Construction.WidthFour

set_option Elab.async false

private theorem phase6_frame :
    lowInlet 6 = 0 ∧ highInlet 6 0 = 1 ∧ seamMove 6 = 0 ∧
      highLeft 6 0 = [1] := by
  have h := frames_checked ⟨6, by decide⟩
  exact ⟨congrArg Frame.lowIn h, congrArg Frame.highIn h,
    congrArg Frame.move h, congrArg Frame.highLeft0 h⟩

/-- The actual successor starts with1 for every bounded middle, with no
assumed acceptance and no chosen free carry. No middle length is required. -/
theorem phase6_next_head (M : List Nat) (hM : ∀ v ∈ M, v ≤ 18) :
    (nextSeam 6 (cappedWord 0 0 4 M)).headD 0 = 1 := by
  obtain ⟨hl, hh, hm, hp⟩ := phase6_frame
  have hlow := capped_low_norm 0 0 4 0 M (by decide) (by decide)
    (by decide) (by decide) hM
  have hhigh := capped_high_norm 0 0 4 1 M (by decide) (by decide) hM
  unfold nextSeam middleWindow middleOut
  simp only [seamLow, seamHigh, hl, hh, hlow, hhigh, Prod.fst, Prod.snd]
  simp [highExit, hp, hm, cappedWord, List.append_assoc]

/-- The literal phase7 cap begins with8, so this particular cap choice is
not a successor-closed family, regardless of either middle word's length. -/
theorem phase6_to7_cap_impossible (M N : List Nat)
    (hM : ∀ v ∈ M, v ≤ 18) :
    nextSeam 6 (cappedWord 0 0 4 M) ≠ cappedWord 8 1 0 N := by
  intro heq
  have h := congrArg (fun q : List Nat => q.headD 0) heq
  change (nextSeam 6 (cappedWord 0 0 4 M)).headD 0 = 8 at h
  rw [phase6_next_head M hM] at h
  contradiction

/-- The same obstruction applies to the unchanged original edge checker.
It does not exclude other source caps or an arbitrary accepted N228 seam. -/
theorem phase6_to7_original_impossible (M N : List Nat)
    (hM : ∀ v ∈ M, v ≤ 18) :
    mwedgeOK 10 (localEdge 6 (cappedWord 0 0 4 M) (cappedWord 8 1 0 N)) ≠ true := by
  intro he
  have hn := ((accepted_iff_nextSeam 6 (by decide) _ _).mp he).2
  exact phase6_to7_cap_impossible M N hM hn.symm

#print axioms phase6_next_head
#print axioms phase6_to7_cap_impossible
#print axioms phase6_to7_original_impossible
end N228GuardedCaps.Transition
