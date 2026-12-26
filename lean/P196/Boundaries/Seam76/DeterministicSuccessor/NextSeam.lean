import P196.Boundaries.Seam76.DeterministicSuccessor.WidthControl

/-! Deterministic reconstruction of the original N76 moving seam.  The
additional window coefficient remains subject to its exact fixed-border
guard; cropping the window alone does not assert acceptance. -/
namespace N76Construction

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

def middleWindow (t : Nat) (Q : List Nat) : List Nat :=
  middleOut t (seamLow t Q).2 (seamHigh t Q).2
    (seamLow t Q).1 (seamHigh t Q).1

def nextSeam (t : Nat) (Q : List Nat) : List Nat :=
  ((middleWindow t Q).drop (seamMove t)).take Q.length

/-- Every port here is obtained from the actual source normalizations. -/
def seamGuards (t : Nat) (Q : List Nat) : Prop :=
  (∀ v ∈ Q, v ≤ 18) ∧
    prefixMatches t (seamHigh t Q).2 ∧
    (middleWindow t Q).take (seamMove t) = targetLeft t ∧
    (middleWindow t Q).drop (seamMove t + Q.length) = targetRight t ∧
    suffixMatches t (seamLow t Q).2

instance (t : Nat) (Q : List Nat) : Decidable (seamGuards t Q) := by
  unfold seamGuards
  infer_instance

private theorem middleWindow_length (t : Nat) (ht : t < 456) (Q : List Nat) :
    (middleWindow t Q).length = Q.length + 1 := by
  have hg := border_geometry t ht
  unfold middleWindow
  rw [middleOut_length_any t (seamLow t Q).2 (seamHigh t Q).2
    (seamLow t Q).1 (seamHigh t Q).1 hg.outer_length hg.inner_length
    (by rw [seamLow_length, seamHigh_length]), seamLow_length]

theorem nextSeam_length (t : Nat) (ht : t < 456) (Q : List Nat) :
    (nextSeam t Q).length = Q.length := by
  have hm := (border_geometry t ht).seamMove_le_one
  have hl := middleWindow_length t ht Q
  simp only [nextSeam, List.length_take, List.length_drop, hl]
  omega

/-- Exact original acceptance, including both borders and the moving cut.
No seam-width, nonempty-seam or independently selected carry is assumed. -/
theorem accepted_iff_nextSeam (t : Nat) (ht : t < 456) (Q Z : List Nat) :
    mwedgeOK 10 (localEdge t Q Z) = true ↔
      seamGuards t Q ∧ Z = nextSeam t Q := by
  have hleft : (targetLeft t).length = seamMove t := by
    simp only [targetLeft, List.length_drop, seamMove]
  constructor
  · intro h
    have hQ : ∀ v ∈ Q, v ≤ 18 := by
      intro v hv
      have hb := (mwedgeOK_sound h).1.boundJ
      apply hb v
      change v ∈ junction (pieces t) Q
      simp only [junction, List.mem_append]
      exact Or.inl (Or.inr hv)
    have hz := accepted_width_eq t ht Q Z h
    obtain ⟨hp, hm, hs⟩ := (localEdge_iff_window_variable t ht Q Z hQ).mp h
    change middleWindow t Q = targetMiddle t Z at hm
    refine ⟨⟨hQ, hp, ?_, ?_, hs⟩, ?_⟩
    · rw [hm, targetMiddle, ← hleft, List.take_left]
    · rw [hm, targetMiddle, ← hleft, ← hz, List.drop_append, List.drop_left]
    · symm
      unfold nextSeam
      rw [hm, targetMiddle, ← hleft, List.drop_left, ← hz, List.take_left]
  · rintro ⟨⟨hQ, hp, hl, hr, hs⟩, rfl⟩
    apply (localEdge_iff_window_variable t ht Q (nextSeam t Q) hQ).mpr
    refine ⟨hp, ?_, hs⟩
    change middleWindow t Q = targetLeft t ++ (nextSeam t Q ++ targetRight t)
    rw [← hl, ← hr]
    unfold nextSeam
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem accepted_successor_unique (t : Nat) (ht : t < 456)
    (Q Z₁ Z₂ : List Nat)
    (h₁ : mwedgeOK 10 (localEdge t Q Z₁) = true)
    (h₂ : mwedgeOK 10 (localEdge t Q Z₂) = true) : Z₁ = Z₂ :=
  ((accepted_iff_nextSeam t ht Q Z₁).mp h₁).2.trans
    ((accepted_iff_nextSeam t ht Q Z₂).mp h₂).2.symm

theorem guarded_next_accepted (t : Nat) (ht : t < 456) (Q : List Nat)
    (h : seamGuards t Q) :
    mwedgeOK 10 (localEdge t Q (nextSeam t Q)) = true :=
  (accepted_iff_nextSeam t ht Q (nextSeam t Q)).mpr ⟨h, rfl⟩

end N76Construction

#print axioms N76Construction.nextSeam_length
#print axioms N76Construction.accepted_iff_nextSeam
#print axioms N76Construction.accepted_successor_unique
#print axioms N76Construction.guarded_next_accepted
