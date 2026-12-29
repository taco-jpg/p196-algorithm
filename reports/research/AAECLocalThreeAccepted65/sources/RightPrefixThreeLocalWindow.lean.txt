import P196.UniformCapGluing.RightPrefixThreeLocalRank

/-! Pure phase geometry for the five proposed starting bounds. These
inequalities do not certify any rank-table value or local rank edge. -/
namespace N76RightPrefixThree
open N76UniformCapPrefixGraph N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def LocalStartBound3 (center : Fin 228) (B : Nat) : Prop :=
  (center.val=0 ∧ B≤14) ∨ (center.val=1 ∧ B≤13) ∨
  (center.val=2 ∧ B≤14) ∨ (center.val=226 ∧ B≤10) ∨
  (center.val=227 ∧ B≤9)

def SelectedLocalPhase3 (t : Fin 228) : Prop :=
  t.val%114≤15 ∨ 100≤t.val%114

def LocalPhaseBand3 (center : Fin 228) (d : Nat) (t : Fin 228) : Prop :=
  (t.val+228-center.val)%228≤d ∨
    228≤(t.val+228-center.val)%228+d

instance (center : Fin 228) (d : Nat) (t : Fin 228) :
    Decidable (LocalPhaseBand3 center d t) := by
  unfold LocalPhaseBand3
  infer_instance

instance (t : Fin 228) : Decidable (SelectedLocalPhase3 t) := by
  unfold SelectedLocalPhase3
  infer_instance

private theorem local_band_forward (center t : Fin 228) (d : Nat)
    (h : LocalPhaseBand3 center d t) :
    LocalPhaseBand3 center (d+1) (nextPhase t) := by
  have hc := center.isLt
  have ht := t.isLt
  have he : ((nextPhase t).val+228-center.val)%228=
      ((t.val+228-center.val)%228+1)%228 := by
    change (((t.val+1)%228)+228-center.val)%228=
      ((t.val+228-center.val)%228+1)%228
    omega
  unfold LocalPhaseBand3 at h ⊢
  rw [he]
  have hm := Nat.mod_lt (t.val+228-center.val) (by decide : 0<228)
  omega

private theorem local_band_backward (center t : Fin 228) (d : Nat)
    (h : LocalPhaseBand3 center d t) :
    LocalPhaseBand3 center (d+1) (cycPrev 228 (by decide) t) := by
  have hc := center.isLt
  have ht := t.isLt
  have he : ((cycPrev 228 (by decide) t).val+228-center.val)%228=
      ((t.val+228-center.val)%228+227)%228 := by
    change (((t.val+228-1)%228)+228-center.val)%228=
      ((t.val+228-center.val)%228+227)%228
    omega
  unfold LocalPhaseBand3 at h ⊢
  rw [he]
  have hm := Nat.mod_lt (t.val+228-center.val) (by decide : 0<228)
  omega

/-- Adjacent walks stay inside the corresponding cyclic distance band. -/
theorem local_phase_reach_band {center : Fin 228} {d : Nat}
    {t : Fin 228} (h : LocalPhaseReach3 center d t) :
    LocalPhaseBand3 center d t := by
  induction h with
  | start =>
    unfold LocalPhaseBand3
    have hc := center.isLt
    omega
  | @forward d t h ih => exact local_band_forward center t d ih
  | @backward d t h ih => exact local_band_backward center t d ih

private theorem local_band_mono {center t : Fin 228} {d e : Nat}
    (hde : d≤e) (h : LocalPhaseBand3 center d t) :
    LocalPhaseBand3 center e t := by
  unfold LocalPhaseBand3 at h ⊢
  omega

private theorem local_band_envelope_mono {center t : Fin 228} {d e : Nat}
    (hde : d≤e)
    (h : LocalPhaseBand3 center d t ∨ LocalPhaseBand3 center d (nextPhase t)) :
    LocalPhaseBand3 center e t ∨ LocalPhaseBand3 center e (nextPhase t) := by
  rcases h with h | h
  · exact Or.inl (local_band_mono hde h)
  · exact Or.inr (local_band_mono hde h)

private theorem local_band_cover000 : ∀ t : Fin 228,
    (LocalPhaseBand3 0 13 t ∨ LocalPhaseBand3 0 13 (nextPhase t)) →
      SelectedLocalPhase3 t := by decide +kernel

private theorem local_band_cover001 : ∀ t : Fin 228,
    (LocalPhaseBand3 1 12 t ∨ LocalPhaseBand3 1 12 (nextPhase t)) →
      SelectedLocalPhase3 t := by decide +kernel

private theorem local_band_cover002 : ∀ t : Fin 228,
    (LocalPhaseBand3 2 13 t ∨ LocalPhaseBand3 2 13 (nextPhase t)) →
      SelectedLocalPhase3 t := by decide +kernel

private theorem local_band_cover226 : ∀ t : Fin 228,
    (LocalPhaseBand3 226 9 t ∨ LocalPhaseBand3 226 9 (nextPhase t)) →
      SelectedLocalPhase3 t := by decide +kernel

private theorem local_band_cover227 : ∀ t : Fin 228,
    (LocalPhaseBand3 227 8 t ∨ LocalPhaseBand3 227 8 (nextPhase t)) →
      SelectedLocalPhase3 t := by decide +kernel

/-- Every local edge needed by the five stated starting bounds has original
phase residue 0 through 15 or 100 through 113. This is only a coverage fact;
the starting rank bounds and all selected local checks are still required. -/
theorem local_edge_window_selected (center : Fin 228) (B : Nat)
    (hstart : LocalStartBound3 center B) (t : Fin 228)
    (hwindow : LocalEdgeWindow3 center B t) : SelectedLocalPhase3 t := by
  rcases hwindow with ⟨d,hd,hreach⟩
  have hband : LocalPhaseBand3 center d t ∨
      LocalPhaseBand3 center d (nextPhase t) := by
    rcases hreach with hreach | hreach
    · exact Or.inl (local_phase_reach_band hreach)
    · exact Or.inr (local_phase_reach_band hreach)
  rcases hstart with ⟨hc,hB⟩ | ⟨hc,hB⟩ | ⟨hc,hB⟩ | ⟨hc,hB⟩ | ⟨hc,hB⟩
  · have hh := local_band_envelope_mono (e:=13) (by omega) hband
    have he : center=(0 : Fin 228) := Fin.ext hc
    rw [he] at hh
    exact local_band_cover000 t hh
  · have hh := local_band_envelope_mono (e:=12) (by omega) hband
    have he : center=(1 : Fin 228) := Fin.ext hc
    rw [he] at hh
    exact local_band_cover001 t hh
  · have hh := local_band_envelope_mono (e:=13) (by omega) hband
    have he : center=(2 : Fin 228) := Fin.ext hc
    rw [he] at hh
    exact local_band_cover002 t hh
  · have hh := local_band_envelope_mono (e:=9) (by omega) hband
    have he : center=(226 : Fin 228) := Fin.ext hc
    rw [he] at hh
    exact local_band_cover226 t hh
  · have hh := local_band_envelope_mono (e:=8) (by omega) hband
    have he : center=(227 : Fin 228) := Fin.ext hc
    rw [he] at hh
    exact local_band_cover227 t hh

#print axioms local_phase_reach_band
#print axioms local_edge_window_selected
end N76RightPrefixThree
