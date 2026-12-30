import P196.Boundaries.V3Junctions.JunctionClosure.Phases

/-! The complete original MovingWall edge reduces to its exact junction splice
for these fixed backgrounds. No junction or temporal return is supplied. -/
namespace V3JunctionClosure
open Agent120.Neutral LatticeBand MovingWall
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def staticChecks (t lo hi : Nat) : Prop :=
  let b := B t
  let u := U t
  let v := V t
  let c := C t
  let eb := (norm 10 b 0).2
  let cu := (norm 10 u eb).2
  let cv := (norm 10 v lo).2
  let ec := (norm 10 c cv).2
  let cvb := (norm 10 v.reverse ec).2
  let cub := (norm 10 u.reverse hi).2
  let g := (norm 10 b.reverse cub).2
  let lext := (norm 10 b 0).1 ++ (norm 10 u eb).1
  let yu := (norm 10 u cu).1
  let yub := (norm 10 u.reverse cub).1
  let rext := (norm 10 b.reverse cub).1 ++ (if g = 0 then [] else [1])
  let yv := (norm 10 v cv).1
  let yvb := (norm 10 v.reverse cvb).1
  let kmid := (norm 10 c cv).1 ++ (norm 10 v.reverse ec).1
  g = growth t ∧
  (lext ++ yu).take (rext.length + u.length) ≠ rext.reverse ++ yub.reverse ∧
  List.zipWith (· + ·) yu (rotL yub g).reverse = U (t + 1) ∧
  List.zipWith (· + ·) yv (rotL yvb g).reverse = V (t + 1) ∧
  List.zipWith (· + ·) lext (rext.reverse ++ (yub.drop g).reverse) =
    B (t + 1) ++ rp (U (t + 1)) 1 ∧
  pairs (yv ++ (kmid ++ yvb.take g)) =
    rp (V (t + 1)) (pC t) ++ (C (t + 1) ++ rp (V (t + 1)).reverse (pC t))

instance (t lo hi : Nat) : Decidable (staticChecks t lo hi) := by
  unfold staticChecks
  infer_instance

/-- The complete 24-phase background, for both independent seam exit bits. -/
theorem static_checks : ∀ t : Fin 24, ∀ lo hi : Fin 2,
    staticChecks t.val lo.val hi.val := by
  decide +kernel

def actualChecks (t : Nat) (J : List Nat) : Prop :=
  mwGam 10 (B t) (U t) J (V t) (C t) = growth t ∧
  (mwLext 10 (B t) (U t) ++ mwYU 10 (B t) (U t)).take
      ((mwRext 10 (B t) (U t) J (V t) (C t)).length + (U t).length) ≠
    (mwRext 10 (B t) (U t) J (V t) (C t)).reverse ++
      (mwYUb 10 (B t) (U t) J (V t) (C t)).reverse ∧
  mwNextU 10 (B t) (U t) J (V t) (C t) = U (t + 1) ∧
  mwNextV 10 (B t) (U t) J (V t) (C t) = V (t + 1) ∧
  mwNextB 10 (B t) (U t) J (V t) (C t) = B (t + 1) ++ rp (U (t + 1)) 1 ∧
  mwNextC 10 (B t) (U t) J (V t) (C t) =
    rp (V (t + 1)) (pC t) ++ (C (t + 1) ++ rp (V (t + 1)).reverse (pC t))

theorem actual_checks_iff_static (t : Nat) (J : List Nat) :
    actualChecks t J ↔ staticChecks t (mweJ 10 (B t) (U t) J)
      (mweJb 10 (B t) (U t) J (V t) (C t)) := by
  rfl

theorem background_hyp_fin (t : Fin 24) (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18) :
    MWHyp 10 (B t.val) (U t.val) J (V t.val) (C t.val) := by
  have hf : ∀ s : Fin 24,
      (V s.val).all (fun v => decide (v ≤ 18)) = true ∧
      (C s.val).all (fun v => decide (v ≤ 18)) = true ∧
      B s.val ≠ [] ∧ (B s.val).head? ≠ some 0 ∧
      U s.val ≠ [] ∧ V s.val ≠ [] := by decide +kernel
  obtain ⟨hv, hc, hbne, hbhead, hune, hvne⟩ := hf t
  refine ⟨by decide, ?_, ?_, hJ, ?_, ?_, hbne, hbhead, hune, hvne⟩
  · exact P8UniversalPump.cap_bounded (phase t.val)
  · exact P8UniversalPump.tile_bounded (phase t.val)
  · intro v hvv
    exact of_decide_eq_true (List.all_eq_true.mp hv v hvv)
  · intro v hvc
    exact of_decide_eq_true (List.all_eq_true.mp hc v hvc)

/-- No equality about the unknown junction is assumed in this lemma. -/
theorem nonjunction_checks_fin (t : Fin 24) (J : List Nat)
    (hJ : ∀ v ∈ J, v ≤ 18) : actualChecks t.val J := by
  have hyp := background_hyp_fin t J hJ
  have hlo := hyp.eJ_le
  have hhi := hyp.eJb_le
  apply (actual_checks_iff_static t.val J).2
  exact static_checks t
    ⟨mweJ 10 (B t.val) (U t.val) J, Nat.lt_succ_of_le hlo⟩
    ⟨mweJb 10 (B t.val) (U t.val) J (V t.val) (C t.val), Nat.lt_succ_of_le hhi⟩

def edge (t : Nat) (J Jnext : List Nat) : MWEdge :=
  ⟨B t, U t, J, V t, C t,
   B (t + 1), U (t + 1), Jnext, V (t + 1), C (t + 1),
   1, 1, 1, pC t⟩

theorem background_hyp (t : Nat) (J : List Nat) (hJ : ∀ v ∈ J, v ≤ 18) :
    MWHyp 10 (B t) (U t) J (V t) (C t) := by
  have h := background_reduce t 0
  simp only [Nat.add_zero] at h
  obtain ⟨hb, hu, hv, hc, _, _⟩ := h
  rw [hb, hu, hv, hc]
  exact background_hyp_fin ⟨t % 24, Nat.mod_lt _ (by decide)⟩ J hJ

/-- All non-junction checks hold at every natural phase, for every finite
bounded source junction. Its two exit carries remain the actual carries. -/
theorem nonjunction_checks (t : Nat) (J : List Nat)
    (hJ : ∀ v ∈ J, v ≤ 18) : actualChecks t J := by
  have h := nonjunction_checks_fin ⟨t % 24, Nat.mod_lt _ (by decide)⟩ J hJ
  have h0 := background_reduce t 0
  simp only [Nat.add_zero] at h0
  obtain ⟨hb, hu, hv, hc, hg, hp⟩ := h0
  obtain ⟨hb1, hu1, hv1, hc1, _, _⟩ := background_reduce t 1
  unfold actualChecks at *
  rw [hb, hu, hv, hc, hg, hp, hb1, hu1, hv1, hc1]
  exact h

/-- The sole remaining original edge obligation is this complete splice
identity. No equality of integers is substituted for equality of lists. -/
theorem edge_iff_junction (t : Nat) (J Jnext : List Nat)
    (hJ : ∀ v ∈ J, v ≤ 18) :
    mwedgeOK 10 (edge t J Jnext) = true ↔
      mwNextJ 10 (B t) (U t) J (V t) (C t) =
        rp (U (t + 1)) 1 ++ (Jnext ++ rp (V (t + 1)) 1) := by
  constructor
  · intro h
    exact (mwedgeOK_sound h).2.2.2.2.2.1
  · intro hj
    have hyp := background_hyp t J hJ
    obtain ⟨hg, hnp, hu, hv, hb, hc⟩ := nonjunction_checks t J hJ
    simp only [mwedgeOK, edge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    repeat' apply And.intro
    all_goals first | assumption | exact hyp.base | exact hyp.boundB | exact hyp.boundU |
      exact hyp.boundJ | exact hyp.boundV | exact hyp.boundC | exact hyp.neB |
      exact hyp.extB | exact hyp.neU | exact hyp.neV

#print axioms static_checks
#print axioms actual_checks_iff_static
#print axioms background_hyp_fin
#print axioms nonjunction_checks_fin
#print axioms background_hyp
#print axioms nonjunction_checks
#print axioms edge_iff_junction
end V3JunctionClosure
