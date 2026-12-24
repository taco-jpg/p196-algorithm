import P196.Periodic.AffineReturns.PermutationReturns.Growth

/-! Simple cycle sums for global permutation matrices, with exact cycle lengths. -/

namespace PaperPermutationReturns

open PaperAffineRuns PaperAffineDynamics MovingCorridorFlux

def CycleLength {r : Nat} (σ : Fin r → Fin r) (i : Fin r) (ell : Nat) : Prop :=
  0 < ell ∧ iter σ i ell = i ∧
    ∀ k, 0 < k → k < ell → iter σ i k ≠ i

theorem iter_mod_period {α : Type} (f : α → α) (i : α) (ell : Nat)
    (he : iter f i ell = i) (t : Nat) : iter f i t = iter f i (t%ell) := by
  have hmul := iter_period_mul f i ell (t/ell) he
  calc
    _ = iter f i (ell*(t/ell)+t%ell) := by rw [Nat.add_comm,Nat.mod_add_div]
    _ = iter f (iter f i (ell*(t/ell))) (t%ell) := iter_add f i _ _
    _ = _ := by rw [hmul]

theorem cycle_length_dvd {r : Nat} (σ : Fin r → Fin r) (i : Fin r) (ell p : Nat)
    (hc : CycleLength σ i ell) (hp : iter σ i p = i) : ell ∣ p := by
  have he : iter σ i (p%ell) = i := (iter_mod_period σ i ell hc.2.1 p).symm.trans hp
  have hz : p%ell = 0 := by
    by_cases h : p%ell = 0
    · exact h
    · exact False.elim (hc.2.2 (p%ell) (by omega) (Nat.mod_lt p hc.1) he)
  exact Nat.dvd_of_mod_eq_zero hz

theorem iter_local_period {α : Type} (f : α → α) (i : α) (ell : Nat)
    (he : iter f i ell = i) (t : Nat) : iter f i (t+ell) = iter f i t := by
  rw [Nat.add_comm t ell,iter_add,he]

theorem periodic_prefix_stride (f : Nat → Int) (p : Nat)
    (hp : ∀ t, f (t+p) = f t) (t : Nat) :
    prefixSum f (t+p) = prefixSum f t + prefixSum f p := by
  have hw := periodic_window f 0 p (fun s _ => hp s) t (by omega)
  simp only [window,Nat.zero_add,prefixSum,Int.sub_zero] at hw
  omega

theorem periodic_prefix_multiple (f : Nat → Int) (p : Nat)
    (hp : ∀ t, f (t+p) = f t) (n : Nat) :
    prefixSum f (p*n) = (n : Int) * prefixSum f p := by
  have hs := stride_formula (prefixSum f) 0 p (prefixSum f p)
    (fun t _ => periodic_prefix_stride f p hp t) 0 n
  simpa only [Nat.zero_add,prefixSum,Int.zero_add] using hs

theorem negative_stride_hits_negative (f : Nat → Int) (p : Nat) (d : Int)
    (hs : ∀ t, f (t+p) = f t+d) (hd : d < 0) : ∃ t, f t < 0 := by
  let g : Agent102.Affine := ⟨d,f 0⟩
  have hg := Agent102.Affine.eval_neg_of_slope_neg g g.cutoff (Nat.le_refl _) hd
  have he := stride_formula f 0 p d (fun t _ => hs t) 0 g.cutoff
  simp only [Nat.zero_add] at he
  change d*(g.cutoff : Int)+f 0 < 0 at hg
  rw [Int.mul_comm] at hg
  exact ⟨p*g.cutoff,by omega⟩

namespace PermutationData

variable {r : Nat} {A : Nat → Nat → Int} (P : PermutationData r A)

theorem cycle_length_exists (i : Fin r) : ∃ ell, CycleLength P.permutation i ell := by
  have hleast : ∀ p, 0 < p → iter P.permutation i p = i →
      ∃ ell, CycleLength P.permutation i ell := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro hp he
      by_cases hs : ∃ k, 0 < k ∧ k < p ∧ iter P.permutation i k = i
      · obtain ⟨k,hk0,hkp,hk⟩ := hs
        exact ih k hkp hk0 hk
      · refine ⟨p,hp,he,?_⟩
        intro k hk0 hkp hk
        exact hs ⟨k,hk0,hkp,hk⟩
  obtain ⟨p,hp,he⟩ := point_period P.permutation P.injective i
  exact hleast p hp he

theorem cycle_positions_distinct (i : Fin r) (ell : Nat)
    (hc : CycleLength P.permutation i ell) (a b : Nat)
    (ha : a < ell) (hb : b < ell)
    (he : iter P.permutation i a = iter P.permutation i b) : a = b := by
  have hordered (a b : Nat) (hab : a < b) (hb : b < ell)
      (he : iter P.permutation i a = iter P.permutation i b) : False := by
    have hp : iter P.permutation (iter P.permutation i (b-a)) a = iter P.permutation i a := by
      rw [← iter_add,show b-a+a=b by omega]
      exact he.symm
    have hloop := iter_injective P.permutation P.injective a _ _ hp
    exact hc.2.2 (b-a) (by omega) (by omega) hloop
  by_cases hab : a = b
  · exact hab
  · by_cases hlt : a < b
    · exact False.elim (hordered a b hlt hb he)
    · exact False.elim (hordered b a (by omega) ha he.symm)

/-- Each cycle coordinate gains precisely the sum of the original offsets
around that cycle after its cycle length, at every time. -/
theorem coordinate_cycle_stride (b x : Nat → Int) (i : Fin r) (ell : Nat)
    (hc : iter P.permutation i ell = i) (t : Nat) :
    affineOrbit r A b x (t+ell) i.val = affineOrbit r A b x t i.val + P.offset b ell i := by
  let F := fun s => b (iter P.permutation i s).val
  have hp : ∀ s, F (s+ell) = F s := by
    intro s
    dsimp [F]
    rw [iter_local_period P.permutation i ell hc]
  have hs := periodic_prefix_stride F ell hp t
  change P.offset b (t+ell) i = P.offset b t i + P.offset b ell i at hs
  rw [P.affine_formula,P.affine_formula,iter_local_period P.permutation i ell hc,hs]
  omega

/-- The source's V_i=(p/ell)*sum_cycle(b) formula uses the exact least
positive cycle length, so every cycle coordinate is counted once. -/
theorem cycle_drift_formula (b : Nat → Int) (p : Nat)
    (hp : ∀ i, iter P.permutation i p = i) (i : Fin r) (ell : Nat)
    (hc : CycleLength P.permutation i ell) :
    P.drift b p i.val = ((p/ell : Nat) : Int) * P.offset b ell i := by
  obtain ⟨n,hn⟩ := cycle_length_dvd P.permutation i ell p hc (hp i)
  rw [P.drift_at,hn,Nat.mul_div_cancel_left n hc.1]
  apply periodic_prefix_multiple
  intro t
  dsimp only
  rw [iter_local_period P.permutation i ell hc.2.1]

theorem coordinate_cycle_growth_iff (b x : Nat → Int) (i : Fin r) (ell : Nat)
    (hc : CycleLength P.permutation i ell) :
    TendsToInfinity (fun t => affineOrbit r A b x t i.val) ↔ 0 < P.offset b ell i :=
  stride_growth_iff _ ell hc.1 _ (fun t => P.coordinate_cycle_stride b x i ell hc.2.1 t)

theorem zero_cycle_periodic (b x : Nat → Int) (i : Fin r) (ell : Nat)
    (hc : CycleLength P.permutation i ell) (hz : P.offset b ell i = 0) :
    ∀ t, affineOrbit r A b x (t+ell) i.val = affineOrbit r A b x t i.val := by
  intro t
  rw [P.coordinate_cycle_stride b x i ell hc.2.1 t,hz,Int.add_zero]

theorem negative_cycle_hits_negative (b x : Nat → Int) (i : Fin r) (ell : Nat)
    (hc : CycleLength P.permutation i ell) (hn : P.offset b ell i < 0) :
    ∃ t, affineOrbit r A b x t i.val < 0 :=
  negative_stride_hits_negative _ ell _
    (fun t => P.coordinate_cycle_stride b x i ell hc.2.1 t) hn

theorem negative_cycle_eventually_below (b x : Nat → Int) (i : Fin r) (ell : Nat)
    (hc : CycleLength P.permutation i ell) (hn : P.offset b ell i < 0) (M : Int) :
    ∃ N : Nat, ∀ t, N ≤ t → affineOrbit r A b x t i.val < M :=
  negative_stride_eventually_below _ ell hc.1 _
    (fun t => P.coordinate_cycle_stride b x i ell hc.2.1 t) hn M

theorem all_cycles_growth_iff (b x : Nat → Int) :
    (∀ i : Fin r, TendsToInfinity (fun t => affineOrbit r A b x t i.val)) ↔
      ∀ i : Fin r, ∀ ell, CycleLength P.permutation i ell → 0 < P.offset b ell i := by
  constructor
  · intro hg i ell hc
    exact (P.coordinate_cycle_growth_iff b x i ell hc).1 (hg i)
  · intro hg i
    obtain ⟨ell,hc⟩ := P.cycle_length_exists i
    exact (P.coordinate_cycle_growth_iff b x i ell hc).2 (hg i ell hc)

end PermutationData
end PaperPermutationReturns
