import P196.PeriodicCapReturn.Full684QuadCertificate.Successor

/-! Generic cycle reasoning. Increasing ranks become constant on a closed
walk. A nonzero component period is rejected only by a proved divisibility
contradiction; SCC extraction itself supplies no trusted proposition. -/
namespace PeriodicCapReturn.Full684QuadCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ColorStep (d a b : Nat) : Prop :=
  b=a+1 ∨ b+d=a+1
instance (d a b : Nat) : Decidable (ColorStep d a b) := by
  unfold ColorStep
  infer_instance

theorem closed_rank_constant (n : Nat) (r : Nat → Nat)
    (hs : ∀ t, t<n → r t≤r (t+1)) (hc : r n=r 0) :
    ∀ t, t≤n → r t=r 0 := by
  have hspan : ∀ k i, i+k≤n → r i≤r (i+k) := by
    intro k
    induction k with
    | zero =>
        intro i hi
        simpa only [Nat.add_zero] using Nat.le_refl (r i)
    | succ k ih =>
        intro i hi
        have h0 := ih i (by omega)
        have h1 := hs (i+k) (by omega)
        have he : i+k+1=i+(k+1) := by omega
        rw [he] at h1
        exact Nat.le_trans h0 h1
  intro t ht
  have hl : r 0≤r t := by
    simpa only [Nat.zero_add] using hspan t 0 (by simpa only [Nat.zero_add] using ht)
  have hu := hspan (n-t) t (by omega)
  have he : t+(n-t)=n := by omega
  rw [he,hc] at hu
  exact Nat.le_antisymm hu hl

theorem color_walk_sum (d n : Nat) (c : Nat → Nat)
    (hs : ∀ t, t<n → ColorStep d (c t) (c (t+1))) :
    ∃ k, c n+d*k=c 0+n := by
  have hh : ∀ t, t≤n → ∃ k, c t+d*k=c 0+t := by
    intro t
    induction t with
    | zero =>
        intro ht
        exact ⟨0,by simp⟩
    | succ t ih =>
        intro ht
        obtain ⟨k,hk⟩ := ih (by omega)
        have he := hs t (by omega)
        rcases he with he | he
        · exact ⟨k,by omega⟩
        · refine ⟨k+1,?_⟩
          rw [Nat.mul_succ]
          omega
  exact hh n (Nat.le_refl n)

theorem color_cycle_dvd (d n : Nat) (c : Nat → Nat)
    (hs : ∀ t, t<n → ColorStep d (c t) (c (t+1)))
    (hc : c n=c 0) : d∣n := by
  obtain ⟨k,hk⟩ := color_walk_sum d n c hs
  refine ⟨k,?_⟩
  omega

theorem force_of_rank_color (n : Nat) (r c : Nat → Nat)
    (period : Nat → Nat) (Good : Nat → Prop)
    (hrank : ∀ t, t<n → r t≤r (t+1))
    (hrclose : r n=r 0) (hcclose : c n=c 0)
    (hgood : ∀ t, t<n → period (r t)=0 → Good t)
    (hcolor : ∀ t, t<n → r t=r (t+1) → period (r t)≠0 →
      ColorStep (period (r t)) (c t) (c (t+1)))
    (hroot : period (r 0)=0 ∨ ¬period (r 0)∣n) :
    ∀ t, t<n → Good t := by
  have he := closed_rank_constant n r hrank hrclose
  by_cases hz : period (r 0)=0
  · intro t ht
    apply hgood t ht
    rw [he t (by omega)]
    exact hz
  · have hnd : ¬period (r 0)∣n := by
      rcases hroot with hroot | hroot
      · exact False.elim (hz hroot)
      · exact hroot
    have hs : ∀ t, t<n →
        ColorStep (period (r 0)) (c t) (c (t+1)) := by
      intro t ht
      have ht0 := he t (by omega)
      have ht1 := he (t+1) (by omega)
      have hr : r t=r (t+1) := ht0.trans ht1.symm
      have hn : period (r t)≠0 := by simpa only [ht0] using hz
      have hstep := hcolor t ht hr hn
      simpa only [ht0] using hstep
    exact False.elim (hnd (color_cycle_dvd (period (r 0)) n c hs hcclose))

#print axioms closed_rank_constant
#print axioms color_cycle_dvd
#print axioms force_of_rank_color
end PeriodicCapReturn.Full684QuadCertificate
