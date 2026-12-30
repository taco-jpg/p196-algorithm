import P196.Periodic.AffineReturns.PermutationReturns.Phases

/-! Exact divergence criterion for every coordinate of a permutation return. -/

namespace PaperPermutationReturns

open PaperAffineRuns PaperAffineDynamics MovingCorridorFlux

def TendsToInfinity (f : Nat → Int) : Prop :=
  ∀ M : Int, ∃ N : Nat, ∀ t, N ≤ t → M < f t

theorem stride_growth_iff (f : Nat → Int) (p : Nat) (hp : 0 < p) (d : Int)
    (hs : ∀ t, f (t+p) = f t + d) : TendsToInfinity f ↔ 0 < d := by
  constructor
  · intro hg
    by_cases hd : 0 < d
    · exact hd
    · obtain ⟨N,hN⟩ := hg (f 0)
      have hn : N ≤ p*N := by
        have hh := Nat.mul_le_mul_right N (show 1 ≤ p by omega)
        simpa using hh
      have hh := hN (p*N) hn
      have he := stride_formula f 0 p d (fun t _ => hs t) 0 N
      simp only [Nat.zero_add] at he
      have hm := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_zero_le N)
        (show d ≤ 0 by omega)
      omega
  · intro hd M
    let C : Int := prefixSum (fun s => ((f s).natAbs : Int)) p
    have hlo (s : Nat) (hs : s < p) : -C ≤ f s := by
      have ht := term_le_sum (fun s => ((f s).natAbs : Int)) p s hs
        (fun j hj => Int.ofNat_zero_le _)
      have ha : -f s ≤ ((f s).natAbs : Int) := by
        simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -f s))
      change ((f s).natAbs : Int) ≤ C at ht
      omega
    let K := (M+C).toNat+1
    refine ⟨p*K,?_⟩
    intro t ht
    have hk : K ≤ t/p := (Nat.le_div_iff_mul_le hp).2 (by
      simpa only [Nat.mul_comm] using ht)
    have hM : M+C < (K : Int) := by dsimp [K]; omega
    have hslt : t%p < p := Nat.mod_lt t hp
    have hb := hlo (t%p) hslt
    have he := stride_formula f 0 p d (fun t _ => hs t) (t%p) (t/p)
    simp only [Nat.zero_add] at he
    rw [Nat.mod_add_div] at he
    have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega)
      (Int.ofNat_zero_le (t/p))
    simp only [Int.mul_one] at hm
    omega

/-- A negative stride drives every phase below every fixed threshold. -/
theorem negative_stride_eventually_below (f : Nat → Int) (p : Nat) (hp : 0 < p)
    (d : Int) (hs : ∀ t, f (t+p) = f t + d) (hd : d < 0) (M : Int) :
    ∃ N : Nat, ∀ t, N ≤ t → f t < M := by
  have hneg : ∀ t, -f (t+p) = -f t + -d := by
    intro t
    rw [hs t]
    omega
  have hg := (stride_growth_iff (fun t => -f t) p hp (-d) hneg).2 (by omega)
  obtain ⟨N,hN⟩ := hg (-M)
  refine ⟨N,?_⟩
  intro t ht
  have h := hN t ht
  dsimp only at h
  omega

namespace PermutationData

variable {r : Nat} {A : Nat → Nat → Int} (P : PermutationData r A)

theorem coordinate_growth_iff (b x : Nat → Int) (p : Nat) (hp0 : 0 < p)
    (hp : ∀ i, iter P.permutation i p = i) (i : Fin r) :
    TendsToInfinity (fun t => affineOrbit r A b x t i.val) ↔ 0 < P.drift b p i.val :=
  stride_growth_iff _ p hp0 _ (fun t => P.affine_stride b x p hp t i)

theorem all_coordinates_growth_iff (b x : Nat → Int) (p : Nat) (hp0 : 0 < p)
    (hp : ∀ i, iter P.permutation i p = i) :
    (∀ i : Fin r, TendsToInfinity (fun t => affineOrbit r A b x t i.val)) ↔
      ∀ i : Fin r, 0 < P.drift b p i.val := by
  constructor
  · intro h i
    exact (P.coordinate_growth_iff b x p hp0 hp i).1 (h i)
  · intro h i
    exact (P.coordinate_growth_iff b x p hp0 hp i).2 (h i)

end PermutationData
end PaperPermutationReturns
