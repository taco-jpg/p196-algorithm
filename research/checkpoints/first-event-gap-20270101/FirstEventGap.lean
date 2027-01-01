import Lean

/-!
Local integer arithmetic for source-width signed quotient normalization.
Companion paper derivation: README.md in the same checkpoint.
This standalone Lean 4.19 source is an uncompiled draft, not a checked
existence certificate. The paper supplies the original-digit bridge.
-/
namespace P196.FirstEventGap

theorem digit_difference_identity
    (u v ci cm bi bip bmi bmip C E D F : Int)
    (hd : u - v = 9 * (ci - cm) + bi - bmip - 10 * bip + 10 * bmi)
    (hl : E - C = bi + bip - ci + cm)
    (hh : F - D = bmi + bmip - cm + ci) :
    u - v = 11 * (bi + bmi) + 10 * (C - E) + D - F := by
  omega

theorem mirrored_sum_bounds
    (T U C E D F : Int)
    (hu : -9 ≤ U ∧ U ≤ 9)
    (hc : 0 ≤ C ∧ C ≤ 1)
    (he : 0 ≤ E ∧ E ≤ 1)
    (hd : 0 ≤ D ∧ D ≤ 1)
    (hf : 0 ≤ F ∧ F ≤ 1)
    (h : U = 11 * T + 10 * (C - E) + D - F) :
    -1 ≤ T ∧ T ≤ 1 := by
  omega

theorem negative_requires_mismatch
    (T U C E D F : Int)
    (hu : -9 ≤ U ∧ U ≤ 9)
    (hc : 0 ≤ C ∧ C ≤ 1)
    (he : 0 ≤ E ∧ E ≤ 1)
    (hd : 0 ≤ D ∧ D ≤ 1)
    (hf : 0 ≤ F ∧ F ≤ 1)
    (h : U = 11 * T + 10 * (C - E) + D - F)
    (ht : T = -1) :
    C = 1 ∧ E = 0 := by
  omega

theorem positive_requires_mismatch
    (T U C E D F : Int)
    (hu : -9 ≤ U ∧ U ≤ 9)
    (hc : 0 ≤ C ∧ C ≤ 1)
    (he : 0 ≤ E ∧ E ≤ 1)
    (hd : 0 ≤ D ∧ D ≤ 1)
    (hf : 0 ≤ F ∧ F ≤ 1)
    (h : U = 11 * T + 10 * (C - E) + D - F)
    (ht : T = 1) :
    C = 0 ∧ E = 1 := by
  omega

/- x=u_i, y=u_(i-1), p=u_(M-1-i), q=u_(M-i).
   cn,en at i+1; d,f at L-i; c,e at i; dn,fn at M-i.
   The normalized product digit at i is x+y+c-10*cn. -/
theorem negative_iff_staggered
    (T x y p q c e cn en d f dn fn : Int)
    (hx : 0 ≤ x ∧ x ≤ 9) (hy : 0 ≤ y ∧ y ≤ 9)
    (hp : 0 ≤ p ∧ p ≤ 9) (hq : 0 ≤ q ∧ q ≤ 9)
    (hc : 0 ≤ c ∧ c ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (hcn : 0 ≤ cn ∧ cn ≤ 1) (hen : 0 ≤ en ∧ en ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hdn : 0 ≤ dn ∧ dn ≤ 1) (hfn : 0 ≤ fn ∧ fn ≤ 1)
    (hlo : x - p = 11 * T + 10 * (cn - en) + dn - fn)
    (hhi : q - y = 11 * T + 10 * (d - f) + c - e)
    (hmul : 0 ≤ x + y + c - 10 * cn ∧ x + y + c - 10 * cn ≤ 9) :
    T = -1 ↔ cn = 1 ∧ en = 0 ∧ d = 1 ∧ f = 0 := by
  constructor
  · intro ht
    have h1 : cn = 1 ∧ en = 0 := by omega
    have h2 : d = 1 ∧ f = 0 := by omega
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : -1 ≤ T ∧ T ≤ 0 := by omega
    by_contra hn
    have hz : T = 0 := by omega
    have hx9 : x = 9 := by omega
    have hy0 : y = 0 := by omega
    have hc0 : c = 0 := by omega
    omega

theorem positive_iff_staggered
    (T x y p q c e cn en d f dn fn : Int)
    (hx : 0 ≤ x ∧ x ≤ 9) (hy : 0 ≤ y ∧ y ≤ 9)
    (hp : 0 ≤ p ∧ p ≤ 9) (hq : 0 ≤ q ∧ q ≤ 9)
    (hc : 0 ≤ c ∧ c ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (hcn : 0 ≤ cn ∧ cn ≤ 1) (hen : 0 ≤ en ∧ en ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hdn : 0 ≤ dn ∧ dn ≤ 1) (hfn : 0 ≤ fn ∧ fn ≤ 1)
    (hlo : x - p = 11 * T + 10 * (cn - en) + dn - fn)
    (hhi : q - y = 11 * T + 10 * (d - f) + c - e)
    (hmul : 0 ≤ x + y + c - 10 * cn ∧ x + y + c - 10 * cn ≤ 9) :
    T = 1 ↔ cn = 0 ∧ en = 1 ∧ d = 0 ∧ f = 1 := by
  constructor
  · intro ht
    have h1 : cn = 0 ∧ en = 1 := by omega
    have h2 : d = 0 ∧ f = 1 := by omega
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : 0 ≤ T ∧ T ≤ 1 := by omega
    by_contra hn
    have hz : T = 0 := by omega
    have hx0 : x = 0 := by omega
    have hy9 : y = 9 := by omega
    have hc1 : c = 1 := by omega
    omega

theorem mirrored_carry_identity
    (T S E F C D : Int)
    (h : E + F = T + S + C + D) :
    T = E + F - C - D - S := by
  omega

end P196.FirstEventGap
