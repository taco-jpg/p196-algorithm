import P196.Actual196ThreeTwoObstruction

/-!
Zero-fifth restriction for the SAME actual [1,9,17,w] row.
The fourth coefficient is forced into {9,10}; the width-five boundary
is eliminated by actual reflection. This is not an exclusion of those
two remaining rows and carries no new first-hit entrance assumption.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem eight_to_seventeen_nine_balance
    (p z r B : Nat) (hp : p < 2) (hz : z < 2) (hr : r < 2) (hB : B < 19)
    (hy : SevenColumn.carry (8+9*p) z = p)
    (hv : 17 = lowDigit B p + lowDigit (8+9*p) z)
    (hreverse : SevenColumn.carry B r = z) :
    B = 9+9*z ∧ SevenColumn.carry B p = z := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    constructor <;> omega

private theorem one_nine_seventeen_zero_fifth_growing
    (w : Nat) (s : List Nat)
    (h : OverflowTail [9,17,w,0] s 10 1 1) :
    w = 9 ∨ w = 10 := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,hv0,ht0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,hv1,ht1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht0
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,hv2,ht2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht1
  obtain ⟨D,d,_s4,_hs3,_hD,hd,hy3,hv3,_ht3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht2
  have hsource1 := growing_source_balance 1 8 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 hv0 hy1
  rw [hsource1.2,hsource1.1] at hv1
  have hsource2 := eight_to_seventeen_nine_balance a b c B ha hb hc hB
    (by simpa only [hsource1.1] using hy1) hv1 hy2
  rw [hsource1.2,hsource2.2,hsource2.1] at hv2
  have hcarry : SevenColumn.carry (9+9*b) c = b := by
    simpa only [hsource2.1] using hy2
  have hzero : lowDigit C d = 0 := by omega
  have hsplit := Nat.mod_add_div (C+d) 10
  have hsum : C+d = 10*c := by
    change (C+d)%10 = 0 at hzero
    change (C+d)/10 = c at hy3
    omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with hb0 | hb1
  · have hc0 : c = 0 := by
      simp only [hb0,SevenColumn.carry,Nat.mul_zero,Nat.add_zero] at hcarry
      omega
    have hC0 : C = 0 := by omega
    simp only [hb0,hc0,hC0,SevenColumn.lowDigit,Nat.mul_zero,
      Nat.add_zero,Nat.reduceMod] at hv2
    exact Or.inl (by omega)
  · have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with hc0 | hc1
    · have hC0 : C = 0 := by omega
      simp only [hb1,hc0,hC0,SevenColumn.lowDigit,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hv2
      exact Or.inl (by omega)
    · have hd' : d = 0 ∨ d = 1 := by omega
      rcases hd' with hd0 | hd1
      · have hC10 : C = 10 := by omega
        simp only [hb1,hc1,hC10,SevenColumn.lowDigit,Nat.mul_one,
          Nat.reduceAdd,Nat.reduceMod] at hv2
        exact Or.inr (by omega)
      · have hC9 : C = 9 := by omega
        simp only [hb1,hc1,hC9,SevenColumn.lowDigit,Nat.mul_one,
          Nat.reduceAdd,Nat.reduceMod] at hv2
        exact Or.inl (by omega)

theorem actual_one_nine_seventeen_zero_fifth_fourth
    (t L w : Nat) (digits : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [1,9,17,w,0]) :
    w = 9 ∨ w = 10 := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  change columnSum digits L 0 = 1 at h0
  change columnSum digits L 1 = 9 at h1
  change columnSum digits L 2 = 17 at h2
  change columnSum digits L 3 = w at h3
  change columnSum digits L 4 = 0 at h4
  have had := canonical_admissible _ _ _ hd
  have hL6 : 6 ≤ L := by
    by_cases h6 : 6 ≤ L
    · exact h6
    · have hfive : L = 5 := by omega
      have hsym := had.2.2.2.1 0 (by omega)
      have hindex : L-1-0 = 4 := by omega
      rw [hindex] at hsym
      omega
  have ht := actual_width_four_positive t L digits (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmap : ∀ i, i < L → nextColumns q K i = columnSum digits L i := hcols
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hn : DecimalDigits.carry q K = 0
    · have hip1 : wordPrefix (nextColumns q K) 1 = [1] := by
        change [nextColumns q K 0] = [1]
        rw [hmap 0 (by omega),h0]
      have hno := nongrowing_prefix q K 1 [1] ha (by omega) hn hip1
      obtain ⟨A,z,_tail,hs,hA,hz,hy,hv,_htail⟩ :=
        Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons hno
      obtain ⟨hA0,_hport,_hlow⟩ :=
        Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
          1 A 0 0 z (by decide) (by decide) (by decide)
          hA (by decide) hz hy hv
      have hq0 := congrArg (fun s : List Nat => s.getD 0 0) hs
      change q 0 = A at hq0
      have hpositive := ha.2.1
      have hAzero : A = 0 := hA0
      omega
    · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hip4 : wordPrefix (nextColumns q K) 4 = [1,9,17,w] := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3] = [1,9,17,w]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),h0,h1,h2,h3]
  obtain ⟨hq0,_oldtail⟩ := growing_four_frame 1 9 17 w
    (by decide) (by decide) q K ha (by omega) ho hip4
  have htail := actual_overflowTail q K 1 4 ha (by decide) hK ho
  have hlast : K-1+1 = K := by omega
  rw [Nat.sub_self,hlast,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest : segment (nextColumns q K) 1 4 = [9,17,w,0] := by
    change [nextColumns q K 1,nextColumns q K 2,nextColumns q K 3,
      nextColumns q K 4] = [9,17,w,0]
    rw [hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega),
      hmap 4 (by omega),h1,h2,h3,h4]
  rw [hrest,hq0] at htail
  change OverflowTail [9,17,w,0] (segment q 1 4) 10 1 1 at htail
  exact one_nine_seventeen_zero_fifth_growing w _ htail

#print axioms actual_one_nine_seventeen_zero_fifth_fourth

end Actual196TwoFourteenOuterOneZero
