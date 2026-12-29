import P196.Actual196ThreeFiveFourNineTwelveHistory

/-!
A small-third obstruction for [7,12,v] and [15,4,v], followed by a
SAME-witness restriction of the still-retained growing [6,10,9,b] arm.
The zero-third specialization of [15,4,v] was already proved in
IncomingRestrictions and receives no new credit here.
The original nongrowing terminal history is retained verbatim.
Source-only: Root owns strict/replay/imported verification.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem seven_twelve_nongrowing_initial
    (v : Nat) (s : List Nat) (h : NoOverflow [7,12,v] s 0 0) :
    ∃ C, s = [3,16,C] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      7 A 0 0 x (by decide) (by decide) (by decide)
      hA (by decide) hx hy0 hv0
  have h0 : A = 3 := by simpa using heq0
  have hx1 : x = 1 := by simpa using hport0
  rw [hlow0,hx1] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      12 B 0 1 y (by decide) (by decide) (by decide)
      hB (by decide) hy hy1 hv1
  have h1 : B = 16 := by simpa using heq1
  obtain ⟨C,_z,_s3,hs2,_hC,_hz,_hy2,_hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  cases tail2
  exact ⟨C,by rw [hs0,hs1,hs2,h0,h1]⟩

private theorem seven_twelve_growing_third_lower
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [12,v,w] s 16 1 1) : 4 ≤ v := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,r,_s2,_hs1,_hB,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAshape,hAlow⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      7 5 1 A p r (by decide) (by decide) (by decide) hA hp hr hy0 hv0 hy1
  rw [hAlow,hAshape] at hv1
  have hprev : 4 ≤ lowDigit (5+9*p) r := by
    have hpCases : p = 0 ∨ p = 1 := by omega
    rcases hpCases with rfl | rfl
    · have hsmall : 5+r < 10 := by omega
      change 4 ≤ (5+9*0+r)%10
      simp only [Nat.mul_zero,Nat.add_zero]
      rw [Nat.mod_eq_of_lt hsmall]
      omega
    · have hd : (14+r)/10 = 1 := by omega
      have hm := Nat.mod_add_div (14+r) 10
      rw [hd] at hm
      change 4 ≤ (5+9*1+r)%10
      simp only [Nat.mul_one,Nat.reduceAdd]
      omega
  omega

theorem actual_seven_twelve_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,12,v]) : False := by
  have ht3 :=
    Actual196FourteenSourceNineReturnSlice.actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases ho0 : DecimalDigits.carry q K = 0
    · have hno := nongrowing_prefix q K 3 [7,12,v] ha (by omega) ho0 hip
      obtain ⟨C,hs⟩ := seven_twelve_nongrowing_initial v _ hno
      have hfirst := congrArg (fun s : List Nat => s.getD 0 0) hs
      have hsecond := congrArg (fun s : List Nat => s.getD 1 0) hs
      change q 0 = 3 at hfirst
      change q 1 = 16 at hsecond
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_three_large_impossible
          (t-1) K e (by omega) (by omega) he hfirst
          (by change 13 ≤ q 1; omega))
    · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  let w := columnSum d L 3
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 12 at h1
  change columnSum d L 2 = v at h2
  have hp4 : wordPrefix (columnSum d L) 4 = [7,12,v,w] := by
    rw [prefix_four,h0,h1,h2]
  have hip4 := (image_four q K L d (by omega) hcols).trans hp4
  obtain ⟨_head,htail⟩ := growing_four_frame 7 12 v w
    (by decide) (by decide) q K ha hK ho hip4
  have hbound := seven_twelve_growing_third_lower v w _ htail
  omega

private theorem fifteen_four_nongrowing_small_source
    (v : Nat) (hv9 : v < 9) (s : List Nat)
    (h : NoOverflow [15,4,v] s 0 0) :
    ∃ C, C < 4 ∧ s = [7,12,C] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      15 A 0 0 x (by decide) (by decide) (by decide)
      hA (by decide) hx hy0 hv0
  have h0 : A = 7 := by simpa using heq0
  have hx1 : x = 1 := by simpa using hport0
  rw [hlow0,hx1] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      4 B 0 1 y (by decide) (by decide) (by decide)
      hB (by decide) hy hy1 hv1
  have h1 : B = 12 := by simpa using heq1
  have hy0 : y = 0 := by simpa using hport1
  rw [hlow1,hy0] at tail1
  obtain ⟨C,z,_s3,hs2,_hC,hz,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hsmall : C+z < 10 := by
    simp only [SevenColumn.carry] at hy2
    omega
  have hC9 : C ≤ 9 := by omega
  have hnot9 : C ≠ 9 := by
    intro heq
    have hz0 : z = 0 := by omega
    have hbad : v = 9 := by
      simpa only [heq,hz0,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hv2
    omega
  have hC8 : C ≤ 8 := by omega
  have hc1 : C+1 < 10 := by omega
  simp only [SevenColumn.lowDigit] at hv2
  rw [Nat.mod_eq_of_lt hc1,Nat.mod_eq_of_lt hsmall] at hv2
  have hC4 : C < 4 := by omega
  cases tail2
  exact ⟨C,hC4,by rw [hs0,hs1,hs2,h0,h1]⟩

theorem actual_fifteen_four_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [15,4,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hh := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 15 at hh
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [15,4,v] ha (by omega) ho hip
  obtain ⟨C,hC,hs⟩ := fifteen_four_nongrowing_small_source v hv _ hno
  exact actual_seven_twelve_small_impossible (t-1) K C e (by omega) hC he hs

def SixTenNineBothModesRestrictedHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7 ≤ L ∧ 4 ≤ b ∧ b ≤ 9 ∧
    wordPrefix (columnSum d L) 4 = [6,10,9,b] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
        columnSum e K 0 = 15 ∧
        OverflowTail [10,9,b] (segment (columnSum e K) 1 3) 15 1 1 ∧
        ∃ p r, p < 2 ∧ r < 2 ∧ (p = 1 ∨ r = 1) ∧
          wordPrefix (columnSum e K) 3 = [15,4+9*p,5+9*r] ∧
          DecimalDigits.carry (columnSum e K) 1 = 1 ∧
          DecimalDigits.carry (columnSum e K) 2 = p ∧
          DecimalDigits.carry (columnSum e K) 3 = r ∧
          DecimalDigits.carry (columnSum e K) (K-1) = p ∧
          DecimalDigits.carry (columnSum e K) (K-2) = r) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        NoOverflow [6,10,9,b] (wordPrefix (columnSum e K) 4) 0 0 ∧
        ∃ B z, B < 19 ∧ 9 ≤ B ∧ B ≤ 12 ∧ z < 2 ∧
          SevenColumn.carry B z = 1 ∧
          b = lowDigit B 0 + lowDigit B z ∧
          ((B = 9 ∧ z = 1 ∧ b = 9) ∨ (B = 12 ∧ b = 4+z)) ∧
          wordPrefix (columnSum e K) 4 = [3,5,4,B] ∧
          NineSixteenContinuationPorts (columnSum e K) K
            0 0 0 (SevenColumn.carry B 0) 0 0 1 z ∧
          ThreeFiveFourNineTwelveHistory (t-1) K B e))

theorem refine_six_ten_nine_both_modes
    (t L b : Nat) (d : Nat → Nat)
    (history : SixTenNineTerminalHistory t L b d) :
    SixTenNineBothModesRestrictedHistory t L b d := by
  obtain ⟨hd,hL,hb4,hb9,hp,e,K,he,hK,hw,hcols,hmode⟩ := history
  refine ⟨hd,hL,hb4,hb9,hp,e,K,he,hK,hw,hcols,?_⟩
  rcases hmode with hg | hn
  · obtain ⟨ho,hKL,h0,htail⟩ := hg
    let q := columnSum e K
    change q 0 = 15 at h0
    have ha : Admissible K q := canonical_admissible _ _ _ he
    have hip := (image_four q K L d (by omega) hcols).trans hp
    have hc1 : DecimalDigits.carry q 1 = 1 := by
      change (q 0+0)/10 = 1
      rw [h0]
    let p := DecimalDigits.carry q (K-1)
    let r := DecimalDigits.carry q (K-2)
    have hpbit : p < 2 := by
      have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
      change DecimalDigits.carry q (K-1) < 2
      omega
    have hrbit : r < 2 := by
      have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
      change DecimalDigits.carry q (K-2) < 2
      omega
    have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by
      have hi : K-1+1 = K := by omega
      rw [hi]
      exact ho
    have hu2 : DecimalDigits.carry q (K-2+1) = p := by
      have hi : K-2+1 = K-1 := by omega
      rw [hi]
    have e1 := congrArg (fun s : List Nat => s.getD 1 0) hip
    have e2 := congrArg (fun s : List Nat => s.getD 2 0) hip
    change nextColumns q K 1 = 10 at e1
    change nextColumns q K 2 = 9 at e2
    obtain ⟨h1,hc2⟩ :=
      Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
        q K 1 6 4 1 ha (by decide) (by omega) ho
        (by decide) (by decide) (by decide) h0 hc1 hu1 e1
    change q 1 = 4+9*p at h1
    change DecimalDigits.carry q 2 = p at hc2
    obtain ⟨h2,hc3⟩ :=
      Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
        q K 2 4 5 p ha (by decide) (by omega) ho
        (by decide) (by decide) hpbit h1 hc2 hu2 e2
    change q 2 = 5+9*r at h2
    change DecimalDigits.carry q 3 = r at hc3
    have hs : wordPrefix q 3 = [15,4+9*p,5+9*r] := by
      rw [prefix_three,h0,h1,h2]
    have hnotzero : p = 1 ∨ r = 1 := by
      by_cases hp1 : p = 1
      · exact Or.inl hp1
      · by_cases hr1 : r = 1
        · exact Or.inr hr1
        · have hp0 : p = 0 := by omega
          have hr0 : r = 0 := by omega
          have hbad : wordPrefix q 3 = [15,4,5] := by
            simpa only [hp0,hr0,Nat.mul_zero,Nat.add_zero] using hs
          exact False.elim
            (actual_fifteen_four_small_impossible (t-1) K 5 e
              (by omega) (by decide) he hbad)
    exact Or.inl ⟨ho,hKL,h0,htail,p,r,hpbit,hrbit,hnotzero,
      hs,hc1,hc2,hc3,rfl,rfl⟩
  · exact Or.inr hn

theorem six_ten_nine_both_modes_preserves
    (t L b : Nat) (d : Nat → Nat)
    (history : SixTenNineBothModesRestrictedHistory t L b d) :
    SixTenNineTerminalHistory t L b d := by
  obtain ⟨hd,hL,hb4,hb9,hp,e,K,he,hK,hw,hcols,hmode⟩ := history
  refine ⟨hd,hL,hb4,hb9,hp,e,K,he,hK,hw,hcols,?_⟩
  rcases hmode with hg | hn
  · obtain ⟨ho,hKL,h0,htail,_hnew⟩ := hg
    exact Or.inl ⟨ho,hKL,h0,htail⟩
  · exact Or.inr hn

#print axioms actual_seven_twelve_small_impossible
#print axioms actual_fifteen_four_small_impossible
#print axioms refine_six_ten_nine_both_modes
#print axioms six_ten_nine_both_modes_preserves

end Actual196TwoFourteenOuterOneZero
