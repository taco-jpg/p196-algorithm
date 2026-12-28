import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction
import P196.Direct196Overflow.ZeroGapBSecondActual

/-!
The nongrowing-first arm of the actual six-eight-eight history is impossible
at the stated time. The independent growing-first arm, both u values, every
remaining source bit and every genuine terminal reverse carry are retained.
Eight private structural utilities are exact attributed parent copies.
The private one-eleven adapter reuses accepted actual-head and front-jump APIs.
No finite inverse evaluation or proof execution is part of this source package.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortNongrowingFirstExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext (NextGrowingSources)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

private theorem nongrowing_prefix
    (q : Nat → Nat) (K n : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

private theorem short_forward_nongrowing
    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 p.length)
      (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = v+9 := by
      simpa only [overflowFirst,if_pos hv9] using heq.symm
    have hlow : SevenColumn.carry (v+9) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 p.length = p at hrest
    rw [hrest,hzero,hlow] at htail
    exact False.elim (hdead _ htail)

/-- The two possible third coefficients require opposite fourth-source bounds. -/
def FourthSeparation (b A : Nat) : Prop :=
  (b = 0 ∧ 14 ≤ A) ∨ (b = 1 ∧ A ≤ 2)

/-- The lower-boundary emission forces source nine and its exact low carry. -/
theorem six_five_one_plus_growing_impossible
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : OverflowTail [5,1+5*b] s 15 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,hy,hout,tail⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance 6 1 a z
    (by decide) (by decide) ha hz hy hout
  rw [hlow,ha9,hz0] at tail
  obtain ⟨a2,z2,_r2,_hs2,_ha2,hz2,hy2,hout2,_tail2⟩ := overflow_uncons tail
  have hz20 : z2 = 0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  simp only [SevenColumn.lowDigit,hz20] at hout2
  omega

theorem twelve_ten_three_plus_nongrowing_source
    (b B : Nat) (hb : b < 2) (hB : 1 ≤ B) (hB13 : B ≤ 13) (hB9 : B ≠ 9)
    (s : List Nat) (h : NoOverflow [12,10,3+9*b,B] s 0 0) :
    s = [6,5,1+5*b,10*(1-b)+B/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 6 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 10 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (3+9*b) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1+5*b := by omega
  have hz2' : z2 = 1-b := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique B a3 0 (1-b) z3
    hB (by omega) hB9 ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 10*(1-b)+B/2 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- This includes a possible zero target and uses its exact high port. -/
theorem separated_fourth_source
    (b B a z : Nat) (hb : b < 2) (hB13 : B ≤ 13)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1-b)
    (hv : 10*(1-b)+B/2 = lowDigit a 1 + lowDigit a z) :
    FourthSeparation b a := by
  have hsource := Nat.mod_add_div (a+1) 10
  have hreverse := Nat.mod_add_div (a+z) 10
  by_cases hb0 : b = 0
  · apply Or.inl
    refine ⟨hb0,?_⟩
    simp only [hb0,Nat.sub_zero,Nat.mul_one,SevenColumn.carry] at hy
    have hlow : (a+1)/10 = 1 := by omega
    simp only [hb0,Nat.sub_zero,Nat.mul_one,SevenColumn.lowDigit] at hv
    omega
  · have hb1 : b = 1 := by omega
    apply Or.inr
    refine ⟨hb1,?_⟩
    simp only [hb1,Nat.sub_self,SevenColumn.carry] at hy
    have ha10 : a < 10 := by omega
    by_cases ha9 : a = 9
    · have hz0 : z = 0 := by omega
      have hbad : B/2 = 9 := by
        simpa [hb1,ha9,hz0,SevenColumn.lowDigit] using hv
      omega
    · have hlow : (a+1)/10 = 0 := by omega
      simp only [hb1,Nat.sub_self,Nat.mul_zero,Nat.zero_add,
        SevenColumn.lowDigit] at hv
      omega

theorem six_five_one_plus_nongrowing_source
    (b B : Nat) (hb : b < 2) (hB13 : B ≤ 13)
    (s : List Nat) (h : NoOverflow [6,5,1+5*b,10*(1-b)+B/2] s 0 0) :
    ∃ A, s = [3,2,10+3*b,A] ∧ FourthSeparation b A := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 5 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (1+5*b) a2 0 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10+3*b := by omega
  have hz2' : z2 = 1-b := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hsep := separated_fourth_source b B a3 z3 hb hB13 ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,?_,hsep⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

/-- The fourth constructor supplies the reverse port that fixes the third source. -/
theorem three_two_ten_plus_growing_impossible
    (b A : Nat) (hb : b < 2) (hsep : FourthSeparation b A)
    (s : List Nat) (h : OverflowTail [2,10+3*b,A] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨_hp,hz1',h1,hlow1⟩ := growing_minus_one_balance 3 1 a1 z1
    (by decide) (by decide) ha1 hz1 hy1 hv1
  rw [hlow1,h1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hz2' : z2 = 0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hz2'] at tail2
  obtain ⟨a3,z3,_s4,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hsource := Nat.mod_add_div (a2+1) 10
  have h2 : a2 = 3*b := by
    simp only [SevenColumn.lowDigit,hz2'] at hv2
    simp only [SevenColumn.carry] at hy3
    omega
  have hlow2 : SevenColumn.carry a2 1 = 0 := by
    rw [h2]
    simp only [SevenColumn.carry]
    omega
  rw [hlow2,h2] at hv3
  have hmod : a3%10 < 10 := Nat.mod_lt _ (by decide)
  rcases hsep with ⟨hb0,hA⟩ | ⟨hb1,hA⟩
  · simp only [hb0,SevenColumn.lowDigit] at hv3
    omega
  · simp only [hb1,SevenColumn.lowDigit] at hv3
    omega

theorem three_two_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,2] s 0 0) :
    s = [1,11] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 2 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,h0,h1]

/-- This interface adapter composes two accepted SAME-row APIs; no one-eleven proof is duplicated. -/
private theorem actual_one_eleven_from_accepted
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [1,11]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.headD 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 1 at h0
  change nextColumns q K 1 = 11 at h1
  have hz := ZeroGapBSecondActual.front_jump_no_overflow q K ha (by omega) (by omega)
  omega

/-- Both predecessor modes are ruled out on the SAME canonical earlier row. -/
theorem actual_three_two_separated_impossible
    (t L b A : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hb : b < 2)
    (hsep : FourthSeparation b A)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,2,10+3*b,A]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 3 [2,10+3*b,A] (by decide) (by decide)
    (three_two_ten_plus_growing_impossible b A hb hsep) q K ha (by change 4 ≤ K; omega) hip
  have hK : K = L := by simpa [nextWidth,ho] using hwidth
  have htwo := congrArg (List.take 2) hip
  change wordPrefix (nextColumns q K) 2 = [3,2] at htwo
  have hno := nongrowing_prefix q K 2 [3,2] ha (by omega) ho htwo
  have hs := three_two_nongrowing_source _ hno
  exact actual_one_eleven_from_accepted (t-1) K e
    (by omega) (by omega) he hs

theorem actual_six_five_one_plus_impossible
    (t L b B : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hb : b < 2) (hB13 : B ≤ 13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,5,1+5*b,10*(1-b)+B/2]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hthree := congrArg (List.take 3) hip
  change wordPrefix (nextColumns q K) 3 = [6,5,1+5*b] at hthree
  have ho := short_forward_nongrowing 6 [5,1+5*b] (by decide) (by decide)
    (six_five_one_plus_growing_impossible b hb) q K ha (by change 3 ≤ K; omega) hthree
  have hK : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [6,5,1+5*b,10*(1-b)+B/2]
    ha (by omega) ho hip
  obtain ⟨A,hs,hsep⟩ := six_five_one_plus_nongrowing_source b B hb hB13 _ hno
  exact actual_three_two_separated_impossible (t-1) K b A e
    (by omega) (by omega) hb hsep he hs

/-- Reflection excludes width four before any fourth interior emission is used. -/
theorem twelve_last_not_twelve_width
    (L b B : Nat) (q : Nat → Nat) (hL : 4 ≤ L) (hB12 : B ≠ 12)
    (ha : Admissible L q) (hp : wordPrefix q 4 = [12,10,3+9*b,B]) :
    5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 12 at h0
  change q 3 = B at h3
  by_cases hfour : L = 4
  · have hsym := ha.2.2.2.1 0 (by omega)
    rw [hfour] at hsym
    change q 0 = q 3 at hsym
    rw [h0,h3] at hsym
    omega
  · omega

theorem actual_twelve_ten_three_plus_window_impossible
    (t L b B : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hb : b < 2)
    (hB : 1 ≤ B) (hB13 : B ≤ 13) (hB9 : B ≠ 9) (hB12 : B ≠ 12)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,10,3+9*b,B]) : False := by
  have hLfive := twelve_last_not_twelve_width L b B (columnSum d L)
    hL hB12 (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hK : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [12,10,3+9*b,B] ha (by omega) ho hip
  have hs := twelve_ten_three_plus_nongrowing_source b B hb hB hB13 hB9 _ hno
  exact actual_six_five_one_plus_impossible (t-1) K b B e
    (by omega) (by omega) hb hB13 he hs

/-- The four allowed fourth coefficients keep both u values and the whole final bit. -/
theorem retained_fourth_window
    (u c : Nat) (hu : u = 9 ∨ u = 14) (hc : c < 2) :
    1 ≤ u/2-3+9*c ∧ u/2-3+9*c ≤ 13 ∧
      u/2-3+9*c ≠ 9 ∧ u/2-3+9*c ≠ 12 := by
  rcases hu with rfl | rfl <;> omega

theorem actual_twelve_growing_family_impossible
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [12,1+9*a,3+9*b,u/2-3+9*c]) : False := by
  have ha1 := actual_twelve_first_growing_bit_one t L a b (u/2-3+9*c) d
    ht hL ha hb hd hp
  have hp' : wordPrefix (columnSum d L) 4 = [12,10,3+9*b,u/2-3+9*c] := by
    simpa only [ha1] using hp
  obtain ⟨hB,hB13,hB9,hB12⟩ := retained_fourth_window u c hu hc
  exact actual_twelve_ten_three_plus_window_impossible t L b (u/2-3+9*c) d
    ht hL hb hB hB13 hB9 hB12 hd hp'

/-- The surviving arm keeps every genuine row, width, pointwise map and final port. -/
def GrowingFirstSixEightEightTwoStepHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
  (u = 9 ∨ u = 14) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ a b c r, FourColumnGrowingPorts (columnSum e K) K a b c r (u-6) ∧
        wordPrefix (columnSum e K) 4 = [15,2+9*a,6+9*b,u-6+9*c] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 4 =
            [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]

theorem refine_six_eight_eight_growing_first_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L)
    (history : FirstBitSixEightEightTwoStepHistory u t L d) :
    GrowingFirstSixEightEightTwoStepHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,hchoice⟩ := history
  rcases hchoice with hN | hG
  · obtain ⟨_ho,hK,_hE,_hl3,_hl4,_hr4,
      f,H,hf,hH,_hfwidth,_hfcols,_hfo,a,b,c,_r,hports,hF,_ha1⟩ := hN
    exact False.elim (actual_twelve_growing_family_impossible (t-2) H u a b c f
      (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF)
  · exact ⟨hu,e,K,he,hwidth,hcols,hG⟩

theorem actual_six_eight_eight_growing_first_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    GrowingFirstSixEightEightTwoStepHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_growing_first_history t L u d ht hLfive
  exact actual_six_eight_eight_first_bit_history t L u d ht hL hu hd hp

def GrowingFirstTerminalSixStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 4 = [7,1,11,15+w] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 4 = [3,10,15,7] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        DecimalDigits.carry (columnSum g J) J = 1 ∧
        ∃ p, p < 2 ∧ wordPrefix (columnSum g J) 4 = [12,7+9*p,17,9] ∧
          DecimalDigits.carry (columnSum g J) 3 = 1 ∧
          DecimalDigits.carry (columnSum g J) 4 = 1 ∧
          DecimalDigits.carry (columnSum g J) (J-3) = 0 ∧
          DecimalDigits.carry (columnSum g J) (J-4) = 0 ∧ p = 1 ∧
          ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
            nextWidth (columnSum h N) N = J ∧
            (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            ∃ u, (u = 9 ∨ u = 14) ∧
              wordPrefix (columnSum h N) 4 = [6,8,8,u] ∧
              DecimalDigits.carry (columnSum h N) 3 = 0 ∧
              DecimalDigits.carry (columnSum h N) (N-3) = 1 ∧
              DecimalDigits.carry (columnSum h N) (N-4) = 1 ∧
              ((u = 9 ∧ DecimalDigits.carry (columnSum h N) 4 = 0) ∨
               (u = 14 ∧ DecimalDigits.carry (columnSum h N) 4 = 1)) ∧
              GrowingFirstSixEightEightTwoStepHistory u (t-4) N h


/-- Every earlier witness and both original carry4 alternatives survive the mode restriction. -/
theorem refine_terminal_six_step_growing_first_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 5 ≤ L)
    (history : FirstBitTerminalSixStepHistory w t L d) :
    GrowingFirstTerminalSixStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_growing_first_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_growing_first_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    GrowingFirstTerminalSixStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_six_step_growing_first_history w t L d ht hLfive
  exact actual_terminal_first_bit_history t L w d (by omega) hL hw hd hp

def GrowingFirstTerminalBranchGrowingHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ GrowingFirstTerminalSixStepHistory w t L d

theorem refine_terminal_branch_growing_first_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : FirstBitTerminalBranchGrowingHistory v w c t L d) :
    GrowingFirstTerminalBranchGrowingHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_six_step_growing_first_history w t L d
    ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_growing_first_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    GrowingFirstTerminalBranchGrowingHistory v w c t L d := by
  apply refine_terminal_branch_growing_first_history v w c t L d hw ht hL hd
  exact actual_both_ports_first_bit_terminal_history v w c t L d
    hw (by omega) hL hd hs

def GrowingFirstTerminalNongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      a+b+c+v+w ≤ 4 ∧
      wordPrefix (columnSum e K) 4 =
        [2,11+3*a,15*(1-a)+2*b,
          10*((10*(1-a)+(3+v+9*b)/2-1)%2)+
            (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2-(1-a))/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 1 ∧ b = 1 ∧ GrowingFirstTerminalBranchGrowingHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_growing_first_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 5 ≤ L)
    (history : FirstBitTerminalNongrowingBranchHistory a b c v w t L d) :
    GrowingFirstTerminalNongrowingBranchHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_growing_first_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_growing_first_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    GrowingFirstTerminalNongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_growing_first_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_first_bit_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def GrowingFirstTerminalRefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      GrowingFirstTerminalNongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_growing_first_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 12 ≤ t) (hL : 4 ≤ L)
    (history : FirstBitTerminalRefinedNextPredecessorHistory a b c v w t L d) :
    GrowingFirstTerminalRefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_growing_first_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def GrowingFirstTerminalZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 5 = [2,10,14,11+2*r,5+5*r+3*z] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0 ∧
              wordPrefix (columnSum h N) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
              r+w ≤ 1+v ∧
              ∃ i P, Canonical (orbit 196 (t-5)) i P ∧ P = N ∧
                nextWidth (columnSum i P) P = N ∧
                (∀ a, a < N → nextColumns (columnSum i P) P a = columnSum h N a) ∧
                DecimalDigits.carry (columnSum i P) P = 0 ∧
                wordPrefix (columnSum i P) 4 =
                  [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] ∧
                ∃ j Q, Canonical (orbit 196 (t-6)) j Q ∧ Q = P ∧
                  nextWidth (columnSum j Q) Q = P ∧
                  (∀ a, a < P → nextColumns (columnSum j Q) Q a = columnSum i P a) ∧
                  DecimalDigits.carry (columnSum j Q) Q = 0 ∧
                  wordPrefix (columnSum j Q) 4 = [1,8,10+v,7+3*v+w] ∧
                  ∃ l R, Canonical (orbit 196 (t-7)) l R ∧ R+1 = Q ∧
                    nextWidth (columnSum l R) R = Q ∧
                    (∀ a, a < Q → nextColumns (columnSum l R) R a = columnSum j Q a) ∧
                    DecimalDigits.carry (columnSum l R) R = 1 ∧
                    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
                      wordPrefix (columnSum l R) 4 =
                        [10,7+9*a,3+v+9*b,4+2*v+w+9*c] ∧
                      GrowingFirstTerminalRefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))


theorem refine_third_growing_growing_first_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L)
    (history : FirstBitTerminalZeroPortThirdGrowingNongrowingHistory t L d r z) :
    GrowingFirstTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hprevious⟩ := hG
    have hR : 4 ≤ R := by omega
    have hnext := refine_next_growing_first_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_growing_first_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    GrowingFirstTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_growing_first_history t L d r z ht hL
  exact actual_zero_ports_third_growing_first_bit_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_growing_growing_first_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 23 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources 0 (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [4,16,13,14,14] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 5 = [2,8,6,17,6] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,3,8,13] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              (∃ r z, r ≤ 1 ∧ z ≤ 1 ∧
                wordPrefix (columnSum h N) 5 = [10,3,0,8+9*r,5+9*z] ∧
                GrowingFirstTerminalZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_first_bit_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_growing_first_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms six_five_one_plus_growing_impossible
#print axioms twelve_ten_three_plus_nongrowing_source
#print axioms separated_fourth_source
#print axioms six_five_one_plus_nongrowing_source
#print axioms three_two_ten_plus_growing_impossible
#print axioms three_two_nongrowing_source
#print axioms actual_three_two_separated_impossible
#print axioms actual_six_five_one_plus_impossible
#print axioms twelve_last_not_twelve_width
#print axioms actual_twelve_ten_three_plus_window_impossible
#print axioms retained_fourth_window
#print axioms actual_twelve_growing_family_impossible
#print axioms refine_six_eight_eight_growing_first_history
#print axioms actual_six_eight_eight_growing_first_history
#print axioms refine_terminal_six_step_growing_first_history
#print axioms actual_terminal_growing_first_history
#print axioms refine_terminal_branch_growing_first_history
#print axioms actual_both_ports_growing_first_terminal_history
#print axioms refine_nongrowing_branch_growing_first_history
#print axioms actual_five_three_plus_growing_first_history
#print axioms refine_next_growing_first_history
#print axioms refine_third_growing_growing_first_history
#print axioms actual_zero_ports_third_growing_growing_first_history
#print axioms actual_nine_thirteen_bzero_third_growing_growing_first_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortNongrowingFirstExclusion
