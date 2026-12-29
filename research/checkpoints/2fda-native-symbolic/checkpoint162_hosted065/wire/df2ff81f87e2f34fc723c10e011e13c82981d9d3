import P196.Actual196FiveFamilyFinalFReuse
import P196.Actual196NineNineSixteenIncomingModes

/-!
Complete incoming restriction of the four D9 residual prefixes
[9,9,14,5+9*a,4+9*b]. All current and earlier canonical digits are retained.

The first predecessor is nongrowing. Its source-nine arm is retained here;
the separate historical [4,9,17,v<=8] exclusion is not assumed by this file.
The other arm has two nongrowing steps followed by a genuine growing step.
That SAME growing step forces a+b>=1 and the exact fifth-source alternatives.

The mode theorem, nongrowing uniqueness, generic growing balances and
[2,7,8,*] incoming mode are reused from accepted public interfaces.
The structural image/transport pattern has zero helper novelty.
No inverse enumeration, finite predecessor table, or new axiom
is used. This source has not entered Lean.
-/
namespace Actual196D9NineNineFourteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem five_image
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4] =
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega),hcols 4 (by omega)]

private theorem residual_width_nine
    (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hL : 5 ≤ L)
    (hp : wordPrefix q 5 = [9,9,14,5+9*a,4+9*b]) : 9 ≤ L := by
  have h0 := congrArg (fun p : List Nat => p.getD 0 0) hp
  have h1 := congrArg (fun p : List Nat => p.getD 1 0) hp
  have h2 := congrArg (fun p : List Nat => p.getD 2 0) hp
  have h3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  have h4 := congrArg (fun p : List Nat => p.getD 4 0) hp
  change q 0 = 9 at h0
  change q 1 = 9 at h1
  change q 2 = 14 at h2
  change q 3 = 5+9*a at h3
  change q 4 = 4+9*b at h4
  by_cases hlarge : 9 ≤ L
  · exact hlarge
  · have hcases : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 4 at hs
      rw [h0,h4] at hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1 = q 4 at hs
      rw [h1,h4] at hs
      omega
    · have hs := ha.2.2.2.1 2 (by decide)
      change q 2 = q 4 at hs
      rw [h2,h4] at hs
      omega
    · have hs := ha.2.2.2.1 3 (by decide)
      change q 3 = q 4 at hs
      rw [h3,h4] at hs
      omega

private theorem upper_tail_witness (a b : Nat) (ha : a < 2) (hb : b < 2) :
    NoOverflow [14,5+9*a,4+9*b] [17,2+4*a,2+4*b+10*a] 0 1 := by
  have hac : a = 0 ∨ a = 1 := by omega
  have hbc : b = 0 ∨ b = 1 := by omega
  rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
  · exact (NoOverflow.cons (a := 17) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))
  · exact (NoOverflow.cons (a := 17) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 6) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))
  · exact (NoOverflow.cons (a := 17) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 6) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 12) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))
  · exact (NoOverflow.cons (a := 17) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 6) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))

private theorem lower_tail_witness (a b : Nat) (ha : a < 2) (hb : b < 2) :
    NoOverflow [14,5+9*a,4+9*b] [16,12+4*a,1+5*b+10*a] 1 1 := by
  have hac : a = 0 ∨ a = 1 := by omega
  have hbc : b = 0 ∨ b = 1 := by omega
  rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
  · exact (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 12) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 1) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))
  · exact (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 12) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 6) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))
  · exact (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 11) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))
  · exact (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 16) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 16) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))

private theorem nine_nine_fourteen_nongrowing_sources
    (a b : Nat) (ha : a < 2) (hb : b < 2)
    (s : List Nat)
    (h : NoOverflow [9,9,14,5+9*a,4+9*b] s 0 0) :
    s = [4,9,17,2+4*a,2+4*b+10*a] ∨
      s = [4,14,16,12+4*a,1+5*b+10*a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hsafety : ∀ v, v ∈ [14,5+9*a,4+9*b] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩ <;> omega
  rcases Actual196NineNineSixteenIncomingModes.nine_zero_one_sources
      a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    have hrest := interior_nongrowing_unique [14,5+9*a,4+9*b]
      _ [17,2+4*a,2+4*b+10*a] 0 1 hsafety
      (by decide) (by decide) tail1 (upper_tail_witness a b ha hb)
    left
    rw [hs0,hs1,heq0,heq1,hrest]
  · rw [hlow1,hport1] at tail1
    have hrest := interior_nongrowing_unique [14,5+9*a,4+9*b]
      _ [16,12+4*a,1+5*b+10*a] 1 1 hsafety
      (by decide) (by decide) tail1 (lower_tail_witness a b ha hb)
    right
    rw [hs0,hs1,heq0,heq1,hrest]

private theorem second_nongrowing_witness
    (a b : Nat) (ha : a < 2) (hb : b < 2) :
    NoOverflow [4,14,16,12+4*a,1+5*b+10*a]
      [2,7,8,6+2*a,5*a+3*b] 0 0 := by
  have hac : a = 0 ∨ a = 1 := by omega
  have hbc : b = 0 ∨ b = 1 := by omega
  rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
  · exact (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 7) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 6) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 0) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))))
  · exact (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 7) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 6) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 3) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))))
  · exact (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 7) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 5) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))))
  · exact (NoOverflow.cons (a := 2) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 7) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.cons (a := 8) (z := 0)
      (by decide) (by decide) (by decide) (by decide)
      (NoOverflow.nil _ _))))))

private theorem second_nongrowing_source
    (a b : Nat) (ha : a < 2) (hb : b < 2) (s : List Nat)
    (h : NoOverflow [4,14,16,12+4*a,1+5*b+10*a] s 0 0) :
    s = [2,7,8,6+2*a,5*a+3*b] := by
  have hsafety : ∀ v, v ∈ [4,14,16,12+4*a,1+5*b+10*a] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩ <;> omega
  exact interior_nongrowing_unique _ s [2,7,8,6+2*a,5*a+3*b]
    0 0 hsafety (by decide) (by decide) h
    (second_nongrowing_witness a b ha hb)

def D9GrowingFifthCases (a b r n z D : Nat) : Prop :=
  (a+b = 1 ∧
    ((n = 0 ∧ D = 0) ∨ (n = 1 ∧ r = 1 ∧ z = 1 ∧ D = 9))) ∨
  (a = 1 ∧ b = 1 ∧ D = 3+9*n)

private theorem growing_fifth_cases
    (a b r n z D : Nat) (ha : a < 2) (hb : b < 2)
    (hr : r < 2) (hn : n < 2) (hz : z < 2) (hD : D < 19)
    (hy : SevenColumn.carry (3+2*a+9*r) n = r)
    (hv : 5*a+3*b = lowDigit D r + lowDigit (3+2*a+9*r) n)
    (hnext : SevenColumn.carry D z = n) :
    1 ≤ a+b ∧ SevenColumn.carry D r = n ∧
      D9GrowingFifthCases a b r n z D := by
  have hbound := growing_output_bounds (3+2*a) r (5*a+3*b) D n hr hn hy hv
  have hnonzero : 1 ≤ a+b := by omega
  have hab : a+b = 1 ∨ (a = 1 ∧ b = 1) := by omega
  rcases hab with hone | ⟨ha1,hb1⟩
  · have hemit : 3+2*a = lowDigit D r + lowDigit (3+2*a+9*r) n := by
      omega
    obtain ⟨hDeq,hlow⟩ := growing_zero_balance
      (3+2*a) r D n z hr hD hn hz hy hemit hnext
    have hshape : D9GrowingFifthCases a b r n z D := by
      left
      refine ⟨hone,?_⟩
      have hncase : n = 0 ∨ n = 1 := by omega
      rcases hncase with hn0 | hn1
      · left
        exact ⟨hn0,by omega⟩
      · right
        have hD9 : D = 9 := by omega
        have hr1 : r = 1 := by
          rw [hD9,hn1] at hlow
          simp only [SevenColumn.carry] at hlow
          omega
        have hz1 : z = 1 := by
          rw [hD9,hn1] at hnext
          simp only [SevenColumn.carry] at hnext
          omega
        exact ⟨hn1,hr1,hz1,hD9⟩
    exact ⟨hnonzero,hlow,hshape⟩
  · have hy' : SevenColumn.carry (5+9*r) n = r := by
      simpa only [ha1,Nat.mul_one] using hy
    have hv' : 5+3 = lowDigit D r + lowDigit (5+9*r) n := by
      simpa only [ha1,hb1,Nat.mul_one] using hv
    obtain ⟨hDeq,hlow⟩ := growing_source_balance 5 3 r D n z
      (by decide) (by decide) hr hD hn hz hy' hv' hnext
    exact ⟨hnonzero,hlow,Or.inr ⟨ha1,hb1,hDeq⟩⟩

private theorem two_seven_eight_growing_five_shape
    (a b : Nat) (ha : a < 2) (hb : b < 2) (s : List Nat)
    (h : OverflowTail [7,8,6+2*a,5*a+3*b] s 11 1 1) :
    ∃ p q r n z D, p < 2 ∧ q < 2 ∧ r < 2 ∧ n < 2 ∧ z < 2 ∧ D < 19 ∧
      s = [5+9*p,3+9*q,3+2*a+9*r,D] ∧
      SevenColumn.carry (3+2*a+9*r) n = r ∧
      5*a+3*b = lowDigit D r + lowDigit (3+2*a+9*r) n ∧
      SevenColumn.carry D z = n ∧
      SevenColumn.carry D r = n ∧ 1 ≤ a+b ∧
      D9GrowingFifthCases a b r n z D := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨pnext,hpnext,hrevA⟩ := tail0.outer_carry
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 2 5 1 A p pnext
    (by decide) (by decide) (by decide) hA hp hpnext hy0 hv0 hrevA
  rw [hAlow,hAeq] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨qnext,hqnext,hrevB⟩ := tail1.outer_carry
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 5 3 p B q qnext
    (by decide) (by decide) hp hB hq hqnext hy1 hv1 hrevB
  rw [hBlow,hBeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨rnext,hrnext,hrevC⟩ := tail2.outer_carry
  have hv2' : 3+(3+2*a) = lowDigit C q + lowDigit (3+9*q) r := by
    omega
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 3 (3+2*a) q C r rnext
    (by omega) (by omega) hq hC hr hrnext hy2 hv2' hrevC
  rw [hClow,hCeq] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨z,hz,hnext⟩ := tail3.outer_carry
  obtain ⟨hnonzero,hlow,hcases⟩ :=
    growing_fifth_cases a b r n z D ha hb hr hn hz hD hy3 hv3 hnext
  cases tail3
  refine ⟨p,q,r,n,z,D,hp,hq,hr,hn,hz,hD,?_,
    hy3,hv3,hnext,hlow,hnonzero,hcases⟩
  rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hCeq]

structure D9NongrowingFiveStep
    (t L : Nat) (digits earlier : Nat → Nat) (p : List Nat) : Prop where
  canonical : Canonical (orbit 196 (t-1)) earlier L
  time_decreases : t-1 < t
  next_width : nextWidth (columnSum earlier L) L = L
  full_map : ∀ i, i < L →
    nextColumns (columnSum earlier L) L i = columnSum digits L i
  mode : DecimalDigits.carry (columnSum earlier L) L = 0
  input_prefix : wordPrefix (columnSum digits L) 5 = p
  equations : NoOverflow p (wordPrefix (columnSum earlier L) 5) 0 0

private theorem actual_nongrowing_five_step
    (t L : Nat) (digits : Nat → Nat) (p : List Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = p)
    (hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = p →
      DecimalDigits.carry q K = 0) :
    ∃ earlier, D9NongrowingFiveStep t L digits earlier p := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L digits (by omega) hd
  obtain ⟨earlier,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  let q := columnSum earlier K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change ∀ i, i < L → nextColumns q K i = columnSum digits L i at hcols
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (five_image q K L digits (by omega) hcols).trans hp
  have ho := hmode q K hq hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 5 p hq hK ho hip
  subst K
  exact ⟨earlier,he,by omega,hw,hcols,ho,hp,hno⟩

structure D9TwoSevenEightGrowingHistory
    (t L a b : Nat) (digits : Nat → Nat) : Prop where
  original : Canonical (orbit 196 t) digits L
  input_prefix : wordPrefix (columnSum digits L) 5 = [2,7,8,6+2*a,5*a+3*b]
  original_bits : a < 2 ∧ b < 2
  bits_nonzero : 1 ≤ a+b
  earlier :
    ∃ e K p q r n z D, Canonical (orbit 196 (t-1)) e K ∧
      8 ≤ K ∧ K+1 = L ∧ K < L ∧ t-1 < t ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum digits L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      p < 2 ∧ q < 2 ∧ r < 2 ∧ n < 2 ∧ z < 2 ∧ D < 19 ∧
      wordPrefix (columnSum e K) 5 = [11,5+9*p,3+9*q,3+2*a+9*r,D] ∧
      OverflowTail [7,8,6+2*a,5*a+3*b] (segment (columnSum e K) 1 4) 11 1 1 ∧
      SevenColumn.carry (3+2*a+9*r) n = r ∧
      5*a+3*b = lowDigit D r + lowDigit (3+2*a+9*r) n ∧
      SevenColumn.carry D z = n ∧ SevenColumn.carry D r = n ∧
      D9GrowingFifthCases a b r n z D

private theorem actual_two_seven_eight_growing_history
    (t L a b : Nat) (digits : Nat → Nat) (ht : 2 ≤ t) (hL : 9 ≤ L)
    (ha : a < 2) (hb : b < 2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [2,7,8,6+2*a,5*a+3*b]) :
    D9TwoSevenEightGrowingHistory t L a b digits := by
  have hp4 := congrArg (fun p : List Nat => p.take 4) hp
  change wordPrefix (columnSum digits L) 4 = [2,7,8,6+2*a] at hp4
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    Actual196NineNineSixteenIncomingModes.actual_two_seven_eight_growing_predecessor
      (6+2*a) t L digits ht (by omega) hd hp4
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hK : 8 ≤ K := by omega
  change DecimalDigits.carry q K = 1 at ho
  change ∀ i, i < L → nextColumns q K i = columnSum digits L i at hcols
  have hip := (five_image q K L digits (by omega) hcols).trans hp
  have hip4 := congrArg (fun p : List Nat => p.take 4) hip
  change wordPrefix (nextColumns q K) 4 = [2,7,8,6+2*a] at hip4
  obtain ⟨hhead,_hfour⟩ := growing_four_frame 2 7 8 (6+2*a)
    (by decide) (by decide) q K hq (by omega) ho hip4
  have htail := actual_overflowTail q K 1 4 hq (by decide) (by omega) ho
  rw [Nat.sub_self,show K-1+1=K by omega,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 4 = [7,8,6+2*a,5*a+3*b] at hrest
  rw [hrest,hhead] at htail
  change OverflowTail [7,8,6+2*a,5*a+3*b] (segment q 1 4) 11 1 1 at htail
  obtain ⟨p,qbit,r,n,z,D,hpbit,hqbit,hr,hn,hz,hD,hsource,
    hy,hv,hnext,hlow,hnonzero,hcases⟩ :=
    two_seven_eight_growing_five_shape a b ha hb _ htail
  have hprefix : wordPrefix q 5 = [11,5+9*p,3+9*qbit,3+2*a+9*r,D] := by
    change q 0 :: segment q 1 4 = _
    rw [hhead,hsource]
  refine ⟨hd,hp,⟨ha,hb⟩,hnonzero,e,K,p,qbit,r,n,z,D,he,hK,hKL,
    by omega,by omega,hw,hcols,ho,hpbit,hqbit,hr,hn,hz,hD,hprefix,htail,
    hy,hv,hnext,hlow,hcases⟩

structure NineNineFourteenIncomingHistory
    (t L a b : Nat) (digits : Nat → Nat) : Prop where
  original : Canonical (orbit 196 t) digits L
  input_prefix : wordPrefix (columnSum digits L) 5 = [9,9,14,5+9*a,4+9*b]
  original_bits : a < 2 ∧ b < 2
  width_lower : 9 ≤ L
  time_lower : 4 ≤ t
  earlier :
    ∃ e, D9NongrowingFiveStep t L digits e [9,9,14,5+9*a,4+9*b] ∧
      ((wordPrefix (columnSum e L) 5 = [4,9,17,2+4*a,2+4*b+10*a]) ∨
       (wordPrefix (columnSum e L) 5 = [4,14,16,12+4*a,1+5*b+10*a] ∧
        ∃ f, D9NongrowingFiveStep (t-1) L e f [4,14,16,12+4*a,1+5*b+10*a] ∧
          wordPrefix (columnSum f L) 5 = [2,7,8,6+2*a,5*a+3*b] ∧
          D9TwoSevenEightGrowingHistory (t-2) L a b f))

theorem actual_nine_nine_fourteen_incoming_history
    (t L a b : Nat) (digits : Nat → Nat)
    (hL : 5 ≤ L) (ha : a < 2) (hb : b < 2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [9,9,14,5+9*a,4+9*b]) :
    NineNineFourteenIncomingHistory t L a b digits := by
  have had : Admissible L (columnSum digits L) := canonical_admissible _ _ _ hd
  have hL9 := residual_width_nine _ L a b had hL hp
  have ht4 := Actual196FiveFamilyFinalFReuse.actual_width_seven_time
    t L digits (by omega) hd
  obtain ⟨e,he⟩ := actual_nongrowing_five_step t L digits
    [9,9,14,5+9*a,4+9*b] (by omega) hd hp (by
      intro q K hq hK hforward
      have hthree := congrArg (fun p : List Nat => p.take 3) hforward
      change wordPrefix (nextColumns q K) 3 = [9,9,14] at hthree
      exact Actual196FiveFamilyFinalFReuse.forward_nine_nine_large_nongrowing
        q K 14 hq (by omega) (by decide) hthree)
  have hsource := nine_nine_fourteen_nongrowing_sources a b ha hb _ he.equations
  refine ⟨hd,hp,⟨ha,hb⟩,hL9,ht4,e,he,?_⟩
  rcases hsource with hupper | hlower
  · exact Or.inl hupper
  · apply Or.inr
    refine ⟨hlower,?_⟩
    obtain ⟨f,hf⟩ := actual_nongrowing_five_step (t-1) L e
      [4,14,16,12+4*a,1+5*b+10*a] (by omega) he.canonical hlower (by
        intro q K hq hK hforward
        have hzero := congrArg (fun p : List Nat => p.getD 0 0) hforward
        have hone := congrArg (fun p : List Nat => p.getD 1 0) hforward
        change nextColumns q K 0 = 4 at hzero
        change nextColumns q K 1 = 14 at hone
        exact Actual196NineNineSixteenIncomingModes.forward_four_fourteen_nongrowing
          q K hq (by omega) hzero hone)
    have hfsource := second_nongrowing_source a b ha hb _ hf.equations
    have hfcanonical : Canonical (orbit 196 (t-2)) f L := by
      simpa only [Nat.sub_sub] using hf.canonical
    have hgrowing := actual_two_seven_eight_growing_history (t-2) L a b f
      (by omega) hL9 ha hb hfcanonical hfsource
    exact ⟨f,hf,hfsource,hgrowing⟩

#print axioms actual_nine_nine_fourteen_incoming_history

end Actual196D9NineNineFourteenIncoming
