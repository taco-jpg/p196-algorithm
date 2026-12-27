import P196.Actual196BSecondNongrowingRootOneLowSixthTwelve

/-!
Actual five-column descent from [16,11,11,8,u], 2<=u<=18.
Every ancestor is supplied by the actual orbit, with the entire forward
column map and width retained. Four nongrowing steps precede one growing
step. This transports the remaining branch; it is not a contradiction.
Private constructor/projection utilities are attributed copies from
LowSuffixTwelve; the boundary-18 scalar lemma is from LowFifthNonzeroBranch.
The source is a candidate pending independent review and strict Lean4.19.
-/
namespace Actual196BSecondNongrowingRootOneLowSixteenElevenTransport

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowSixthTwelve

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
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

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem nongrowing_five
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 5 = p) :
    NoOverflow p (wordPrefix q 5) 0 0 := by
  have h := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at h
  rw [hp] at h
  exact h

private theorem five_forward_nongrowing
    (v a b c d start x : Nat)
    (hfirst : overflowFirst v = start) (hport : SevenColumn.carry start 0 = x)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s start x 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = start := by
      rw [hfirst] at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)

private theorem eighteen_one_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 1 + lowDigit a z) :
    a = 8 ∧ z = 1 ∧ SevenColumn.carry a 1 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The supplied nongrowing prefix retains the final binary parameter. -/
theorem sixteen_eleven_eleven_eight_bounded_nongrowing_source
    (u : Nat) (s : List Nat)
    (hlo : 2 ≤ u) (hhi : u ≤ 18)
    (h : NoOverflow [16,11,11,8,u] s 0 0) :
    ∃ a, s = [8,5,15,13,a] ∧ 10 ≤ a ∧ a ≤ 18 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 16 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 8 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 11 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 5 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 15 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 8 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 13 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hb : 10 ≤ a4 ∧ a4 ≤ 18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    constructor <;> omega
  cases tail4
  refine ⟨a4,?_,hb.1,hb.2⟩
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3']

theorem eight_five_fifteen_thirteen_bounded_nongrowing_source
    (u : Nat) (s : List Nat)
    (hlo : 10 ≤ u) (hhi : u ≤ 18)
    (h : NoOverflow [8,5,15,13,u] s 0 0) :
    ∃ a, s = [4,2,17,16,a] ∧ 4 ≤ a ∧ a ≤ 8 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 4 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 5 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 2 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 17 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 13 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 16 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hb : 4 ≤ a4 ∧ a4 ≤ 8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    constructor <;> omega
  cases tail4
  refine ⟨a4,?_,hb.1,hb.2⟩
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3']

theorem four_two_seventeen_sixteen_bounded_nongrowing_source
    (u : Nat) (s : List Nat)
    (hlo : 4 ≤ u) (hhi : u ≤ 8)
    (h : NoOverflow [4,2,17,16,u] s 0 0) :
    ∃ a, s = [2,1,8,18,a] ∧ 1 ≤ a ∧ a ≤ 3 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 8 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 16 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 18 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hb : 1 ≤ a4 ∧ a4 ≤ 3 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    constructor <;> omega
  cases tail4
  refine ⟨a4,?_,hb.1,hb.2⟩
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3']

theorem two_one_eight_eighteen_bounded_nongrowing_source
    (u : Nat) (s : List Nat)
    (hlo : 1 ≤ u) (hhi : u ≤ 3)
    (h : NoOverflow [2,1,8,18,u] s 0 0) :
    ∃ a, s = [1,0,14,8,a] ∧ 10 ≤ a ∧ a ≤ 11 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 0 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 14 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := eighteen_one_zero_ports a3 z3 ha3 hz3 hy3 hv3
  have heq3' : a3 = 8 := heq3
  have hport3' : z3 = 1 := hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hb : 10 ≤ a4 ∧ a4 ≤ 11 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    constructor <;> omega
  cases tail4
  refine ⟨a4,?_,hb.1,hb.2⟩
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3']

private theorem eight_five_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [5,15,13,u] s 17 1 1) : False := by
  obtain ⟨a,z,r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 8 1 5 a z (by decide) hz hy hv
  omega

private theorem four_two_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [2,17,16,u] s 13 1 1) : False := by
  obtain ⟨a,z,r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 4 1 2 a z (by decide) hz hy hv
  omega

private theorem two_one_eight_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [1,8,18,u] s 11 1 1) : False := by
  obtain ⟨a,z,r,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hcarry⟩ := growing_minus_one_balance 2 1 a z
    (by decide) (by decide) ha hz hy hv
  rw [hcarry,ha9,hz0] at tail
  obtain ⟨b,w,r2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

theorem eight_five_fifteen_thirteen_forward_nongrowing
    (u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [8,5,15,13,u]) :
    DecimalDigits.carry q K = 0 :=
  five_forward_nongrowing 8 5 15 13 u 17 1
    (by decide) (by decide) (eight_five_growing_impossible u) q K ha hK hp

theorem four_two_seventeen_sixteen_forward_nongrowing
    (u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [4,2,17,16,u]) :
    DecimalDigits.carry q K = 0 :=
  five_forward_nongrowing 4 2 17 16 u 13 1
    (by decide) (by decide) (four_two_growing_impossible u) q K ha hK hp

theorem two_one_eight_eighteen_forward_nongrowing
    (u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [2,1,8,18,u]) :
    DecimalDigits.carry q K = 0 :=
  five_forward_nongrowing 2 1 8 18 u 11 1
    (by decide) (by decide) (two_one_eight_growing_impossible u) q K ha hK hp

private theorem fourteen_after_nine_source (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 0)
    (hv : 14 = lowDigit a 1 + lowDigit 9 z)
    (hrev : SevenColumn.carry a r = z) :
    a = 4 ∧ z = 0 ∧ SevenColumn.carry a 1 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem one_zero_fourteen_eight_growing_sources
    (u : Nat) (s : List Nat)
    (hlo : 10 ≤ u) (hhi : u ≤ 11)
    (h : OverflowTail [0,14,8,u] s 10 1 1) :
    ∃ c r, c ≤ 1 ∧ r ≤ 1 ∧ s = [9,4,4+9*c,u-4+9*r] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨_hp1,hport1,heq1,hlow1⟩ := growing_minus_one_balance 1 1 a1 z1
    (by decide) (by decide) ha1 hz1 hy1 hv1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hport2,hlow2⟩ := fourteen_after_nine_source
    a2 z2 r2 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2,hport2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 4 4 0 a3 z3 r3
    (by decide) (by decide) (by decide) ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  have hv4' : 4+(u-4) = lowDigit a4 z3 + lowDigit (4+9*z3) z4 := by omega
  obtain ⟨heq4,_hlow4⟩ := growing_source_balance 4 (u-4) z3 a4 z4 r4
    (by omega) (by omega) hz3 ha4 hz4 hr4 hy4 hv4' hrev4
  cases tail4
  refine ⟨z3,z4,by omega,by omega,?_⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

theorem one_zero_fourteen_eight_forward_shape
    (u : Nat) (q : Nat → Nat) (K : Nat)
    (hlo : 10 ≤ u) (hhi : u ≤ 11)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [1,0,14,8,u]) :
    ∃ c r, c ≤ 1 ∧ r ≤ 1 ∧ wordPrefix q 5 = [10,9,4,4+9*c,u-4+9*r] := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 1 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 1 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 10 := by
    change 10 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [0,14,8,u] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨c,r,hc,hr,hsource⟩ := one_zero_fourteen_eight_growing_sources u _
    hlo hhi htail
  refine ⟨c,r,hc,hr,?_⟩
  change q 0 :: segment q 1 4 = [10,9,4,4+9*c,u-4+9*r]
  rw [hzero,hsource]

theorem sixteen_eleven_eleven_eight_width
    (q : Nat → Nat) (L u : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hp : wordPrefix q 5 = [16,11,11,8,u]) : 6 ≤ L := by
  by_cases heq : L = 5
  · have hsym := ha.2.2.2.1 1 (by omega)
    rw [heq] at hsym
    change q 1 = q 3 at hsym
    have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
    have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
    change q 1 = 11 at h1
    change q 3 = 8 at h3
    omega
  · omega

theorem sixteen_eleven_eleven_eight_forward_nongrowing
    (u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (_hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [16,11,11,8,u]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 16 at h0
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

theorem actual_sixteen_eleven_eleven_eight_bounded_transport
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hlo : 2 ≤ u) (hhi : u ≤ 18)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,11,11,8,u]) :
    ∃ e K v, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      10 ≤ v ∧ v ≤ 18 ∧
      wordPrefix (columnSum e K) 5 = [8,5,15,13,v] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := sixteen_eleven_eleven_eight_forward_nongrowing u q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [16,11,11,8,u] ha hK ho hip
  obtain ⟨v,hsource,hvlow,hvhigh⟩ :=
    sixteen_eleven_eleven_eight_bounded_nongrowing_source u _ hlo hhi hno
  exact ⟨e,K,v,he,hKeq,hwidth,hcols,ho,hvlow,hvhigh,hsource⟩

theorem actual_eight_five_fifteen_thirteen_bounded_transport
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hlo : 10 ≤ u) (hhi : u ≤ 18)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [8,5,15,13,u]) :
    ∃ e K v, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      4 ≤ v ∧ v ≤ 8 ∧
      wordPrefix (columnSum e K) 5 = [4,2,17,16,v] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := eight_five_fifteen_thirteen_forward_nongrowing u q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [8,5,15,13,u] ha hK ho hip
  obtain ⟨v,hsource,hvlow,hvhigh⟩ :=
    eight_five_fifteen_thirteen_bounded_nongrowing_source u _ hlo hhi hno
  exact ⟨e,K,v,he,hKeq,hwidth,hcols,ho,hvlow,hvhigh,hsource⟩

theorem actual_four_two_seventeen_sixteen_bounded_transport
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hlo : 4 ≤ u) (hhi : u ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,2,17,16,u]) :
    ∃ e K v, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      1 ≤ v ∧ v ≤ 3 ∧
      wordPrefix (columnSum e K) 5 = [2,1,8,18,v] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := four_two_seventeen_sixteen_forward_nongrowing u q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [4,2,17,16,u] ha hK ho hip
  obtain ⟨v,hsource,hvlow,hvhigh⟩ :=
    four_two_seventeen_sixteen_bounded_nongrowing_source u _ hlo hhi hno
  exact ⟨e,K,v,he,hKeq,hwidth,hcols,ho,hvlow,hvhigh,hsource⟩

theorem actual_two_one_eight_eighteen_bounded_transport
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hlo : 1 ≤ u) (hhi : u ≤ 3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,1,8,18,u]) :
    ∃ e K v, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      10 ≤ v ∧ v ≤ 11 ∧
      wordPrefix (columnSum e K) 5 = [1,0,14,8,v] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := two_one_eight_eighteen_forward_nongrowing u q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [2,1,8,18,u] ha hK ho hip
  obtain ⟨v,hsource,hvlow,hvhigh⟩ :=
    two_one_eight_eighteen_bounded_nongrowing_source u _ hlo hhi hno
  exact ⟨e,K,v,he,hKeq,hwidth,hcols,ho,hvlow,hvhigh,hsource⟩

/-- Four nongrowing ancestors and one growing ancestor are the same actual rows
supplied by the full forward orbit. No local compatible word replaces a row. -/
theorem actual_sixteen_eleven_eleven_eight_five_steps
    (t L u : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 5 ≤ L) (hlo : 2 ≤ u) (hhi : u ≤ 18)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,11,11,8,u]) :
    ∃ e1 v1, Canonical (orbit 196 (t-1)) e1 L ∧
      nextWidth (columnSum e1 L) L = L ∧
      (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e1 L) L = 0 ∧
      10 ≤ v1 ∧ v1 ≤ 18 ∧ wordPrefix (columnSum e1 L) 5 = [8,5,15,13,v1] ∧
      ∃ e2 v2, Canonical (orbit 196 (t-2)) e2 L ∧
        nextWidth (columnSum e2 L) L = L ∧
        (∀ i, i < L → nextColumns (columnSum e2 L) L i = columnSum e1 L i) ∧
        DecimalDigits.carry (columnSum e2 L) L = 0 ∧
        4 ≤ v2 ∧ v2 ≤ 8 ∧ wordPrefix (columnSum e2 L) 5 = [4,2,17,16,v2] ∧
        ∃ e3 v3, Canonical (orbit 196 (t-3)) e3 L ∧
          nextWidth (columnSum e3 L) L = L ∧
          (∀ i, i < L → nextColumns (columnSum e3 L) L i = columnSum e2 L i) ∧
          DecimalDigits.carry (columnSum e3 L) L = 0 ∧
          1 ≤ v3 ∧ v3 ≤ 3 ∧ wordPrefix (columnSum e3 L) 5 = [2,1,8,18,v3] ∧
          ∃ e4 v4, Canonical (orbit 196 (t-4)) e4 L ∧
            nextWidth (columnSum e4 L) L = L ∧
            (∀ i, i < L → nextColumns (columnSum e4 L) L i = columnSum e3 L i) ∧
            DecimalDigits.carry (columnSum e4 L) L = 0 ∧
            10 ≤ v4 ∧ v4 ≤ 11 ∧ wordPrefix (columnSum e4 L) 5 = [1,0,14,8,v4] ∧
            ∃ e5 K c r, Canonical (orbit 196 (t-5)) e5 K ∧ K+1 = L ∧
              nextWidth (columnSum e5 K) K = L ∧
              (∀ i, i < L → nextColumns (columnSum e5 K) K i = columnSum e4 L i) ∧
              DecimalDigits.carry (columnSum e5 K) K = 1 ∧ c ≤ 1 ∧ r ≤ 1 ∧
              wordPrefix (columnSum e5 K) 5 = [10,9,4,4+9*c,v4-4+9*r] := by
  have hL6 := sixteen_eleven_eleven_eight_width (columnSum d L) L u
    (canonical_admissible _ _ _ hd) hL hp
  obtain ⟨e1,K1,v1,he1,hK1,hw1,hc1,ho1,hv1lo,hv1hi,hp1⟩ :=
    actual_sixteen_eleven_eleven_eight_bounded_transport t L u d
      (by omega) hL6 hlo hhi hd hp
  subst K1
  obtain ⟨e2,K2,v2,he2,hK2,hw2,hc2,ho2,hv2lo,hv2hi,hp2⟩ :=
    actual_eight_five_fifteen_thirteen_bounded_transport (t-1) L v1 e1
      (by omega) hL6 hv1lo hv1hi he1 hp1
  subst K2
  have ht2 : t-1-1 = t-2 := by omega
  rw [ht2] at he2
  obtain ⟨e3,K3,v3,he3,hK3,hw3,hc3,ho3,hv3lo,hv3hi,hp3⟩ :=
    actual_four_two_seventeen_sixteen_bounded_transport (t-2) L v2 e2
      (by omega) hL6 hv2lo hv2hi he2 hp2
  subst K3
  have ht3 : t-2-1 = t-3 := by omega
  rw [ht3] at he3
  obtain ⟨e4,K4,v4,he4,hK4,hw4,hc4,ho4,hv4lo,hv4hi,hp4⟩ :=
    actual_two_one_eight_eighteen_bounded_transport (t-3) L v3 e3
      (by omega) hL6 hv3lo hv3hi he3 hp3
  subst K4
  have ht4 : t-3-1 = t-4 := by omega
  rw [ht4] at he4
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp4
  change columnSum e4 L 0 = 1 at hhead
  obtain ⟨e5,K,he5,hw5,hc5,ho5⟩ :=
    actual_head_one_growing_predecessor (t-4) L e4
      (by omega) (by omega) he4 hhead
  have hKeq : K+1 = L := by simpa [nextWidth,ho5] using hw5
  have hip := (image_five (columnSum e5 K) K L e4 hL hc5).trans hp4
  obtain ⟨c,r,hc,hr,hp5⟩ := one_zero_fourteen_eight_forward_shape v4
    (columnSum e5 K) K hv4lo hv4hi (canonical_admissible _ _ _ he5)
      (by omega) ho5 hip
  have ht5 : t-4-1 = t-5 := by omega
  rw [ht5] at he5
  exact ⟨e1,v1,he1,hw1,hc1,ho1,hv1lo,hv1hi,hp1,
    e2,v2,he2,hw2,hc2,ho2,hv2lo,hv2hi,hp2,
    e3,v3,he3,hw3,hc3,ho3,hv3lo,hv3hi,hp3,
    e4,v4,he4,hw4,hc4,ho4,hv4lo,hv4hi,hp4,
    e5,K,c,r,he5,hKeq,hw5,hc5,ho5,hc,hr,hp5⟩

#print axioms sixteen_eleven_eleven_eight_bounded_nongrowing_source
#print axioms eight_five_fifteen_thirteen_bounded_nongrowing_source
#print axioms four_two_seventeen_sixteen_bounded_nongrowing_source
#print axioms two_one_eight_eighteen_bounded_nongrowing_source
#print axioms eight_five_fifteen_thirteen_forward_nongrowing
#print axioms four_two_seventeen_sixteen_forward_nongrowing
#print axioms two_one_eight_eighteen_forward_nongrowing
#print axioms one_zero_fourteen_eight_growing_sources
#print axioms one_zero_fourteen_eight_forward_shape
#print axioms sixteen_eleven_eleven_eight_width
#print axioms sixteen_eleven_eleven_eight_forward_nongrowing
#print axioms actual_sixteen_eleven_eleven_eight_bounded_transport
#print axioms actual_eight_five_fifteen_thirteen_bounded_transport
#print axioms actual_four_two_seventeen_sixteen_bounded_transport
#print axioms actual_two_one_eight_eighteen_bounded_transport
#print axioms actual_sixteen_eleven_eleven_eight_five_steps

end Actual196BSecondNongrowingRootOneLowSixteenElevenTransport
