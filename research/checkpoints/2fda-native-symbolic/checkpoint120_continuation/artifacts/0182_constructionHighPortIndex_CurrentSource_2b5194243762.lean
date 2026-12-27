import P196.Actual196BSecondNongrowingRootOneLowNineThirteenHighHistory

/-!
Genuine earlier rows force the first internal port of the high branch to zero.
The original family and its remaining port are retained. Every exclusion below
uses the same canonical predecessor supplied by previous_columns.
Private structural and scalar utilities are exact attributed copies from
LowNineThirteenHighHistory, LowFiveSixSixTransport, LowFifthFirstPort,
LowFifthDoubleZeroExclusion and LowFiveSixSixBitRestriction.
No inverse enumeration, finite search or proof execution is used.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenHighPortRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenHighHistory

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
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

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

private theorem nongrowing_four
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = p) :
    NoOverflow p (wordPrefix q 4) 0 0 := by
  have h := actual_noOverflow q K 0 4 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0 at h
  rw [hp] at h
  exact h

private theorem four_forward_nongrowing
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail [a,b,c] s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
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
    have hzero : q 0 = v+9 := by
      simpa only [overflowFirst,if_pos hv9] using heq.symm
    have hport : SevenColumn.carry (v+9) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q r : Nat → Nat) (K L : Nat) (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = r i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix r 5 := by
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

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem zero_one_zero_impossible (a z : Nat)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 1 + lowDigit a z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

private theorem nine_zero_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0) ∨
      (a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1) := by
  by_cases hsmall : a < 10
  · left
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem same_large_emission_ports (v a z r : Nat)
    (hv10 : 10 ≤ v) (hv18 : v ≤ 18)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hv : v = lowDigit a 1 + lowDigit v z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ten_growing_frame
    (a b c d : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [10,a,b,c,d]) :
    q 0 = 9 ∧ OverflowTail [a,b,c,d] (segment q 1 4) 9 0 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 9 := by simpa [overflowFirst] using heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [a,b,c,d] (segment q 1 4) 9 0 1 at htail
  exact ⟨hzero,htail⟩

/-- The head-one obstruction is independent of every later column. -/
theorem one_sixteen_impossible (s : List Nat)
    (h : LongCompatible [1,16] s) : False := by
  cases h with
  | noOverflow hpositive hno =>
      cases hno with
      | cons _ha _hz hy hv _tail =>
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
          omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [16] _ 10 1 1 at tail0
      obtain ⟨a,z1,_s1,_hs1,_ha,hz1,hy1,hv1,_tail1⟩ := overflow_uncons tail0
      have hb := growing_output_bounds 1 1 16 a z1 (by decide) hz1 hy1 hv1
      omega

theorem actual_one_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [1,16]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have hh := actual_longCompatible (columnSum e K) K 2
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 2 =
      wordPrefix (columnSum d L) 2 := by
    rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]
  rw [himage,hp] at hh
  exact one_sixteen_impossible _ hh

theorem three_twelve_eleven_large_growing_impossible
    (v : Nat) (hv : 13 ≤ v) (s : List Nat)
    (h : OverflowTail [12,11,v] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ := same_large_emission_ports 12 a1 z1 r1
    (by decide) (by decide) ha1 hz1 hr1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 9 2 1 a2 z2 r2
    (by decide) (by decide) (by decide) ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 2 z2 v a3 z3 hz2 hz3 hy3 hv3
  omega

private theorem three_twelve_nongrowing_head
    (v : Nat) (s : List Nat)
    (h : NoOverflow [3,12,11,v] s 0 0) : s.take 2 = [1,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 16 := by simpa using heq1
  rw [hs0,hs1,heq0',heq1']

theorem actual_three_twelve_eleven_large_impossible
    (t L v : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hv : 13 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,12,11,v]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := four_forward_nongrowing 3 12 11 v
    (by decide) (by decide) (three_twelve_eleven_large_growing_impossible v hv)
    q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [3,12,11,v] ha hK ho hip
  have htwo := three_twelve_nongrowing_head v _ hno
  change wordPrefix q 2 = [1,16] at htwo
  exact actual_one_sixteen_impossible (t-1) K e
    (by omega) (by omega) he htwo

private theorem seven_five_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [5,4,v] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 5 a z (by decide) hz hy hv
  omega

private theorem seven_five_four_nongrowing_bound
    (v : Nat) (hv : 9 ≤ v) (s : List Nat)
    (h : NoOverflow [7,5,4,v] s 0 0) :
    ∃ w, 13 ≤ w ∧ s = [3,12,11,w] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 5 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 12 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 11 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hbound : 13 ≤ a3 := by
    have hlo := Nat.mod_add_div (a3+1) 10
    have hhi := Nat.mod_add_div (a3+z3) 10
    simp only [SevenColumn.carry] at hy3
    simp only [SevenColumn.lowDigit] at hv3
    rw [hy3] at hhi
    omega
  cases tail3
  refine ⟨a3,hbound,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2']

/-- Any final coefficient at least nine is impossible in this actual four-prefix. -/
theorem actual_seven_five_four_large_impossible
    (t L v : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hv : 9 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,5,4,v]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := four_forward_nongrowing 7 5 4 v
    (by decide) (by decide) (seven_five_growing_impossible v)
    q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [7,5,4,v] ha hK ho hip
  obtain ⟨w,hw,hsource⟩ := seven_five_four_nongrowing_bound v hv _ hno
  exact actual_three_twelve_eleven_large_impossible (t-1) K w e
    (by omega) (by omega) hw he hsource

private theorem fourteen_ten_nine_nongrowing_bound
    (s : List Nat) (h : NoOverflow [14,10,9,9] s 0 0) :
    ∃ v, 9 ≤ v ∧ s = [7,5,4,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 10 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 5 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nine_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
  have hbound : 9 ≤ a3 := by
    simp only [SevenColumn.carry] at hy3
    omega
  cases tail3
  refine ⟨a3,hbound,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2]

theorem actual_fourteen_ten_nine_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,10,9,9]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [14,10,9,9] ha (by omega) ho hip
  obtain ⟨v,hv,hsource⟩ := fourteen_ten_nine_nongrowing_bound _ hno
  exact actual_seven_five_four_large_impossible (t-1) K v e
    (by omega) (by omega) hv he hsource

/-- The zero column contradicts the same nongrowing low-one/high-zero ports. -/
theorem five_six_zero_nongrowing_impossible
    (u v : Nat) (s : List Nat)
    (h : NoOverflow [5,6,0,u,v] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 6 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,_hs2,_ha2,_hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  exact zero_one_zero_impossible a2 z2 hy2 hv2

/-- The following large output fixes the preceding source nine on the same tail. -/
theorem five_six_zero_small_large_growing_source
    (u v : Nat) (hu : u ≤ 14) (hv : 15 ≤ v) (s : List Nat)
    (h : OverflowTail [6,0,u,v] s 14 1 1) :
    ∃ w, s = [10,9,9,w] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 1 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨hp1,hz20,ha29,hlow2⟩ := growing_minus_one_balance 1 z1 a2 z2
    (by decide) hz1 ha2 hz2 hy2 hv2
  have heq1' : a1 = 10 := by omega
  rw [hlow2,ha29,hz20] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hz30 : z3 = 0 := by
    simp only [SevenColumn.carry] at hy3
    omega
  rw [hz30] at hv3 tail3
  obtain ⟨a4,z4,_s4,hs4,_ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  have ha3le : a3 ≤ 9 := by
    simp only [SevenColumn.carry] at hy4
    omega
  have heq3 : a3 = 9 := by
    by_cases hn : a3 = 9
    · exact hn
    · have ha3small : a3 ≤ 8 := by omega
      have hc3 : SevenColumn.carry a3 1 = 0 := by
        simp only [SevenColumn.carry]
        omega
      have hfour : a3 ≤ 4 := by
        simp only [SevenColumn.lowDigit] at hv3
        omega
      rw [hc3] at hv4
      simp only [SevenColumn.lowDigit] at hv4
      omega
  cases tail4
  refine ⟨a4,?_⟩
  rw [hs1,hs2,hs3,hs4,heq1',ha29,heq3]

/-- The bounded fourth and large fifth coefficients exclude this actual family. -/
theorem actual_five_six_zero_small_large_impossible
    (t L u v : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 6 ≤ L) (hu : u ≤ 14) (hv : 15 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,0,u,v]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q (columnSum d L) K L (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hn : DecimalDigits.carry q K = 0
    · have hno := nongrowing_five q K [5,6,0,u,v] ha hK hn hip
      exact False.elim (five_six_zero_nongrowing_impossible u v _ hno)
    · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  obtain ⟨hhead,htail⟩ := growing_five_frame 5 6 0 u v
    (by decide) (by decide) q K ha hK ho hip
  obtain ⟨w,hw⟩ := five_six_zero_small_large_growing_source u v hu hv _ htail
  have hsource : wordPrefix q 5 = [14,10,9,9,w] := by
    change q 0 :: segment q 1 4 = [14,10,9,9,w]
    rw [hhead,hw]
  have hfour := congrArg (List.take 4) hsource
  change wordPrefix q 4 = [14,10,9,9] at hfour
  exact actual_fourteen_ten_nine_nine_impossible (t-1) K e
    (by omega) hK he hfour

theorem ten_twelve_growing_impossible
    (u v w : Nat) (s : List Nat)
    (h : OverflowTail [12,u,v,w] s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hz1 : z = 1 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz1] at hv
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem ten_twelve_one_nongrowing_bounds
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : NoOverflow [10,12,1,9,11+2*c] s 0 0) :
    ∃ u v, u ≤ 14 ∧ 15 ≤ v ∧ s = [5,6,0,u,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 6 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 1 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 0 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases nine_zero_one_ports a3 z3 ha3 hz3 hy3 hv3 with
      ⟨heq3,hport3,hlow3⟩ | ⟨heq3,hport3,hlow3⟩
  · rw [hlow3,hport3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique (11+2*c) a4 0 1 z4
      (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
    have hbound : 15 ≤ a4 := by omega
    cases tail4
    refine ⟨9,a4,by decide,hbound,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3]
  · rw [hlow3,hport3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique (11+2*c) a4 1 1 z4
      (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
    have hbound : 15 ≤ a4 := by omega
    cases tail4
    refine ⟨14,a4,by decide,hbound,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3]

/-- The positive internal-port branch contradicts genuine earlier ancestry. -/
theorem actual_ten_twelve_one_nine_impossible
    (t L c : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 6 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,12,1,9,11+2*c]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q (columnSum d L) K L (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hn : DecimalDigits.carry q K = 0
    · exact hn
    · have hbounded := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨_hhead,htail⟩ := ten_growing_frame 12 1 9 (11+2*c) q K ha hK ho1 hip
      exact False.elim (ten_twelve_growing_impossible 1 9 (11+2*c) _ htail)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [10,12,1,9,11+2*c] ha hK ho hip
  obtain ⟨u,v,hu,hv,hsource⟩ := ten_twelve_one_nongrowing_bounds c hc _ hno
  exact actual_five_six_zero_small_large_impossible (t-1) K u v e
    (by omega) (by omega) hu hv he hsource

/-- The first port is zero on the same canonical family row; the other remains. -/
theorem actual_high_family_first_port_zero
    (p c t L : Nat) (d : Nat → Nat)
    (hpbit : p ≤ 1) (hc : c ≤ 1) (ht : 6 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3+9*p,1,9,11+2*c]) :
    p = 0 := by
  by_cases hp0 : p = 0
  · exact hp0
  · have hp1 : p = 1 := by omega
    have hfixed : wordPrefix (columnSum d L) 5 = [10,12,1,9,11+2*c] := by
      simpa only [hp1] using hp
    exact False.elim (actual_ten_twelve_one_nine_impossible t L c d ht hL hc hd hfixed)

/-- The original four SAME actual rows are retained with the first internal port fixed. -/
theorem actual_nine_thirteen_seventeen_port_zero_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,17,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NongrowingSources 1 (wordPrefix (columnSum e K) 5) ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        ∃ c, c ≤ 1 ∧ wordPrefix (columnSum f H) 5 = [2,8,9,2,4+3*c] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,4,11,1+2*c] ∧
            ∃ h M, Canonical (orbit 196 (t-4)) h M ∧ M+1 = J ∧
              nextWidth (columnSum h M) M = J ∧
              (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h M) M = 1 ∧
              wordPrefix (columnSum h M) 5 = [10,3,1,9,11+2*c] := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,heprefix,
      f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hfprefix,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hgprefix,
      h,M,hh,hMeq,hhwidth,hhcols,hho,p,hpbit,hhprefix⟩ :=
    actual_nine_thirteen_seventeen_four_step_history t L d
      (by omega) (by omega) hd hp
  have hp0 := actual_high_family_first_port_zero p c (t-4) M h
    hpbit hc (by omega) (by omega) hh hhprefix
  have hfixed : wordPrefix (columnSum h M) 5 = [10,3,1,9,11+2*c] := by
    simpa only [hp0] using hhprefix
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,heprefix,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hfprefix,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,hgprefix,
    h,M,hh,hMeq,hhwidth,hhcols,hho,hfixed⟩

#print axioms one_sixteen_impossible
#print axioms actual_one_sixteen_impossible
#print axioms three_twelve_eleven_large_growing_impossible
#print axioms actual_three_twelve_eleven_large_impossible
#print axioms actual_seven_five_four_large_impossible
#print axioms actual_fourteen_ten_nine_nine_impossible
#print axioms five_six_zero_nongrowing_impossible
#print axioms five_six_zero_small_large_growing_source
#print axioms actual_five_six_zero_small_large_impossible
#print axioms ten_twelve_growing_impossible
#print axioms ten_twelve_one_nongrowing_bounds
#print axioms actual_ten_twelve_one_nine_impossible
#print axioms actual_high_family_first_port_zero
#print axioms actual_nine_thirteen_seventeen_port_zero_history

end Actual196BSecondNongrowingRootOneLowNineThirteenHighPortRestriction
