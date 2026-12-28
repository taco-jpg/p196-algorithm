import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction

/-!
Force p=q=0 in the same actual oldest BZero row.
The q=1 and p=1 alternatives are excluded by symbolic carry equations
and genuine earlier canonical rows. Seven private structural utilities
are attributed copies from LowFiveSixSixTransport. No inverse enumeration.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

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

private theorem zero_zero_ports
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  have hreverse := Nat.mod_add_div (a+z) 10
  have hsource := Nat.mod_add_div a 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha0 : a = 0 := by omega
  have hz0 : z = 0 := by omega
  exact ⟨ha0,hz0,by simp [ha0,SevenColumn.carry]⟩

theorem ten_twelve_forward_nongrowing
    (b c : Nat)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,12,b,c]) :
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
    change nextColumns q K 0 = 10 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    have hzero : q 0 = 9 := by
      have hsum := Nat.mod_add_div (q 0) 10
      simp only [SevenColumn.lowDigit] at houter
      omega
    have hport : SevenColumn.carry 9 0 = 0 := by decide
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [12,b,c] at hrest
    rw [hrest,hzero,hport] at htail
    obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons htail
    have hz1 : z = 1 := by
      simp only [SevenColumn.carry] at hy
      omega
    rw [hz1] at hv
    simp only [SevenColumn.lowDigit] at hv
    omega

theorem one_six_ten_eighteen_growing_impossible
    (s : List Nat) (h : OverflowTail [6,10,18] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 5 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 5 z2 18 a3 z3 hz2 hz3 hy3 hv3
  omega

theorem actual_one_six_ten_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,10,18]) : False := by
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hzero := four_forward_nongrowing 1 6 10 18 (by decide) (by decide)
    one_six_ten_eighteen_growing_impossible q K ha hK hip
  change DecimalDigits.carry q K = 1 at ho
  omega

theorem two_thirteen_one_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [13,1,17] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 13 a1 z1 (by decide) hz1 hy1 hv1
  omega

theorem five_six_four_fourteen_growing_impossible
    (s : List Nat) (h : OverflowTail [6,4,14] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 1 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 1 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 3 z2 14 a3 z3 hz2 hz3 hy3 hv3
  omega

theorem two_thirteen_one_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,13,1,17] s 0 0) :
    s = [1,6,10,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 6 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 1 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 10 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 17 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 18 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

theorem five_six_four_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,6,4,14] s 0 0) :
    s = [2,13,1,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 6 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 13 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 1 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 14 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 17 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

theorem ten_twelve_nine_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,12,9,8] s 0 0) :
    s = [5,6,4,14] := by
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
  obtain ⟨heq2,hport2,hlow2⟩ := nine_zero_ports a2 z2 ha2 hz2 hy2 hv2
  have heq2' : a2 = 4 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 8 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 14 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

theorem actual_two_thirteen_one_seventeen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,13,1,17]) : False := by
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
  have ho := four_forward_nongrowing 2 13 1 17 (by decide) (by decide)
    two_thirteen_one_seventeen_growing_impossible q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := two_thirteen_one_seventeen_nongrowing_source _
    (nongrowing_four q K _ ha hK ho hip)
  exact actual_one_six_ten_eighteen_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_five_six_four_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,6,4,14]) : False := by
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
  have ho := four_forward_nongrowing 5 6 4 14 (by decide) (by decide)
    five_six_four_fourteen_growing_impossible q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := five_six_four_fourteen_nongrowing_source _
    (nongrowing_four q K _ ha hK ho hip)
  exact actual_two_thirteen_one_seventeen_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_ten_twelve_nine_eight_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,12,9,8]) : False := by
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
  have ho := ten_twelve_forward_nongrowing 9 8 q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := ten_twelve_nine_eight_nongrowing_source _
    (nongrowing_four q K _ ha hK ho hip)
  exact actual_five_six_four_fourteen_impossible (t-1) K e (by omega) (by omega) he hsource

theorem five_six_zero_small_growing_impossible
    (w : Nat) (hw : w ≤ 8)
    (s : List Nat) (h : OverflowTail [6,0,w] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 1 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨_hp1,hz0,ha9,hlow2⟩ := growing_minus_one_balance 1 z1 a2 z2
    (by decide) hz1 ha2 hz2 hy2 hv2
  rw [hlow2,ha9,hz0] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hz3zero : z3 = 0 := by
    simp only [SevenColumn.carry] at hy3
    omega
  rw [hz3zero] at hv3
  simp only [SevenColumn.lowDigit] at hv3
  omega

theorem five_six_zero_nongrowing_impossible
    (w : Nat) (s : List Nat) (h : NoOverflow [5,6,0,w] s 0 0) : False := by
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
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  have hreverse := Nat.mod_add_div (a2+z2) 10
  have hsource := Nat.mod_add_div (a2+1) 10
  simp only [SevenColumn.carry] at hy2
  simp only [SevenColumn.lowDigit] at hv2
  omega

theorem actual_five_six_zero_small_impossible
    (t L : Nat) (d : Nat → Nat) (w : Nat)
    (ht : 0 < t) (hL : 5 ≤ L) (hw : w ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,6,0,w]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := four_forward_nongrowing 5 6 0 w (by decide) (by decide)
    (five_six_zero_small_growing_impossible w hw) q K ha hK hip
  exact five_six_zero_nongrowing_impossible w _
    (nongrowing_four q K _ ha hK ho hip)

theorem ten_twelve_zero_bit_nongrowing_source
    (r : Nat) (hr : r ≤ 1) (s : List Nat)
    (h : NoOverflow [10,12,0,8+9*r] s 0 0) :
    s = [5,6,0,4+4*r] := by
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
  obtain ⟨heq2,hport2,hlow2⟩ := zero_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (8+9*r) a3 0 0 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 4+4*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2,heq3']

theorem actual_ten_twelve_zero_bit_impossible
    (t L : Nat) (d : Nat → Nat) (r : Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hr : r ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,12,0,8+9*r]) : False := by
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
  have ho := ten_twelve_forward_nongrowing 0 (8+9*r) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := ten_twelve_zero_bit_nongrowing_source r hr _
    (nongrowing_four q K _ ha hK ho hip)
  exact actual_five_six_zero_small_impossible
    (t-1) K e (4+4*r) (by omega) (by omega) (by omega) he hsource

def ZeroNextGrowingSources (s : List Nat) : Prop :=
  ∃ r z, r ≤ 1 ∧ z ≤ 1 ∧ s = [10,3,0,8+9*r,5+9*z]

theorem actual_next_growing_zero_ports
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hsource : NextGrowingSources (wordPrefix (columnSum d L) 5)) :
    ZeroNextGrowingSources (wordPrefix (columnSum d L) 5) := by
  obtain ⟨p,q,r,z,hp,hq,hr,hz,hqp,hqr,hword⟩ :=
    actual_next_growing_bit_restriction t L d (by omega) hL hd hsource
  have hq0 : q = 0 := by
    by_cases hzq : q = 0
    · exact hzq
    · have hq1 : q = 1 := by omega
      have hp1 : p = 1 := by omega
      have hr0 : r = 0 := by omega
      have hw := hword
      rw [hp1,hq1,hr0] at hw
      rw [prefix_five] at hw
      have htaken := congrArg (fun w : List Nat => w.take 4) hw
      change [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3] =
        [10,12,9,8] at htaken
      have hfour : wordPrefix (columnSum d L) 4 = [10,12,9,8] := by
        rw [prefix_four]
        exact htaken
      exact False.elim (actual_ten_twelve_nine_eight_impossible t L d ht hL hd hfour)
  have hp0 : p = 0 := by
    by_cases hzp : p = 0
    · exact hzp
    · have hp1 : p = 1 := by omega
      have hw := hword
      rw [hp1,hq0] at hw
      rw [prefix_five] at hw
      have htaken := congrArg (fun w : List Nat => w.take 4) hw
      change [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3] =
        [10,12,0,8+9*r] at htaken
      have hfour : wordPrefix (columnSum d L) 4 = [10,12,0,8+9*r] := by
        rw [prefix_four]
        exact htaken
      exact False.elim (actual_ten_twelve_zero_bit_impossible
        t L d r (by omega) hL hr hd hfour)
  exact ⟨r,z,hr,hz,by simpa [hp0,hq0] using hword⟩

theorem actual_nine_thirteen_bzero_zero_ports_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hL : 6 ≤ L)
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
              ZeroNextGrowingSources (wordPrefix (columnSum h N) 5))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_history t L d (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hNext⟩ := hN
    have hrestricted := actual_next_growing_zero_ports
      (t-4) N h (by omega) (by omega) hh hNext
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hrestricted⟩


#print axioms ten_twelve_forward_nongrowing
#print axioms one_six_ten_eighteen_growing_impossible
#print axioms actual_one_six_ten_eighteen_impossible
#print axioms two_thirteen_one_seventeen_growing_impossible
#print axioms five_six_four_fourteen_growing_impossible
#print axioms two_thirteen_one_seventeen_nongrowing_source
#print axioms five_six_four_fourteen_nongrowing_source
#print axioms ten_twelve_nine_eight_nongrowing_source
#print axioms actual_two_thirteen_one_seventeen_impossible
#print axioms actual_five_six_four_fourteen_impossible
#print axioms actual_ten_twelve_nine_eight_impossible
#print axioms five_six_zero_small_growing_impossible
#print axioms five_six_zero_nongrowing_impossible
#print axioms actual_five_six_zero_small_impossible
#print axioms ten_twelve_zero_bit_nongrowing_source
#print axioms actual_ten_twelve_zero_bit_impossible
#print axioms actual_next_growing_zero_ports
#print axioms actual_nine_thirteen_bzero_zero_ports_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts
