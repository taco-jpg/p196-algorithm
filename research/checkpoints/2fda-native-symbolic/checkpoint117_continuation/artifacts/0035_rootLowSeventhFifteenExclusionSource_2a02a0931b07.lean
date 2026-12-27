import P196.Actual196BSecondNongrowingRootOneLowSixthTwelve

/-!
Eliminate the actual prefix [12,15,15,9] through genuine preceding rows:
[6,7,17,14], [3,3,18,16], and the incompatible leading pair [1,11].
This fixes the remaining port in the growing source of [3,9,12,5].
Every actual exclusion retains its explicit time and width hypotheses.
-/
namespace Actual196BSecondNongrowingRootOneLowSeventhFifteenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowSixthTwelve

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Attributed unchanged LowSixthTen private constructor, projection and width utilities. -/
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

private theorem actual_four_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 4
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_four (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

private theorem asymmetric_four_width
    (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hne : a ≠ d)
    (hp : wordPrefix q 4 = [a,b,c,d]) : 5 ≤ L := by
  by_cases heq : L = 4
  · have hsym := ha.2.2.2.1 0 ha.1
    rw [heq] at hsym
    change q 0 = q 3 at hsym
    have h0 := congrArg (fun w : List Nat => w.headD 0) hp
    have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
    change q 0 = a at h0
    change q 3 = d at h3
    omega
  · omega

private theorem eighteen_one_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 18 = lowDigit a 1 + lowDigit a z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem nine_one_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a z) :
    a = 14 ∧ z = 0 ∧ SevenColumn.carry a 1 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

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

/-- After a leading one, an emitted second column eleven is impossible. -/
theorem one_eleven_four_impossible
    (v w : Nat) (s : List Nat) (h : LongCompatible [1,11,v,w] s) : False := by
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
      change OverflowTail [11,v,w] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons tail0
      have hbad := (growing_plus_ten_balance 1 1 a1 z1
        (by decide) ha1 hz1 hy1 hv1).1
      omega

private theorem three_three_eighteen_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [3,18,v] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_zero_balance 3 1 a1 z1 r1
    (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 0 z1 18 a2 z2 hz1 hz2 hy2 hv2
  omega

/-- The supplied forward source of [3,3,18,16] cannot grow. -/
theorem three_three_eighteen_sixteen_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [3,3,18,16]) :
    DecimalDigits.carry q K = 0 := by
  exact four_forward_nongrowing 3 3 18 16 (by decide) (by decide)
    (three_three_eighteen_growing_impossible 16) q K ha hK hp

private theorem six_seven_seventeen_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [7,17,v] s 15 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 6 1 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 1 z1 17 a2 z2 hz1 hz2 hy2 hv2
  omega

/-- The supplied forward source of [6,7,17,14] cannot grow. -/
theorem six_seven_seventeen_fourteen_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [6,7,17,14]) :
    DecimalDigits.carry q K = 0 := by
  exact four_forward_nongrowing 6 7 17 14 (by decide) (by decide)
    (six_seven_seventeen_growing_impossible 14) q K ha hK hp

/-- Exact nongrowing source, retaining both carry ports at each column. -/
theorem three_three_eighteen_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,3,18,16] s 0 0) :
    s = [1,11,18,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 11 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := eighteen_one_one_ports a2 z2 ha2 hz2 hy2 hv2
  have heq2' : a2 = 18 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 16 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 17 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

/-- Exact nongrowing source, retaining both carry ports at each column. -/
theorem six_seven_seventeen_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,7,17,14] s 0 0) :
    s = [3,3,18,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 3 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 18 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 14 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 16 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

/-- Exact nongrowing source, retaining both carry ports at each column. -/
theorem twelve_fifteen_fifteen_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [12,15,15,9] s 0 0) :
    s = [6,7,17,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 6 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 15 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 7 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 17 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nine_one_one_ports a3 z3 ha3 hz3 hy3 hv3
  have heq3' : a3 = 14 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

/-- The actual prefix is excluded with its stated ancestry depth. -/
theorem actual_three_three_eighteen_sixteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,3,18,16]) : False := by
  have hL5 := asymmetric_four_width (columnSum d L) L 3 3 18 16
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := three_three_eighteen_sixteen_forward_nongrowing q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [3,3,18,16] ha hK ho hip
  have hsource := three_three_eighteen_sixteen_nongrowing_source _ hno
  exact actual_four_impossible [1,11,18,17]
    (one_eleven_four_impossible 18 17)
    (t-1) K e (by omega) (by omega) he hsource

/-- The actual prefix is excluded with its stated ancestry depth. -/
theorem actual_six_seven_seventeen_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,7,17,14]) : False := by
  have hL5 := asymmetric_four_width (columnSum d L) L 6 7 17 14
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := six_seven_seventeen_fourteen_forward_nongrowing q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [6,7,17,14] ha hK ho hip
  have hsource := six_seven_seventeen_fourteen_nongrowing_source _ hno
  exact actual_three_three_eighteen_sixteen_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- The actual prefix is excluded with its stated ancestry depth. -/
theorem actual_twelve_fifteen_fifteen_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,15,15,9]) : False := by
  have hL5 := asymmetric_four_width (columnSum d L) L 12 15 15 9
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [12,15,15,9] ha hK ho hip
  have hsource := twelve_fifteen_fifteen_nine_nongrowing_source _ hno
  exact actual_six_seven_seventeen_fourteen_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- The fifteen alternative cannot occur in the actual growing predecessor. -/
theorem actual_twelve_six_or_fifteen_port_zero
    (t L b : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,6+9*b,15,9]) : b = 0 := by
  by_cases hb0 : b = 0
  · exact hb0
  · have hb1 : b = 1 := by omega
    subst b
    have hfixed : wordPrefix (columnSum d L) 4 = [12,15,15,9] := by
      simpa using hp
    exact False.elim (actual_twelve_fifteen_fifteen_nine_impossible t L d ht hL hd hfixed)

/-- Actual ancestry fixes all four columns of the SAME growing predecessor. -/
theorem actual_three_nine_twelve_five_fixed_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,9,12,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      wordPrefix (columnSum e K) 4 = [12,6,15,9] := by
  have hL5 := asymmetric_four_width (columnSum d L) L 3 9 12 5
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hKeq,hwidth,hcols,ho,b,hb,hprefix⟩ :=
    actual_three_nine_twelve_five_transport t L d (by omega) hL hd hp
  have hb0 := actual_twelve_six_or_fifteen_port_zero (t-1) K b e
    (by omega) (by omega) hb he hprefix
  have hfixed : wordPrefix (columnSum e K) 4 = [12,6,15,9] := by
    simpa [hb0] using hprefix
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hfixed⟩

#print axioms one_eleven_four_impossible
#print axioms three_three_eighteen_sixteen_forward_nongrowing
#print axioms six_seven_seventeen_fourteen_forward_nongrowing
#print axioms three_three_eighteen_sixteen_nongrowing_source
#print axioms six_seven_seventeen_fourteen_nongrowing_source
#print axioms twelve_fifteen_fifteen_nine_nongrowing_source
#print axioms actual_three_three_eighteen_sixteen_impossible
#print axioms actual_six_seven_seventeen_fourteen_impossible
#print axioms actual_twelve_fifteen_fifteen_nine_impossible
#print axioms actual_twelve_six_or_fifteen_port_zero
#print axioms actual_three_nine_twelve_five_fixed_transport

end Actual196BSecondNongrowingRootOneLowSeventhFifteenExclusion
