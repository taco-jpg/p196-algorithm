import P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch

/-!
The double-zero growing source alternative [14,18,0,0] is impossible
at actual time at least four and width at least four.
Consequently the SAME [11,8,9,2] row at time at least six has the
successive incoming modes zero,one,zero, with the middle older prefix
[14,18,9,9]. Both remaining [7,9,4,9] and [7,9,4,14] prefixes are retained.
No inverse enumeration, later-coefficient condition or global exclusion is used.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Local constructor destructors and the four-column image projection are
   attributed repetitions of LowFifthZeroBranch's private utilities. -/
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

/-- This two-column image has no positive compatible predecessor. -/
theorem one_seventeen_impossible (s : List Nat)
    (h : LongCompatible [1,17] s) : False := by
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
      change OverflowTail [17] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons tail0
      have hb := growing_output_bounds 1 1 17 a1 z1 (by decide) hz1 hy1 hv1
      omega

private theorem actual_one_seventeen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [1,17]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 2
    (canonical_admissible _ _ _ he) (by decide) hK
  have hip : wordPrefix (nextColumns (columnSum e K) K) 2 =
      wordPrefix (columnSum d L) 2 := by
    rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]
  rw [hip,hp] at h
  exact one_seventeen_impossible _ h

private theorem three_fourteen_witness :
    NoOverflow [3,14] [1,17] 0 0 := by
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

/-- The same actual [3,14] row would force the impossible earlier [1,17] row. -/
theorem actual_three_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [3,14]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip : wordPrefix (nextColumns q K) 2 = [3,14] := by
    rw [prefix_two,prefix_two] at hp ⊢
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  have h0 := congrArg (fun w : List Nat => w.headD 0) hip
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hip
  change nextColumns q K 0 = 3 at h0
  change nextColumns q K 1 = 14 at h1
  have ho := forward_large_second_nongrowing q K 3 14 ha hK
    (by decide) (by decide) (by decide) h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := actual_noOverflow q K 0 2 ha (by omega) ho
  simp only [Nat.sub_zero] at hno
  rw [ho] at hno
  change NoOverflow (wordPrefix (nextColumns q K) 2) (wordPrefix q 2) 0 0 at hno
  rw [hip] at hno
  have hsafety : ∀ v, v ∈ [3,14] → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    all_goals exact ⟨by decide,by decide,by decide⟩
  have hprefix := interior_nongrowing_unique [3,14] (wordPrefix q 2) [1,17]
    0 0 hsafety (by decide) (by decide) hno three_fourteen_witness
  exact actual_one_seventeen_impossible (t-1) K e (by omega) (by omega) he hprefix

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

private theorem zero_zero_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_one_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 1 + lowDigit a z) :
    a = 9 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_one_zero_impossible (a z : Nat)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 1 + lowDigit a z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

/-- Three columns suffice to exclude growth of the supplied [7,9,0] image. -/
theorem seven_nine_zero_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 7)
    (h1 : nextColumns q K 1 = 9)
    (h2 : nextColumns q K 2 = 0) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail [nextColumns q K 1,nextColumns q K 2]
      [q 1,q 2] (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 7 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← h0]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 16 := by
      change 16 = q 0 at heq
      exact heq.symm
    rw [h1,h2,hzero] at htail
    obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons htail
    obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
    obtain ⟨heq1,hlow1⟩ := growing_source_balance 7 2 1 a1 z1 r1
      (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
    rw [hlow1,heq1] at tail1
    obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
    have hb := growing_output_bounds 2 z1 0 a2 z2 hz1 hz2 hy2 hv2
    omega

/-- Both zeros are needed to fix this nongrowing predecessor prefix. -/
theorem seven_nine_zero_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,9,0,0] s 0 0) :
    s = [3,14,9,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_ports a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨_heq2,hport2,hlow2⟩ := zero_zero_one_ports a2 z2 ha2 hz2 hy2 hv2
    rw [hlow2,hport2] at tail2
    obtain ⟨a3,z3,_s4,_hs3,_ha3,_hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
    exact False.elim (zero_one_zero_impossible a3 z3 hy3 hv3)
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := zero_one_one_ports a2 z2 ha2 hz2 hy2 hv2
    rw [hlow2,hport2] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := zero_one_one_ports a3 z3 ha3 hz3 hy3 hv3
    cases tail3
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2,heq3]

/-- The supplied actual double-zero row would force an earlier actual [3,14] row. -/
theorem actual_seven_nine_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,9,0,0]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_four q K L d hL hcols).trans hp
  have h0 := congrArg (fun w : List Nat => w.headD 0) hip
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hip
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hip
  change nextColumns q K 0 = 7 at h0
  change nextColumns q K 1 = 9 at h1
  change nextColumns q K 2 = 0 at h2
  have ho := seven_nine_zero_forward_nongrowing q K ha hK h0 h1 h2
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [7,9,0,0] ha (by omega) ho hip
  have hsource := seven_nine_zero_zero_nongrowing_source _ hno
  have he0 := congrArg (fun w : List Nat => w.headD 0) hsource
  have he1 := congrArg (fun w : List Nat => w.getD 1 0) hsource
  change q 0 = 3 at he0
  change q 1 = 14 at he1
  have htwo : wordPrefix q 2 = [3,14] := by
    rw [prefix_two,he0,he1]
  exact actual_three_fourteen_impossible (t-1) K e (by omega) (by omega) he htwo

private theorem eighteen_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The nongrowing predecessor of [14,18,0,0] is fixed as a complete four-column prefix. -/
theorem fourteen_eighteen_zero_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [14,18,0,0] s 0 0) :
    s = [7,9,0,0] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := eighteen_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := zero_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := zero_zero_ports a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2,heq3]

/-- This eliminates only the double-zero growing-source alternative, with explicit actual history. -/
theorem actual_fourteen_eighteen_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,18,0,0]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [14,18,0,0] ha (by omega) ho hip
  have hsource := fourteen_eighteen_zero_zero_nongrowing_source _ hno
  exact actual_seven_nine_zero_zero_impossible (t-1) K e (by omega) (by omega) he hsource

/-- The remaining prefix keeps both nongrowing predecessor alternatives at its final nine. -/
theorem fourteen_eighteen_nine_nine_nongrowing_sources
    (s : List Nat) (h : NoOverflow [14,18,9,9] s 0 0) :
    s = [7,9,4,9] ∨ s = [7,9,4,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := eighteen_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nine_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hlast := nine_zero_one_ports a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rcases hlast with ⟨heq3,_hport3,_hlow3⟩ | ⟨heq3,_hport3,_hlow3⟩
  · left
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2,heq3]
  · right
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2,heq3]

/-- The surviving actual row has a same-width nongrowing predecessor, with both final-nine choices. -/
theorem actual_fourteen_eighteen_nine_nine_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,18,9,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      (wordPrefix (columnSum e K) 4 = [7,9,4,9] ∨
        wordPrefix (columnSum e K) 4 = [7,9,4,14]) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [14,18,9,9] ha (by omega) ho hip
  have hsource := fourteen_eighteen_nine_nine_nongrowing_sources _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- The zero-middle-port branch has the SAME three predecessor rows with incoming modes 0,1,0. -/
theorem actual_eleven_eight_nine_two_three_modes
    (t L : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,8,9,2]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,14,9,0] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧
        H+1 = K ∧ nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 1 ∧
        wordPrefix (columnSum f H) 4 = [14,18,9,9] ∧
        ∃ g N, Canonical (orbit 196 (t-3)) g N ∧
          N = H ∧ nextWidth (columnSum g N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum g N) N i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g N) N = 0 ∧
          (wordPrefix (columnSum g N) 4 = [7,9,4,9] ∨
            wordPrefix (columnSum g N) 4 = [7,9,4,14]) := by
  obtain ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hfshape⟩ :=
    actual_eleven_eight_nine_two_transport t L d (by omega) hL hd hp
  have hfprefix : wordPrefix (columnSum f H) 4 = [14,18,9,9] := by
    rcases hfshape with hbad | hgood
    · exact False.elim (actual_fourteen_eighteen_zero_zero_impossible
        (t-2) H f (by omega) (by omega) hf hbad)
    · exact hgood
  obtain ⟨g,N,hg,hNeq,hgwidth,hgcols,hgo,hgprefix⟩ :=
    actual_fourteen_eighteen_nine_nine_previous
      (t-2) H f (by omega) (by omega) hf hfprefix
  have hgtime : (t-2)-1 = t-3 := by omega
  exact ⟨e,K,he,hKeq,hwidth,hcols,heo,heprefix,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hfprefix,
    g,N,by simpa only [hgtime] using hg,hNeq,hgwidth,hgcols,hgo,hgprefix⟩

#print axioms one_seventeen_impossible
#print axioms actual_three_fourteen_impossible
#print axioms actual_seven_nine_zero_zero_impossible
#print axioms actual_fourteen_eighteen_zero_zero_impossible
#print axioms fourteen_eighteen_nine_nine_nongrowing_sources
#print axioms actual_fourteen_eighteen_nine_nine_previous
#print axioms actual_eleven_eight_nine_two_three_modes

end Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
