import P196.Actual196BSecondNongrowingRootOneLowFiveSixSixTransport

/-!
Necessary genuine ancestry of the surviving [14,1,14,9,0] branch.
The first two source words are proved from the exact nongrowing equations.
The third predecessor must grow and retains both unresolved binary ports.
Every canonical row, width, and full in-range forward-column map is kept.
There is no inverse enumeration, whole-prefix exclusion, or realizability claim.
-/
namespace Actual196BSecondNongrowingRootOneLowFourteenOneHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFiveSixSixTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- These private utilities are attributed exact copies of their complete
   defining declarations in LowFiveSixSixTransport, LowFifthZeroBranch,
   and LowFifthDoubleZeroExclusion. The latter is only a copy donor. -/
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

private theorem growing_pair_bounds
    (q : Nat → Nat) (K v w : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (ho : DecimalDigits.carry q K = 1)
    (h0 : nextColumns q K 0 = v) (h1 : nextColumns q K 1 = w) :
    v ≤ w+1 ∧ w ≤ v+10 := by
  have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail [nextColumns q K 1] [q 1]
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← h0]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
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
  rw [h1,hzero,hlow] at htail
  obtain ⟨a,z1,_r,_hs,_ha,hz1,hy1,hv,_tail⟩ := overflow_uncons htail
  exact growing_output_bounds v 1 w a z1 (by decide) hz1 hy1 hv

private theorem nine_zero_pair (a b z w : Nat)
    (ha : a < 19) (hb : b < 19) (hz : z < 2) (hw : w < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 1 + lowDigit a z)
    (hy' : SevenColumn.carry b w = z)
    (hv' : 0 = lowDigit b (SevenColumn.carry a 1) + lowDigit b w) :
    a = 4 ∧ b = 0 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  constructor <;>
    rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_zero_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_one_zero_impossible (a z : Nat)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 1 + lowDigit a z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

/-- A second output below the growing lower bound forces nongrowth. -/
theorem forward_small_second_nongrowing
    (q : Nat → Nat) (K v w : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hsmall : w+1 < v)
    (h0 : nextColumns q K 0 = v) (h1 : nextColumns q K 1 = w) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hb := growing_pair_bounds q K v w ha hK hv1 hv9 ho1 h0 h1
    omega

/-- The final zero resolves the emitted-nine ambiguity on the same local row. -/
theorem fourteen_one_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [14,1,14,9,0] s 0 0) :
    s = [7,0,17,4,0] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 0 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 14 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 17 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq3,heq4⟩ :=
    nine_zero_pair a3 a4 z3 z4 ha3 ha4 hz3 hz4 hy3 hv3 hy4 hv4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3,heq4]

/-- The two zero outputs retain their exact low and high ports. -/
theorem seven_zero_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,0,17,4,0] s 0 0) :
    s = [3,10,8,2,0] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := zero_zero_one_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 8 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 4 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 2 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := zero_zero_ports a4 z4 ha4 hz4 hy4 hv4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1,heq2',heq3',heq4]

/-- A final zero cannot occur after the forced low-one/high-zero boundary. -/
theorem three_ten_eight_two_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [3,10,8,2,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 10 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨_heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 2 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,_hs4,_ha4,_hz4,hy4,hv4,_tail4⟩ := nongrowing_uncons tail3
  exact zero_one_zero_impossible a4 z4 hy4 hv4

/-- Both unresolved binary ports are retained in the growing source. -/
theorem three_ten_eight_two_zero_growing_source
    (s : List Nat) (h : OverflowTail [10,8,2,0] s 12 1 1) :
    ∃ p q, p ≤ 1 ∧ q ≤ 1 ∧ s = [7+9*p,1+9*q,10,9] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 1 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 1 1 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨hz3one,_hz4zero,heq4,_hlow4⟩ :=
    growing_minus_one_balance 1 z3 a4 z4
      (by decide) hz3 ha4 hz4 hy4 hv4
  refine ⟨z1,z2,by omega,by omega,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,hz3one,heq4]

/-- A head above ten forces the SAME first predecessor to be nongrowing. -/
theorem actual_fourteen_one_fourteen_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [14,1,14,9,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [7,0,17,4,0] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_five q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [14,1,14,9,0] ha (by omega) ho hip
  have hsource := fourteen_one_fourteen_nongrowing_source _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- The small second output forces nongrowth of the SAME second predecessor. -/
theorem actual_seven_zero_seventeen_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,0,17,4,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [3,10,8,2,0] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have hip := (image_five q K L d hL hcols).trans hp
  have h0 := congrArg (fun w : List Nat => w.headD 0) hip
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hip
  change nextColumns q K 0 = 7 at h0
  change nextColumns q K 1 = 0 at h1
  have ho := forward_small_second_nongrowing q K 7 0 ha hK
    (by decide) (by decide) (by decide) h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [7,0,17,4,0] ha (by omega) ho hip
  have hsource := seven_zero_seventeen_nongrowing_source _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- The growing forward equations retain both binary source ports. -/
theorem three_ten_eight_two_zero_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [3,10,8,2,0]) :
    ∃ p r, p ≤ 1 ∧ r ≤ 1 ∧
      wordPrefix q 5 = [12,7+9*p,1+9*r,10,9] := by
  obtain ⟨hhead,htail⟩ := growing_five_frame 3 10 8 2 0
    (by decide) (by decide) q K ha hK ho hp
  obtain ⟨p,r,hpbit,hrbit,hrest⟩ :=
    three_ten_eight_two_zero_growing_source _ htail
  refine ⟨p,r,hpbit,hrbit,?_⟩
  change q 0 :: segment q 1 4 = [12,7+9*p,1+9*r,10,9]
  rw [hhead,hrest]

/-- The final zero excludes nongrowth, while the actual third row is retained. -/
theorem actual_three_ten_eight_two_zero_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,10,8,2,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p r, p ≤ 1 ∧ r ≤ 1 ∧
        wordPrefix (columnSum e K) 5 = [12,7+9*p,1+9*r,10,9] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hn : DecimalDigits.carry q K = 0
    · exact False.elim (three_ten_eight_two_zero_nongrowing_impossible _
        (nongrowing_five q K [3,10,8,2,0] ha hK hn hip))
    · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hsource := three_ten_eight_two_zero_forward_shape q K ha hK ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- Three SAME genuine predecessors have modes zero, zero, one and exact widths. -/
theorem actual_fourteen_one_three_step_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [14,1,14,9,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [7,0,17,4,0] ∧
      ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
        J = K ∧ nextWidth (columnSum f J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f J) J = 0 ∧
        wordPrefix (columnSum f J) 5 = [3,10,8,2,0] ∧
        ∃ g H, Canonical (orbit 196 (t-3)) g H ∧
          H+1 = J ∧ nextWidth (columnSum g H) H = J ∧
          (∀ i, i < J → nextColumns (columnSum g H) H i = columnSum f J i) ∧
          DecimalDigits.carry (columnSum g H) H = 1 ∧
          ∃ p r, p ≤ 1 ∧ r ≤ 1 ∧
            wordPrefix (columnSum g H) 5 = [12,7+9*p,1+9*r,10,9] := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,heprefix⟩ :=
    actual_fourteen_one_fourteen_previous t L d (by omega) (by omega) hd hp
  obtain ⟨f,J,hf,hJeq,hfwidth,hfcols,hfo,hfprefix⟩ :=
    actual_seven_zero_seventeen_previous (t-1) K e
      (by omega) (by omega) he heprefix
  have hftime : (t-1)-1 = t-2 := by omega
  have hf' : Canonical (orbit 196 (t-2)) f J := by
    simpa only [hftime] using hf
  obtain ⟨g,H,hg,hHeq,hgwidth,hgcols,hgo,hgprefix⟩ :=
    actual_three_ten_eight_two_zero_previous (t-2) J f
      (by omega) (by omega) hf' hfprefix
  have hgtime : (t-2)-1 = t-3 := by omega
  have hg' : Canonical (orbit 196 (t-3)) g H := by
    simpa only [hgtime] using hg
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,heprefix,
    f,J,hf',hJeq,hfwidth,hfcols,hfo,hfprefix,
    g,H,hg',hHeq,hgwidth,hgcols,hgo,hgprefix⟩

#print axioms forward_small_second_nongrowing
#print axioms fourteen_one_fourteen_nongrowing_source
#print axioms seven_zero_seventeen_nongrowing_source
#print axioms three_ten_eight_two_zero_nongrowing_impossible
#print axioms three_ten_eight_two_zero_growing_source
#print axioms actual_fourteen_one_fourteen_previous
#print axioms actual_seven_zero_seventeen_previous
#print axioms three_ten_eight_two_zero_forward_shape
#print axioms actual_three_ten_eight_two_zero_previous
#print axioms actual_fourteen_one_three_step_history

end Actual196BSecondNongrowingRootOneLowFourteenOneHistory
