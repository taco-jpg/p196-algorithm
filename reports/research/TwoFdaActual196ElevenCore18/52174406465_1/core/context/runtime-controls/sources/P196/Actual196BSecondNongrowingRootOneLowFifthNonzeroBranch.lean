import P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort
import P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch

/-!
Refine the complementary nonzero middle-port branch of LowFifthContinuation.
The remaining binary port b is retained through the SAME actual predecessor chain.
Its three successive four-column prefixes are [5,14,8,11+4*b],
[14,18,9,1+4*b], and [7,9,4,10+2*b], with incoming modes 0,1,0.
Later coefficients remain unrestricted; no inverse enumeration is used.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthContinuation
open Actual196BSecondNongrowingRootOneLowFifthFirstPort
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Constructor destructors and four-column projections are attributed copies
   of the private utilities in LowFifthZeroBranch, with unchanged definitions. -/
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

/-- A growing predecessor cannot supply a fourth column above fourteen. -/
theorem one_eight_eleven_large_impossible (v : Nat) (hvlarge : 14 < v)
    (s : List Nat) (h : LongCompatible [1,8,11,v] s) : False := by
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
      change OverflowTail [8,11,v] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 4 z1 a2 z2 r2
        (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hbound := growing_output_bounds 4 z2 v a3 z3 hz2 hz3 hy3 hv3
      omega

private theorem five_fourteen_eight_witness (b : Nat) (hb : b ≤ 1) :
    NoOverflow [5,14,8,11+4*b] [2,17,3,15+2*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  all_goals
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem two_seventeen_three_witness (b : Nat) (hb : b ≤ 1) :
    NoOverflow [2,17,3,15+2*b] [1,8,11,17+b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  all_goals
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

/-- Actual ancestry rules out both nongrowing alternatives through the same predecessor. -/
theorem actual_two_seventeen_three_high_impossible
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,17,3,15+2*b]) : False := by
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
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun w : List Nat => w.headD 0) hip
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hip
  change nextColumns q K 0 = 2 at h0
  change nextColumns q K 1 = 17 at h1
  have ho := forward_large_second_nongrowing q K 2 17 ha (by omega)
    (by decide) (by decide) (by decide) h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [2,17,3,15+2*b] ha hK ho hip
  have hsafety : ∀ v, v ∈ [2,17,3,15+2*b] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hsource := interior_nongrowing_unique [2,17,3,15+2*b]
    (wordPrefix q 4) [1,8,11,17+b] 0 0 hsafety
    (by decide) (by decide) hno (two_seventeen_three_witness b hb)
  exact actual_four_impossible [1,8,11,17+b]
    (one_eight_eleven_large_impossible (17+b) (by omega))
    (t-1) K e (by omega) (by omega) he hsource

private theorem eighteen_one_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 1 + lowDigit a z) :
    a = 8 ∧ z = 1 ∧ SevenColumn.carry a 1 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The supplied nongrowing prefix retains the final binary parameter. -/
theorem eleven_eight_eighteen_nongrowing_source
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : NoOverflow [11,8,18,2+9*b] s 0 0) :
    s = [5,14,8,11+4*b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 14 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := eighteen_one_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (2+9*b) a3 0 1 z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 11+4*b := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2,heq3']

/-- Every actual row in this binary family has a growing predecessor. -/
theorem actual_five_fourteen_eight_growing_predecessor
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,14,8,11+4*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hip := (image_four q K L d (by omega) hcols).trans hp
    have hno := nongrowing_four q K [5,14,8,11+4*b] ha (by omega) ho hip
    have hsafety : ∀ v, v ∈ [5,14,8,11+4*b] →
        1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have hsource := interior_nongrowing_unique [5,14,8,11+4*b]
      (wordPrefix q 4) [2,17,3,15+2*b] 0 0 hsafety
      (by decide) (by decide) hno (five_fourteen_eight_witness b hb)
    exact False.elim (actual_two_seventeen_three_high_impossible
      b (t-1) K e hb (by omega) (by omega) he hsource)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega

/- This scalar is the unchanged private five-fourteen scalar from LowFifthZeroBranch. -/
private theorem five_fourteen_growing_first (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hv : 14 = lowDigit a 1 + lowDigit 14 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  refine ⟨?_,?_,?_⟩ <;>
    rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem eighteen_eight_growing_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hv : 8 = lowDigit a 1 + lowDigit 18 z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 1 = 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem nine_high_growing_ports (b a z r : Nat)
    (hb : b ≤ 1) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 0)
    (hv : 11+4*b = lowDigit a 1 + lowDigit 9 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 1+4*b ∧ z = 0 := by
  constructor <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The terminal reverse carry fixes the last member of the growing source. -/
theorem five_fourteen_eight_growing_source
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : OverflowTail [14,8,11+4*b] s 14 1 1) :
    s = [18,9,1+4*b] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ :=
    five_fourteen_growing_first a1 z1 r1 ha1 hz1 hr1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,_hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    eighteen_eight_growing_ports a2 z2 ha2 hz2 hv2
  rw [hlow2,heq2,hport2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,_hport3⟩ :=
    nine_high_growing_ports b a3 z3 r3 hb ha3 hz3 hr3 hy3 hv3 hrev3
  cases tail3
  rw [hs1,hs2,hs3,heq1,heq2,heq3]

/-- The supplied growing forward source has the stated necessary prefix. -/
theorem five_fourteen_eight_forward_shape
    (b : Nat) (hb : b ≤ 1) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,14,8,11+4*b]) :
    wordPrefix q 4 = [14,18,9,1+4*b] := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 5 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 14 := by
    change 14 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [14,8,11+4*b] at hrest
  rw [hrest,hzero] at htail
  have hsource := five_fourteen_eight_growing_source b hb _ htail
  change q 0 :: segment q 1 3 = [14,18,9,1+4*b]
  rw [hzero,hsource]

/- This scalar is the unchanged private eighteen-zero scalar from DoubleZeroExclusion. -/
private theorem eighteen_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The emitted nine has its unique zero-input-port inverse in this branch. -/
theorem fourteen_eighteen_nine_low_nongrowing_source
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : NoOverflow [14,18,9,1+4*b] s 0 0) :
    s = [7,9,4,10+2*b] := by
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
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (1+4*b) a3 0 1 z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 10+2*b := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2,heq3']

/-- The genuine predecessor has the same width and the final binary parameter. -/
theorem actual_fourteen_eighteen_nine_low_previous
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,18,9,1+4*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [7,9,4,10+2*b] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [14,18,9,1+4*b] ha (by omega) ho hip
  have hsource := fourteen_eighteen_nine_low_nongrowing_source b hb _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- Extend the SAME first-port witnesses in the nonzero middle-port branch. -/
theorem actual_low_fifth_nonzero_branch_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,1,16,4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,10,17,11] ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧
        nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum g H) H = 1 ∧
        ∃ c2 c3, c2 ≤ 1 ∧ c3 ≤ 1 ∧ (c2 = 0 → c3 = 0) ∧
          wordPrefix (columnSum g H) 4 = [11,8,9+9*c2,2+9*c3] ∧
          ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
            nextWidth (columnSum h N) N = H ∧
            (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            (c2 = 1 →
              wordPrefix (columnSum h N) 4 = [5,14,8,11+4*c3] ∧
              ∃ j J, Canonical (orbit 196 (t-4)) j J ∧
                J+1 = N ∧ nextWidth (columnSum j J) J = N ∧
                (∀ i, i < N → nextColumns (columnSum j J) J i = columnSum h N i) ∧
                DecimalDigits.carry (columnSum j J) J = 1 ∧
                wordPrefix (columnSum j J) 4 = [14,18,9,1+4*c3] ∧
                ∃ k M, Canonical (orbit 196 (t-5)) k M ∧
                  M = J ∧ nextWidth (columnSum k M) M = J ∧
                  (∀ i, i < J → nextColumns (columnSum k M) M i = columnSum j J i) ∧
                  DecimalDigits.carry (columnSum k M) M = 0 ∧
                  wordPrefix (columnSum k M) 4 = [7,9,4,10+2*c3]) := by
  obtain ⟨e,K,he,hwidth,hcols,heo,heprefix,
    g,H,hg,hgwidth,hgcols,hgo,hshape,h,N,hh,hhwidth,hhcols,hho⟩ :=
    actual_low_fifth_first_port_zero t L d (by omega) hL hd hp
  obtain ⟨c2,c3,hc2,hc3,hcoupled,hgprefix⟩ := hshape
  refine ⟨e,K,he,hwidth,hcols,heo,heprefix,
    g,H,hg,hgwidth,hgcols,hgo,
    c2,c3,hc2,hc3,hcoupled,hgprefix,
    h,N,hh,hhwidth,hhcols,hho,?_⟩
  intro hc2one
  have hg_nonzero : wordPrefix (columnSum g H) 4 = [11,8,18,2+9*c3] := by
    simpa only [hc2one] using hgprefix
  have hKeq : K = L := by simpa [nextWidth,heo] using hwidth
  have hHeq : H+1 = K := by simpa [nextWidth,hgo] using hgwidth
  have hNeq : N = H := by simpa [nextWidth,hho] using hhwidth
  have hhimage := (image_four (columnSum h N) N H g (by omega) hhcols).trans hg_nonzero
  have hhno := nongrowing_four (columnSum h N) N [11,8,18,2+9*c3]
    (canonical_admissible _ _ _ hh) (by omega) hho hhimage
  have hhprefix := eleven_eight_eighteen_nongrowing_source c3 hc3 _ hhno
  obtain ⟨j,J,hj,hjwidth,hjcols,hjo⟩ :=
    actual_five_fourteen_eight_growing_predecessor
      c3 (t-3) N h hc3 (by omega) (by omega) hh hhprefix
  have hJeq : J+1 = N := by simpa [nextWidth,hjo] using hjwidth
  have hjimage := (image_four (columnSum j J) J N h (by omega) hjcols).trans hhprefix
  have hjprefix := five_fourteen_eight_forward_shape c3 hc3 (columnSum j J) J
    (canonical_admissible _ _ _ hj) (by omega) hjo hjimage
  have hjtime : (t-3)-1 = t-4 := by omega
  have hj' : Canonical (orbit 196 (t-4)) j J := by
    simpa only [hjtime] using hj
  obtain ⟨k,M,hk,hMeq,hkwidth,hkcols,hko,hkprefix⟩ :=
    actual_fourteen_eighteen_nine_low_previous
      c3 (t-4) J j hc3 (by omega) (by omega) hj' hjprefix
  have hktime : (t-4)-1 = t-5 := by omega
  exact ⟨hhprefix,j,J,hj',hJeq,hjwidth,hjcols,hjo,hjprefix,
    k,M,by simpa only [hktime] using hk,hMeq,hkwidth,hkcols,hko,hkprefix⟩

#print axioms one_eight_eleven_large_impossible
#print axioms actual_two_seventeen_three_high_impossible
#print axioms eleven_eight_eighteen_nongrowing_source
#print axioms actual_five_fourteen_eight_growing_predecessor
#print axioms five_fourteen_eight_forward_shape
#print axioms fourteen_eighteen_nine_low_nongrowing_source
#print axioms actual_fourteen_eighteen_nine_low_previous
#print axioms actual_low_fifth_nonzero_branch_transport

end Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch
