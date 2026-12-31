import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes

/-!
Refine only the third nongrowing alternative of BZeroTailModes.
All earlier rows are genuine canonical predecessors with full forward links.
The two final prefixes are retained, with arbitrary later coefficients.
Structural utilities below are attributed exact copies from the complete
TailModes API and LowFiveSixSixTransport; no inverse enumeration is used.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes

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

private theorem first_four_of_five
    (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    wordPrefix q 4 = [a,b,c,d] := by
  rw [prefix_five] at h
  have hfour := congrArg (fun w : List Nat => w.take 4) h
  change [q 0,q 1,q 2,q 3] = [a,b,c,d] at hfour
  rw [prefix_four]
  exact hfour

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

private theorem actual_five_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_five (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

private theorem five_forward_nongrowing
    (v a b c d : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hzero,htail⟩ :=
      growing_five_frame v a b c d hv1 hv9 q K ha hK ho1 hp
    exact False.elim (hdead _ htail)

/-- Reflection of the actual row supplies the width needed below. -/
theorem actual_one_five_seven_five_twelve_width
    (t L : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5,12]) :
    7 ≤ L := by
  let q := columnSum d L
  have ha : Admissible L q := canonical_admissible _ _ _ hd
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
  change q 0 = 1 at h0
  change q 1 = 5 at h1
  change q 2 = 7 at h2
  change q 3 = 5 at h3
  change q 4 = 12 at h4
  by_cases hlarge : 7 ≤ L
  · exact hlarge
  · have hpositive := ha.1
    have hcases : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have heven := ha.2.2.2.2 0 (by decide) (by decide)
      change q 0 % 2 = 0 at heven
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 1 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 2 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 3 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 4 at hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1 = q 4 at hs
      omega

private theorem growing_top_output_ports
    (A p a z : Nat) (_hA : 1 ≤ A) (_hA8 : A ≤ 8)
    (hp : p < 2) (ha : a < 19) (hz : z < 2)
    (_hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+10 = lowDigit a p + lowDigit (A+9*p) z) :
    p = 0 ∧ z = 1 ∧ a = 9 ∧ SevenColumn.carry a p = 0 := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have htriple : p = 0 ∧ z = 1 ∧ a = 9 := by
    rcases hp' with rfl | rfl <;> rcases hz' with rfl | rfl
    all_goals
      have hsum := Nat.mod_add_div a 10
      simp only [SevenColumn.carry,SevenColumn.lowDigit,true_and] at *
      omega
  exact ⟨htriple.1,htriple.2.1,htriple.2.2,
    by simp [htriple.1,htriple.2.2,SevenColumn.carry]⟩

/-- The fifth output fixes the final port and coefficient, retaining two bits. -/
theorem one_five_seven_five_twelve_growing_source
    (s : List Nat) (h : OverflowTail [5,7,5,12] s 10 1 1) :
    ∃ p q, p ≤ 1 ∧ q ≤ 1 ∧ s = [4+9*p,3+9*q,2,9] := by
  obtain ⟨a1,c1,_s1,hs1,ha1,hc1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a1 c1 u1
    (by decide) (by decide) (by decide) ha1 hc1 hu1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,c2,_s2,hs2,ha2,hc2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 3 c1 a2 c2 u2
    (by decide) (by decide) hc1 ha2 hc2 hu2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,c3,_s3,hs3,ha3,hc3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 3 2 c2 a3 c3 u3
    (by decide) (by decide) hc2 ha3 hc3 hu3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,c4,_s4,hs4,ha4,hc4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨hc3zero,_hc4one,ha4nine,_hlow4⟩ :=
    growing_top_output_ports 2 c3 a4 c4 (by decide) (by decide)
      hc3 ha4 hc4 hy4 hv4
  cases tail4
  refine ⟨c1,c2,by omega,by omega,?_⟩
  have hlist : s = [a1,a2,a3,a4] := by rw [hs1,hs2,hs3,hs4]
  simpa only [heq1,heq2,heq3,hc3zero,ha4nine,Nat.mul_zero,Nat.add_zero] using hlist

/-- This four-column terminal family has no positive compatible source. -/
theorem one_five_ten_small_impossible
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : LongCompatible [1,5,10+b,2+2*b] s) : False := by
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
      change OverflowTail [5,10+b,2+2*b] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a1 z1 u1
        (by decide) (by decide) (by decide) ha1 hz1 hu1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
      have hv2' : 4+(6+b) = lowDigit a2 z1 + lowDigit (4+9*z1) z2 := by
        omega
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 (6+b) z1 a2 z2 u2
        (by omega) (by omega) hz1 ha2 hz2 hu2 hy2 hv2' hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hbound := growing_output_bounds (6+b) z2 (2+2*b) a3 z3
        hz2 hz3 hy3 hv3
      omega

/-- The five-column terminal word is incompatible with either incoming mode. -/
theorem one_six_twelve_twelve_three_impossible
    (s : List Nat) (h : LongCompatible [1,6,12,12,3] s) : False := by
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
      change OverflowTail [6,12,12,3] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a1 z1 u1
        (by decide) (by decide) (by decide) ha1 hz1 hu1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 7 z1 a2 z2 u2
        (by decide) (by decide) hz1 ha2 hz2 hu2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
      obtain ⟨u3,hu3,hrev3⟩ := tail3.outer_carry
      obtain ⟨heq3,hlow3⟩ := growing_source_balance 7 5 z2 a3 z3 u3
        (by decide) (by decide) hz2 ha3 hz3 hu3 hy3 hv3 hrev3
      rw [hlow3,heq3] at tail3
      obtain ⟨a4,z4,_s4,_hs4,_ha4,hz4,hy4,hv4,_tail4⟩ := overflow_uncons tail3
      have hbound := growing_output_bounds 5 z3 3 a4 z4 hz3 hz4 hy4 hv4
      omega

private theorem five_two_growing_impossible
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [2,v,w] s 14 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 5 1 2 a z (by decide) hz hy hv
  omega

private theorem two_eleven_small_growing_impossible
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : OverflowTail [11,2*b,5+5*b] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  have ha18 : a1 = 18 ∧ z1 = 1 ∧ SevenColumn.carry a1 1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    have hsum := Nat.mod_add_div a1 10
    omega
  rw [ha18.2.2,ha18.1,ha18.2.1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hbound := growing_output_bounds 9 1 (2*b) a2 z2 (by decide) hz2 hy2 hv2
  omega

private theorem five_six_eleven_ten_growing_impossible
    (s : List Nat) (h : OverflowTail [6,11,10] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 1 1 a1 z1 u1
    (by decide) (by decide) (by decide) ha1 hz1 hu1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨_hz1zero,hz2one,ha2nine,hlow2⟩ :=
    growing_top_output_ports 1 z1 a2 z2 (by decide) (by decide)
      hz1 ha2 hz2 hy2 hv2
  rw [hlow2,ha2nine,hz2one] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
  omega

private theorem two_thirteen_growing_impossible
    (a b c : Nat) (s : List Nat)
    (h : OverflowTail [13,a,b,c] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons h
  have hbound := growing_output_bounds 2 1 13 a1 z1 (by decide) hz1 hy1 hv1
  omega

private theorem ten_low_four_witness (b : Nat) (hb : b ≤ 1) :
    NoOverflow [10,4,3+9*b,2] [5,2,1+5*b,11-10*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  ·
    change NoOverflow [10,4,3,2] [5,2,1,11] 0 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [4,3,2] [2,1,11] 0 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [3,2] [1,11] 0 0
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [2] [11] 0 1
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  ·
    change NoOverflow [10,4,12,2] [5,2,6,1] 0 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [4,12,2] [2,6,1] 0 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [12,2] [6,1] 0 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [2] [1] 0 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

private theorem five_two_four_witness (b : Nat) (hb : b ≤ 1) :
    NoOverflow [5,2,1+5*b,11-10*b] [2,11,2*b,5+5*b] 0 0 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  ·
    change NoOverflow [5,2,1,11] [2,11,0,5] 0 0
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [2,1,11] [11,0,5] 0 1
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [1,11] [0,5] 1 0
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [11] [5] 0 0
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _
  ·
    change NoOverflow [5,2,6,1] [2,11,2,10] 0 0
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [2,6,1] [11,2,10] 0 1
    refine NoOverflow.cons (z := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [6,1] [2,10] 1 0
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    change NoOverflow [1] [10] 0 1
    refine NoOverflow.cons (z := 1)
      (by decide) (by decide) (by decide) (by decide) ?_
    exact NoOverflow.nil _ _

private theorem five_six_eleven_witness :
    NoOverflow [5,6,11,10,14] [2,13,5,5,7] 0 0 := by
  change NoOverflow [5,6,11,10,14] [2,13,5,5,7] 0 0
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [6,11,10,14] [13,5,5,7] 0 1
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [11,10,14] [5,5,7] 1 0
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [10,14] [5,7] 0 0
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [14] [7] 0 0
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem two_thirteen_witness :
    NoOverflow [2,13,5,5,7] [1,6,12,12,3] 0 0 := by
  change NoOverflow [2,13,5,5,7] [1,6,12,12,3] 0 0
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [13,5,5,7] [6,12,12,3] 0 0
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [5,5,7] [12,12,3] 0 1
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [5,7] [12,3] 1 1
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [7] [3] 1 0
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem two_binary_zero_one_ports
    (b a z : Nat) (hb : b ≤ 1) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 2*b = lowDigit a 0 + lowDigit a z) :
    a = 10+b ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have heq : a = 10+b ∧ z = 0 := by
    rcases hb' with rfl | rfl
    all_goals
      have hsum := Nat.mod_add_div a 10
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      omega
  exact ⟨heq.1,heq.2,by simp only [heq.1,SevenColumn.carry]; omega⟩

private theorem two_eleven_small_nongrowing_source
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : NoOverflow [2,11,2*b,5+5*b] s 0 0) :
    s = [1,5,10+b,2+2*b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 11 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 5 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    two_binary_zero_one_ports b a2 z2 hb ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (5+5*b) a3 1 0 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 2+2*b := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2,heq3']

/-- Two genuine predecessor steps exclude this four-column family. -/
theorem actual_two_eleven_small_impossible
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,11,2*b,5+5*b]) : False := by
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
  have ho := four_forward_nongrowing 2 11 (2*b) (5+5*b)
    (by decide) (by decide) (two_eleven_small_growing_impossible b hb)
    q K ha hK hip
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hsource := two_eleven_small_nongrowing_source b hb _
    (nongrowing_four q K _ ha hK ho hip)
  exact actual_four_impossible [1,5,10+b,2+2*b]
    (one_five_ten_small_impossible b hb) (t-1) K e
    (by omega) (by omega) he hsource

/-- The same nongrowing row leads to the excluded four-column family. -/
theorem actual_five_two_four_impossible
    (b t L : Nat) (d : Nat → Nat)
    (hb : b ≤ 1) (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,2,1+5*b,11-10*b]) : False := by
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
  have ho := four_forward_nongrowing 5 2 (1+5*b) (11-10*b)
    (by decide) (by decide) (five_two_growing_impossible (1+5*b) (11-10*b))
    q K ha hK hip
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hsafety : ∀ v, v ∈ [5,2,1+5*b,11-10*b] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hsource := interior_nongrowing_unique [5,2,1+5*b,11-10*b]
    (wordPrefix q 4) [2,11,2*b,5+5*b] 0 0 hsafety
    (by decide) (by decide) (nongrowing_four q K _ ha hK ho hip)
    (five_two_four_witness b hb)
  exact actual_two_eleven_small_impossible b (t-1) K e hb
    (by omega) (by omega) he hsource

/-- The next actual nongrowing row reaches the locally impossible word. -/
theorem actual_two_thirteen_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,13,5,5,7]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := five_forward_nongrowing 2 13 5 5 7
    (by decide) (by decide) (two_thirteen_growing_impossible 5 5 7)
    q K ha hK hip
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hsafety : ∀ v, v ∈ [2,13,5,5,7] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  have hsource := interior_nongrowing_unique [2,13,5,5,7]
    (wordPrefix q 5) [1,6,12,12,3] 0 0 hsafety
    (by decide) (by decide) (nongrowing_five q K _ ha hK ho hip)
    two_thirteen_witness
  exact actual_five_impossible [1,6,12,12,3]
    one_six_twelve_twelve_three_impossible (t-1) K e
    (by omega) (by omega) he hsource

/-- Genuine ancestry excludes the candidate with first bit one and second zero. -/
theorem actual_five_six_eleven_ten_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,11,10,14]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have hfour := first_four_of_five (nextColumns q K) 5 6 11 10 14 hip
  have ho := four_forward_nongrowing 5 6 11 10
    (by decide) (by decide) five_six_eleven_ten_growing_impossible
    q K ha (by omega) hfour
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hsafety : ∀ v, v ∈ [5,6,11,10,14] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  have hsource := interior_nongrowing_unique [5,6,11,10,14]
    (wordPrefix q 5) [2,13,5,5,7] 0 0 hsafety
    (by decide) (by decide) (nongrowing_five q K _ ha hK ho hip)
    five_six_eleven_witness
  exact actual_two_thirteen_five_impossible (t-1) K e
    (by omega) (by omega) he hsource

private theorem nine_one_one_source
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a z) : a = 14 := by
  have hsum := Nat.mod_add_div a 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem nine_zero_one_sources
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) : a = 9 ∨ a = 14 := by
  have hsum := Nat.mod_add_div a 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem ten_thirteen_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,13,3,2,9] s 0 0) :
    s = [5,6,11,10,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by omega
  have hport0' : z0 = 0 := by omega
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 6 := by omega
  have hport1' : z1 = 1 := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 11 := by omega
  have hport2' : z2 = 1 := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 2 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 10 := by omega
  have hport3' : z3 = 1 := by omega
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have heq4 := nine_one_one_source a4 z4 ha4 hz4 hy4 hv4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4]

private theorem ten_thirteen_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,13,12,2,9] s 0 0) :
    s = [5,6,16,0,9] ∨ s = [5,6,16,0,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by omega
  have hport0' : z0 = 0 := by omega
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 6 := by omega
  have hport1' : z1 = 1 := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 16 := by omega
  have hport2' : z2 = 0 := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 2 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 0 := by omega
  have hport3' : z3 = 1 := by omega
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hchoice := nine_zero_one_sources a4 z4 ha4 hz4 hy4 hv4
  cases tail4
  rcases hchoice with heq4 | heq4
  · left
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4]
  · right
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4]

private theorem ten_two_bits_growing_impossible
    (p b : Nat) (_hp : p ≤ 1) (hb : b ≤ 1) (s : List Nat)
    (h : OverflowTail [4+9*p,3+9*b,2,9] s 9 0 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  have hz1one : z1 = 1 := by
    simp only [SevenColumn.carry] at hy1
    omega
  rw [hz1one] at hv1 tail1
  have hpzero : p = 0 := by
    simp only [SevenColumn.lowDigit] at hv1
    omega
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  have ha14 : a1 = 14 := by
    have hsum := Nat.mod_add_div a1 10
    simp only [SevenColumn.carry] at hrev1
    simp only [SevenColumn.lowDigit] at hv1
    omega
  have hlow1 : SevenColumn.carry a1 0 = 1 := by
    simp [ha14,SevenColumn.carry]
  rw [hlow1,ha14] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hbound2 := growing_output_bounds 5 1 (3+9*b) a2 z2
    (by decide) hz2 hy2 hv2
  have hbone : b = 1 := by omega
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  have hv2' : 5+7 = lowDigit a2 1 + lowDigit 14 z2 := by
    simpa only [hbone] using hv2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 7 1 a2 z2 u2
    (by decide) (by decide) (by decide) ha2 hz2 hu2 hy2 hv2' hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hbound3 := growing_output_bounds 7 z2 2 a3 z3 hz2 hz3 hy3 hv3
  omega

/-- Head ten uses its exceptional source nine; both binary alternatives still fail growth. -/
theorem ten_two_bits_forward_nongrowing
    (p b : Nat) (hp : p ≤ 1) (hb : b ≤ 1)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hprefix : wordPrefix (nextColumns q K) 5 = [10,4+9*p,3+9*b,2,9]) :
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
    have hhead := congrArg (fun w : List Nat => w.headD 0) hprefix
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
    have hrest := congrArg List.tail hprefix
    change segment (nextColumns q K) 1 4 = [4+9*p,3+9*b,2,9] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (ten_two_bits_growing_impossible p b hp hb _ htail)

/-- Genuine earlier rows force both bits while retaining the same nongrowing predecessor. -/
theorem actual_ten_two_bits_previous
    (p b t L : Nat) (d : Nat → Nat)
    (hp : p ≤ 1) (hb : b ≤ 1) (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 5 = [10,4+9*p,3+9*b,2,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧ p = 1 ∧ b = 1 ∧
      (wordPrefix (columnSum e K) 5 = [5,6,16,0,9] ∨
       wordPrefix (columnSum e K) 5 = [5,6,16,0,14]) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hprefix
  have ho := ten_two_bits_forward_nongrowing p b hp hb q K ha hK hip
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hpone : p = 1 := by
    by_cases hpzero : p = 0
    · have hfour := first_four_of_five (nextColumns q K)
        10 (4+9*p) (3+9*b) 2 9 hip
      have hfour' : wordPrefix (nextColumns q K) 4 = [10,4,3+9*b,2] := by
        simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hfour
      have hsafety : ∀ v, v ∈ [10,4,3+9*b,2] →
          1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> omega
      have hsource := interior_nongrowing_unique [10,4,3+9*b,2]
        (wordPrefix q 4) [5,2,1+5*b,11-10*b] 0 0 hsafety
        (by decide) (by decide) (nongrowing_four q K _ ha (by omega) ho hfour')
        (ten_low_four_witness b hb)
      exact False.elim (actual_five_two_four_impossible b (t-1) K e hb
        (by omega) (by omega) he hsource)
    · omega
  have hno := nongrowing_five q K _ ha hK ho hip
  have hbone : b = 1 := by
    by_cases hbzero : b = 0
    · have hno' : NoOverflow [10,13,3,2,9] (wordPrefix q 5) 0 0 := by
        simpa only [hpone,hbzero] using hno
      have hsource := ten_thirteen_three_nongrowing_source _ hno'
      exact False.elim (actual_five_six_eleven_ten_fourteen_impossible
        (t-1) K e (by omega) (by omega) he hsource)
    · omega
  have hno' : NoOverflow [10,13,12,2,9] (wordPrefix q 5) 0 0 := by
    simpa only [hpone,hbone] using hno
  have hsource := ten_thirteen_twelve_nongrowing_source _ hno'
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hpone,hbone,hsource⟩

def NongrowingTerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 5 = [10,13,12,2,9] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      (wordPrefix (columnSum f H) 5 = [5,6,16,0,9] ∨
       wordPrefix (columnSum f H) 5 = [5,6,16,0,14])

/-- The actual terminal word has this same growing/nongrowing two-row continuation. -/
theorem actual_one_five_seven_five_twelve_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5,12]) :
    NongrowingTerminalHistory t L d := by
  have hL := actual_one_five_seven_five_twelve_width t L d hd hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d (by omega) (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hip := (image_five q K L d (by omega) hcols).trans hp
  obtain ⟨hzero,htail⟩ :=
    growing_five_frame 1 5 7 5 12 (by decide) (by decide)
      q K ha (by omega) ho hip
  obtain ⟨p,b,hpbit,hbbit,hsource⟩ :=
    one_five_seven_five_twelve_growing_source _ htail
  have hE : wordPrefix q 5 = [10,4+9*p,3+9*b,2,9] := by
    change q 0 :: segment q 1 4 = [10,4+9*p,3+9*b,2,9]
    rw [hzero,hsource]
  obtain ⟨f,H,hf,hHeq,hfwidth,hfcols,hfo,hpone,hbone,hF⟩ :=
    actual_ten_two_bits_previous p b (t-1) K e hpbit hbbit
      (by omega) (by omega) he hE
  have hftime : (t-1)-1 = t-2 := by omega
  rw [hftime] at hf
  have hE' : wordPrefix (columnSum e K) 5 = [10,13,12,2,9] := by
    simpa only [hpone,hbone] using hE
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hE',f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩

def RefinedZeroPortTailHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
        ((DecimalDigits.carry (columnSum g J) J = 1) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0 ∧ NongrowingTerminalHistory (t-3) J g))

/-- Strengthen the existing witnesses, without selecting replacement rows. -/
theorem refine_zero_port_tail_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 8 ≤ t) (history : ZeroPortTailHistory t L d r z) :
    RefinedZeroPortTailHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨hgo,hJeq,hGprefix,hrzero,hzzero⟩ := hN
    have hY : wordPrefix (columnSum g J) 5 = [1,5,7,5,12] := by
      simpa only [hrzero,hzzero] using hGprefix
    have hextension := actual_one_five_seven_five_twelve_history
      (t-3) J g (by omega) hg hY
    exact Or.inr ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hextension⟩

/-- The nongrowing third alternative has the exact two additional actual rows. -/
theorem actual_zero_ports_refined_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 8 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    RefinedZeroPortTailHistory t L d r z := by
  exact refine_zero_port_tail_history t L d r z ht
    (actual_zero_ports_three_predecessors t L d r z (by omega) hL hr hz hd hp)

/-- Preserve the original first-growing alternative and every same actual row. -/
theorem actual_nine_thirteen_bzero_refined_nongrowing_tail
    (t L : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 7 ≤ L)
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
                RefinedZeroPortTailHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_tail_modes_history t L d (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_zero_port_tail_history (t-4) N h r z (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms actual_one_five_seven_five_twelve_width
#print axioms one_five_seven_five_twelve_growing_source
#print axioms one_five_ten_small_impossible
#print axioms one_six_twelve_twelve_three_impossible
#print axioms actual_two_eleven_small_impossible
#print axioms actual_five_two_four_impossible
#print axioms actual_two_thirteen_five_impossible
#print axioms actual_five_six_eleven_ten_fourteen_impossible
#print axioms ten_two_bits_forward_nongrowing
#print axioms actual_ten_two_bits_previous
#print axioms actual_one_five_seven_five_twelve_history
#print axioms refine_zero_port_tail_history
#print axioms actual_zero_ports_refined_history
#print axioms actual_nine_thirteen_bzero_refined_nongrowing_tail

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail
