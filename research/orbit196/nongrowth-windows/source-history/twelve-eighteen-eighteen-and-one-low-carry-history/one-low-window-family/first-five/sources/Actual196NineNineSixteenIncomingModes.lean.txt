import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
Necessary actual ancestry of [9,9,16,u], with arbitrary later coefficients.
The source-nine alternative is retained until a genuine earlier row excludes it.
This is an unpublished draft: independent review and strict compilation are pending.

The two constructor destructors, prefix_four, image_four and nongrowing_four
are structural copies from LowFifthNonzeroBranch (414712e6).
The three-column projections use the same form.
-/
namespace Actual196NineNineSixteenIncomingModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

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

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem take_three_prefix_four (q : Nat → Nat) :
    (wordPrefix q 4).take 3 = wordPrefix q 3 := by
  rw [prefix_four,prefix_three]
  rfl

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

private theorem nongrowing_three
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 3 = p) :
    NoOverflow p (wordPrefix q 3) 0 0 := by
  have h := actual_noOverflow q K 0 3 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 3) (wordPrefix q 3) 0 0 at h
  rw [hp] at h
  exact h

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

private theorem actual_three_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 3
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_three (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

private theorem positive_source_output_upper
    (A p a z v : Nat) (_hA : 0 < A ∧ A ≤ 8)
    (_hp : p < 2) (_hz : z < 2)
    (_hv : v = lowDigit a p + lowDigit (A+9*p) z) :
    v ≤ A+10 := by
  have hp' : p = 0 ∨ p = 1 := by omega
  rcases hp' with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at * <;> omega

private theorem four_outer_ports (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 0)
    (_hv : 4 = lowDigit a 0 + lowDigit a z) :
    a = 2 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem nine_outer_ports (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 0)
    (_hv : 9 = lowDigit a 0 + lowDigit a z) :
    a = 4 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- Both source-nine and source-fourteen alternatives are retained. -/
theorem nine_zero_one_sources (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 1)
    (_hv : 9 = lowDigit a 0 + lowDigit a z) :
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0) ∨
    (a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1) := by
  by_cases h : a = 9
  · left
    refine ⟨h,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem sixteen_zero_one_ports (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 1)
    (_hv : 16 = lowDigit a 0 + lowDigit a z) :
    a = 18 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem sixteen_one_one_ports (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 1)
    (_hv : 16 = lowDigit a 1 + lowDigit a z) :
    a = 17 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem eighteen_nine_growing_sources (a z r : Nat)
    (_ha : a < 19) (_hz : z < 2) (_hr : r < 2)
    (_hv : 9 = lowDigit a 1 + lowDigit 18 z)
    (_hreverse : SevenColumn.carry a r = z) :
    (a = 0 ∧ z = 0 ∧ SevenColumn.carry a 1 = 0) ∨
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1) := by
  by_cases h : z = 0
  · left
    refine ⟨?_,h,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem nine_sixteen_growing_tail_impossible (s : List Nat)
    (h : OverflowTail [9,16] s 18 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  rcases eighteen_nine_growing_sources a1 z1 r1
      ha1 hz1 hr1 hv1 hreverse1 with hzero | hnine
  · obtain ⟨heq,hport,hlow⟩ := hzero
    rw [hlow,heq,hport] at tail1
    obtain ⟨_a2,z2,_s2,_hs2,_ha2,hz2,_hy2,hv2,_tail2⟩ := overflow_uncons tail1
    simp only [SevenColumn.lowDigit] at hv2
    omega
  · obtain ⟨heq,hport,hlow⟩ := hnine
    rw [hlow,heq,hport] at tail1
    obtain ⟨_a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega

/-- The image prefix [9,9,16] has no growing forward source. -/
theorem forward_nine_nine_sixteen_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [9,9,16]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hcarry : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) hcarry
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,hcarry] at htail
    change OverflowTail (segment (nextColumns q K) 1 2) (segment q 1 2)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = 9 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 hcarry
    have houter : 9 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hcarry,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 18 := by
      change 18 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 2 = [9,16] at hrest
    rw [hrest,hzero] at htail
    change OverflowTail [9,16] (segment q 1 2) 18 1 1 at htail
    exact False.elim (nine_sixteen_growing_tail_impossible _ htail)

/-- Neither compatible incoming mode can emit [4,9,18]. -/
theorem four_nine_eighteen_impossible (s : List Nat)
    (h : LongCompatible [4,9,18] s) : False := by
  cases h with
  | noOverflow _hpositive hno =>
      obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons hno
      obtain ⟨_heq0,hport0,hlow0⟩ := four_outer_ports a0 z0 ha0 hz0 hy0 hv0
      rw [hlow0,hport0] at tail0
      obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
      obtain ⟨_heq1,hport1,hlow1⟩ := nine_outer_ports a1 z1 ha1 hz1 hy1 hv1
      rw [hlow1,hport1] at tail1
      obtain ⟨_a2,_z2,_s3,_hs2,ha2,hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [9,18] _ 13 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 4 5 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,_hy2,hv2,_tail2⟩ := overflow_uncons tail1
      have hb := positive_source_output_upper 5 z1 a2 z2 18
        (by decide) hz1 hz2 hv2
      omega

/-- This exclusion uses a genuine earlier canonical row. -/
theorem actual_four_nine_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [4,9,18]) : False := by
  exact actual_three_impossible [4,9,18] four_nine_eighteen_impossible
    t L d ht hL hd hp

/-- The growing balance after [1,3] cannot emit fourteen. -/
theorem one_three_fourteen_impossible (s : List Nat)
    (h : LongCompatible [1,3,14] s) : False := by
  cases h with
  | noOverflow hpositive hno =>
      cases hno with
      | cons _ha hz hy hv _tail =>
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
          omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [3,14] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 2 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,_hy2,hv2,_tail2⟩ := overflow_uncons tail1
      have hb := positive_source_output_upper 2 z1 a2 z2 14
        (by decide) hz1 hz2 hv2
      omega

theorem actual_one_three_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,3,14]) : False := by
  exact actual_three_impossible [1,3,14] one_three_fourteen_impossible
    t L d ht hL hd hp

/-- The source-nine branch and its full fourth-column ports remain explicit. -/
theorem nine_nine_sixteen_nongrowing_source
    (u : Nat) (s : List Nat) (h : NoOverflow [9,9,16,u] s 0 0) :
    (∃ a z, s = [4,9,18,a] ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = 0 ∧ u = lowDigit a 1 + lowDigit a z) ∨
    (∃ a z, s = [4,14,17,a] ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = 1 ∧ u = lowDigit a 1 + lowDigit a z) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nine_outer_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with hsmall | hlarge
  · obtain ⟨heq1,hport1,hlow1⟩ := hsmall
    rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := sixteen_zero_one_ports a2 z2 ha2 hz2 hy2 hv2
    rw [hlow2,hport2] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    cases tail3
    left
    refine ⟨a3,z3,?_,ha3,hz3,hy3,hv3⟩
    rw [hs0,hs1,hs2,hs3,heq0,heq1,heq2]
  · obtain ⟨heq1,hport1,hlow1⟩ := hlarge
    rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := sixteen_one_one_ports a2 z2 ha2 hz2 hy2 hv2
    rw [hlow2,hport2] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    cases tail3
    right
    refine ⟨a3,z3,?_,ha3,hz3,hy3,hv3⟩
    rw [hs0,hs1,hs2,hs3,heq0,heq1,heq2]

/-- Actual ancestry removes only the source-nine branch of the same predecessor. -/
theorem actual_nine_nine_sixteen_previous
    (u t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,16,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ a z, a < 19 ∧ z < 2 ∧ SevenColumn.carry a z = 1 ∧
        u = lowDigit a 1 + lowDigit a z ∧
        wordPrefix (columnSum e K) 4 = [4,14,17,a] := by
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
  have hip3 := congrArg (fun w : List Nat => w.take 3) hip
  change (wordPrefix (nextColumns q K) 4).take 3 =
    ([9,9,16,u] : List Nat).take 3 at hip3
  rw [take_three_prefix_four] at hip3
  change wordPrefix (nextColumns q K) 3 = [9,9,16] at hip3
  have ho := forward_nine_nine_sixteen_nongrowing q K ha (by omega) hip3
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [9,9,16,u] ha hK ho hip
  rcases nine_nine_sixteen_nongrowing_source u _ hno with hsmall | hlarge
  · obtain ⟨a,_z,hsource,_ha,_hz,_hy,_hv⟩ := hsmall
    have hsource3 := congrArg (fun w : List Nat => w.take 3) hsource
    change (wordPrefix q 4).take 3 =
      ([4,9,18,a] : List Nat).take 3 at hsource3
    rw [take_three_prefix_four] at hsource3
    change wordPrefix q 3 = [4,9,18] at hsource3
    exact False.elim (actual_four_nine_eighteen_impossible
      (t-1) K e (by omega) (by omega) he hsource3)
  · obtain ⟨a,z,hsource,has,hz,hy,hv⟩ := hlarge
    exact ⟨e,K,he,hKeq,hwidth,hcols,ho,a,z,has,hz,hy,hv,hsource⟩

/-- A growing head-four source cannot emit fourteen next. -/
theorem forward_four_fourteen_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 2 ≤ K)
    (h0 : nextColumns q K 0 = 4) (h1 : nextColumns q K 1 = 14) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hcarry : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) hcarry
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,hcarry] at htail
    change OverflowTail [nextColumns q K 1] [q 1]
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 hcarry
    have houter : 4 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← h0]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hcarry,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 13 := by
      change 13 = q 0 at heq
      exact heq.symm
    rw [h1,hzero] at htail
    change OverflowTail [14] [q 1] 13 1 1 at htail
    obtain ⟨_a1,z1,_s1,_hs1,_ha1,hz1,_hy1,hv1,_tail1⟩ := overflow_uncons htail
    simp only [SevenColumn.lowDigit] at hv1
    omega

private theorem fourteen_zero_zero_ports (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 0)
    (_hv : 14 = lowDigit a 0 + lowDigit a z) :
    a = 7 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem seventeen_zero_zero_ports (a z : Nat)
    (_ha : a < 19) (_hz : z < 2)
    (_hy : SevenColumn.carry a z = 0)
    (_hv : 17 = lowDigit a 0 + lowDigit a z) :
    a = 8 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

theorem four_fourteen_seventeen_nongrowing_source
    (a : Nat) (s : List Nat) (h : NoOverflow [4,14,17,a] s 0 0) :
    ∃ b z, s = [2,7,8,b] ∧ b < 19 ∧ z < 2 ∧
      SevenColumn.carry b z = 1 ∧ a = lowDigit b 0 + lowDigit b z := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := four_outer_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := fourteen_zero_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := seventeen_zero_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨b,z,_s4,hs3,hb,hz,hy,hv,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨b,z,?_,hb,hz,hy,hv⟩
  rw [hs0,hs1,hs2,hs3,heq0,heq1,heq2]

/-- The next genuine predecessor retains its terminal high carry. -/
theorem actual_four_fourteen_seventeen_previous
    (a t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,17,a]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ b z, b < 19 ∧ z < 2 ∧ SevenColumn.carry b z = 1 ∧
        a = lowDigit b 0 + lowDigit b z ∧
        wordPrefix (columnSum e K) 4 = [2,7,8,b] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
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
  change nextColumns q K 0 = 4 at h0
  change nextColumns q K 1 = 14 at h1
  have ho := forward_four_fourteen_nongrowing q K ha (by omega) h0 h1
  have hKeq : K = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [4,14,17,a] ha hK ho hip
  obtain ⟨b,z,hsource,hb,hz,hy,hv⟩ :=
    four_fourteen_seventeen_nongrowing_source a _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,b,z,hb,hz,hy,hv,hsource⟩

private theorem two_seven_eight_nongrowing_witness :
    NoOverflow [2,7,8] [1,3,14] 0 0 := by
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [7,8] [3,14] 0 0
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [8] [14] 0 1
  exact NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

/-- An actual [2,7,8,b] row must have a growing genuine predecessor. -/
theorem actual_two_seven_eight_growing_predecessor
    (b t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,8,b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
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
  have hip3 := congrArg (fun w : List Nat => w.take 3) hip
  change (wordPrefix (nextColumns q K) 4).take 3 =
    ([2,7,8,b] : List Nat).take 3 at hip3
  rw [take_three_prefix_four] at hip3
  change wordPrefix (nextColumns q K) 3 = [2,7,8] at hip3
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by
        change nextWidth q K = L at hwidth
        simpa [nextWidth,hzero] using hwidth
      have hno := nongrowing_three q K [2,7,8] ha (by omega) hzero hip3
      have hsafety : ∀ v, v ∈ [2,7,8] → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl
        all_goals exact ⟨by decide,by decide,by decide⟩
      have hsource := interior_nongrowing_unique [2,7,8]
        (wordPrefix q 3) [1,3,14] 0 0 hsafety
        (by decide) (by decide) hno two_seven_eight_nongrowing_witness
      exact False.elim (actual_one_three_fourteen_impossible
        (t-1) K e (by omega) (by omega) he hsource)
    · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by
    change nextWidth q K = L at hwidth
    simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

private theorem two_seven_eight_overflow_tail
    (b : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,7,8,b]) :
    q 0 = 11 ∧ OverflowTail [7,8,b] (segment q 1 3) 11 1 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 2 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 2 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 11 := by
    change 11 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [7,8,b] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [7,8,b] (segment q 1 3) 11 1 1 at htail
  exact ⟨hzero,htail⟩

private theorem two_seven_eight_growing_ports
    (b : Nat) (s : List Nat) (h : OverflowTail [7,8,b] s 11 1 1) :
    ∃ p q a z r, s = [5+9*p,3+9*q,a] ∧
      p < 2 ∧ q < 2 ∧ a < 19 ∧ z < 2 ∧ r < 2 ∧
      SevenColumn.carry (3+9*q) z = q ∧
      b = lowDigit a q + lowDigit (3+9*q) z ∧
      SevenColumn.carry a r = z := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hreverse3⟩ := tail3.outer_carry
  cases tail3
  refine ⟨z1,z2,a3,z3,r3,?_,hz1,hz2,ha3,hz3,hr3,hy3,hv3,hreverse3⟩
  rw [hs1,hs2,hs3,heq1,heq2]

/-- The growing source of [2,7,8,b] bounds the actual fourth image coefficient. -/
theorem two_seven_eight_growing_fourth_bound
    (b : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,7,8,b]) :
    b ≤ 13 := by
  obtain ⟨_hzero,htail⟩ := two_seven_eight_overflow_tail b q K ha hK ho hp
  obtain ⟨_p,qbit,a,z,_r,_hsource,_hp,hq,_ha,hz,_hr,_hy,hv,_hreverse⟩ :=
    two_seven_eight_growing_ports b _ htail
  exact positive_source_output_upper 3 qbit a z b (by decide) hq hz hv

/-- The last reverse port is retained after the fourth coefficient becomes nine. -/
theorem two_seven_eight_nine_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,7,8,9]) :
    ∃ p qbit r z, p < 2 ∧ qbit < 2 ∧ r < 2 ∧ z < 2 ∧
      SevenColumn.carry (6+9*r) z = r ∧
      wordPrefix q 4 = [11,5+9*p,3+9*qbit,6+9*r] := by
  obtain ⟨hzero,htail⟩ := two_seven_eight_overflow_tail 9 q K ha hK ho hp
  obtain ⟨p,qbit,a,r,z,hsource,hpbit,hqbit,ha,hr,hz,hy,hv,hreverse⟩ :=
    two_seven_eight_growing_ports 9 _ htail
  obtain ⟨heq,_hlow⟩ := growing_source_balance 3 6 qbit a r z
    (by decide) (by decide) hqbit ha hr hz hy hv hreverse
  refine ⟨p,qbit,r,z,hpbit,hqbit,hr,hz,?_,?_⟩
  · simpa only [heq] using hreverse
  · change q 0 :: segment q 1 3 = [11,5+9*p,3+9*qbit,6+9*r]
    rw [hzero,hsource,heq]

private theorem reverse_high_source_lower (a z : Nat)
    (_hz : z < 2) (_hy : SevenColumn.carry a z = 1) : 9 ≤ a := by
  simp only [SevenColumn.carry] at *
  omega

private theorem terminal_pair_nine (a b z : Nat)
    (_halower : 9 ≤ a) (_hbupper : b ≤ 13) (_hz : z < 2)
    (_hy : SevenColumn.carry b z = 1)
    (_hv : a = lowDigit b 0 + lowDigit b z) :
    a = 9 ∧ b = 9 := by
  constructor <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem terminal_nine_zero (u z : Nat)
    (_hz : z < 2) (_hy : SevenColumn.carry 9 z = 1)
    (_hv : u = lowDigit 9 1 + lowDigit 9 z) : u = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

/-- Three SAME actual predecessors force the fourth coefficient to vanish.
    All full-column maps, time indices, widths, modes and the final reverse port remain. -/
theorem actual_nine_nine_sixteen_three_step_transport
    (u t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,16,u]) :
    u = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [4,14,17,9] ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧
        H = K ∧ nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum g H) H = 0 ∧
        wordPrefix (columnSum g H) 4 = [2,7,8,9] ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          N+1 = H ∧ nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 1 ∧
          ∃ p qbit r z, p < 2 ∧ qbit < 2 ∧ r < 2 ∧ z < 2 ∧
            SevenColumn.carry (6+9*r) z = r ∧
            wordPrefix (columnSum h N) 4 = [11,5+9*p,3+9*qbit,6+9*r] := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,
      a,za,_ha,hza,hya,hva,heprefix⟩ :=
    actual_nine_nine_sixteen_previous u t L d (by omega) hL hd hp
  obtain ⟨g,H,hg,hHeq,hgwidth,hgcols,hgo,
      b,zb,_hb,hzb,hyb,hvb,hgprefix⟩ :=
    actual_four_fourteen_seventeen_previous a (t-1) K e
      (by omega) (by omega) he heprefix
  have hgtime : (t-1)-1 = t-2 := by omega
  have hg' : Canonical (orbit 196 (t-2)) g H := by
    simpa only [hgtime] using hg
  obtain ⟨h,N,hh,hNeq,hhwidth,hhcols,hho⟩ :=
    actual_two_seven_eight_growing_predecessor b (t-2) H g
      (by omega) (by omega) hg' hgprefix
  have hhtime : (t-2)-1 = t-3 := by omega
  have hh' : Canonical (orbit 196 (t-3)) h N := by
    simpa only [hhtime] using hh
  have hN : 4 ≤ N := by omega
  have hhimage := (image_four (columnSum h N) N H g
    (by omega) hhcols).trans hgprefix
  have hbupper := two_seven_eight_growing_fourth_bound b (columnSum h N) N
    (canonical_admissible _ _ _ hh') hN hho hhimage
  have halower := reverse_high_source_lower a za hza hya
  obtain ⟨ha9,hb9⟩ := terminal_pair_nine a b zb halower hbupper hzb hyb hvb
  have hu : u = 0 := by
    apply terminal_nine_zero u za hza
    · simpa only [ha9] using hya
    · simpa only [ha9] using hva
  have hshape := two_seven_eight_nine_forward_shape (columnSum h N) N
    (canonical_admissible _ _ _ hh') hN hho
    (by simpa only [hb9] using hhimage)
  refine ⟨hu,e,K,he,hKeq,hewidth,hecols,heo,?_,
    g,H,hg',hHeq,hgwidth,hgcols,hgo,?_,
    h,N,hh',hNeq,hhwidth,hhcols,hho,hshape⟩
  · simpa only [ha9] using heprefix
  · simpa only [hb9] using hgprefix

/-- The arbitrary fourth coefficient is zero; later coefficients remain unrestricted. -/
theorem actual_nine_nine_sixteen_fourth_zero
    (u t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,16,u]) : u = 0 := by
  exact (actual_nine_nine_sixteen_three_step_transport u t L d ht hL hd hp).1

/-- A positive fourth coefficient contradicts the same actual ancestry. -/
theorem actual_nine_nine_sixteen_positive_impossible
    (u t L : Nat) (d : Nat → Nat)
    (hu : 0 < u) (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,16,u]) : False := by
  have hzero := actual_nine_nine_sixteen_fourth_zero u t L d ht hL hd hp
  omega

#print axioms nine_zero_one_sources
#print axioms forward_nine_nine_sixteen_nongrowing
#print axioms four_nine_eighteen_impossible
#print axioms actual_four_nine_eighteen_impossible
#print axioms one_three_fourteen_impossible
#print axioms actual_one_three_fourteen_impossible
#print axioms nine_nine_sixteen_nongrowing_source
#print axioms actual_nine_nine_sixteen_previous
#print axioms forward_four_fourteen_nongrowing
#print axioms four_fourteen_seventeen_nongrowing_source
#print axioms actual_four_fourteen_seventeen_previous
#print axioms actual_two_seven_eight_growing_predecessor
#print axioms two_seven_eight_growing_fourth_bound
#print axioms two_seven_eight_nine_forward_shape
#print axioms actual_nine_nine_sixteen_three_step_transport
#print axioms actual_nine_nine_sixteen_fourth_zero
#print axioms actual_nine_nine_sixteen_positive_impossible

end Actual196NineNineSixteenIncomingModes
