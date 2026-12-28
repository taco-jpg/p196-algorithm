import P196.Actual196BSecondNongrowingRootOneLowFifthContinuation

/-!
Refine the zero middle-port branch of LowFifthContinuation.
The SAME actual [11,8,9,2] row forces a nongrowing predecessor
[5,14,9,0], followed by a growing predecessor whose four-column prefix
is [14,18,0,0] or [14,18,9,9]. Both alternatives remain explicit.
The final consumer preserves the three previously supplied canonical rows
and appends one genuine older row only when the middle port is zero.
Later coefficients are unrestricted. No inverse enumeration is used.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthZeroBranch

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- These two local destructors repeat the defining constructors only. -/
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

/-- A growing source emits a head at most ten. -/
theorem forward_head_gt_ten_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hhead : 10 < nextColumns q K 0) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    simp only [SevenColumn.lowDigit] at houter
    omega

/-- The supplied first two columns can rule out growth without choosing a prefix inverse. -/
theorem forward_large_second_nongrowing
    (q : Nat → Nat) (K v w : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hlarge : v+10 < w)
    (h0 : nextColumns q K 0 = v) (h1 : nextColumns q K 1 = w) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hb := growing_pair_bounds q K v w ha hK hv1 hv9 ho1 h0 h1
    omega

/-- The fourth emitted column exceeds the growing bound; a nongrowing head one is impossible. -/
theorem one_eight_ten_fourteen_impossible (s : List Nat)
    (h : LongCompatible [1,8,10,14] s) : False := by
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
      change OverflowTail [8,10,14] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 3 z1 a2 z2 r2
        (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hbound := growing_output_bounds 3 z2 14 a3 z3 hz2 hz3 hy3 hv3
      omega

private theorem five_fourteen_growing_first (a z r : Nat)
    (_ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hv : 14 = lowDigit a 1 + lowDigit 14 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  refine ⟨?_,?_,?_⟩ <;>
    rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem five_fourteen_four_growing_tail_impossible
    (s : List Nat) (h : OverflowTail [14,4] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ :=
    five_fourteen_growing_first a1 z1 r1 ha1 hz1 hr1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 9 1 4 a2 z2 (by decide) hz2 hy2 hv2
  omega

/-- The supplied three-column image [5,14,4] cannot come from growth. -/
theorem five_fourteen_four_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 5)
    (h1 : nextColumns q K 1 = 14)
    (h2 : nextColumns q K 2 = 4) :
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
    have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← h0]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 14 := by
      change 14 = q 0 at heq
      exact heq.symm
    rw [h1,h2,hzero] at htail
    exact False.elim (five_fourteen_four_growing_tail_impossible _ htail)

private theorem five_fourteen_four_one_witness :
    NoOverflow [5,14,4,1] [2,17,1,10] 0 0 := by
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

private theorem two_seventeen_one_ten_witness :
    NoOverflow [2,17,1,10] [1,8,10,14] 0 0 := by
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

/-- Three genuine predecessors rule out the first ambiguous nongrowing source. -/
theorem actual_five_fourteen_four_one_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,14,4,1]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  change nextWidth q K = L at hwidth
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
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hip
  change nextColumns q K 0 = 5 at h0
  change nextColumns q K 1 = 14 at h1
  change nextColumns q K 2 = 4 at h2
  have ho := five_fourteen_four_forward_nongrowing q K ha (by omega) h0 h1 h2
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hactual := nongrowing_four q K [5,14,4,1] ha hK ho hip
  have hsafety : ∀ v, v ∈ [5,14,4,1] → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide,by decide,by decide⟩
  have heprefix := interior_nongrowing_unique [5,14,4,1]
    (wordPrefix q 4) [2,17,1,10] 0 0 hsafety
    (by decide) (by decide) hactual five_fourteen_four_one_witness
  obtain ⟨f,H,hf,hfwidth,hfcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) K e (by omega) he
  let r := columnSum f H
  change nextWidth r H = K at hfwidth
  have hra : Admissible H r := canonical_admissible _ _ _ hf
  have hrmax : nextWidth r H ≤ H+1 := by
    unfold nextWidth
    split <;> omega
  have hH : 4 ≤ H := by
    change nextWidth r H = K at hfwidth
    omega
  have hrip := (image_four r H K e (by omega) hfcols).trans heprefix
  have hr0 := congrArg (fun w : List Nat => w.headD 0) hrip
  have hr1 := congrArg (fun w : List Nat => w.getD 1 0) hrip
  change nextColumns r H 0 = 2 at hr0
  change nextColumns r H 1 = 17 at hr1
  have hro := forward_large_second_nongrowing r H 2 17 hra (by omega)
    (by decide) (by decide) (by decide) hr0 hr1
  have hHeq : H = K := by simpa [nextWidth,hro] using hfwidth
  have hractual := nongrowing_four r H [2,17,1,10] hra hH hro hrip
  have hrsafety : ∀ v, v ∈ [2,17,1,10] → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide,by decide,by decide⟩
  have hfprefix := interior_nongrowing_unique [2,17,1,10]
    (wordPrefix r 4) [1,8,10,14] 0 0 hrsafety
    (by decide) (by decide) hractual two_seventeen_one_ten_witness
  exact actual_four_impossible [1,8,10,14] one_eight_ten_fourteen_impossible
    ((t-1)-1) H f (by omega) (by omega) hf hfprefix

private theorem nine_two_pair (a b z w : Nat)
    (_ha : a < 19) (_hb : b < 19) (hz : z < 2) (hw : w < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 1 + lowDigit a z)
    (hy' : SevenColumn.carry b w = z)
    (hv' : 2 = lowDigit b (SevenColumn.carry a 1) + lowDigit b w) :
    (a = 4 ∧ b = 1) ∨ (a = 9 ∧ b = 0) := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- Both nongrowing sources of the emitted nine are retained before actual ancestry is used. -/
theorem eleven_eight_nine_two_nongrowing_sources
    (s : List Nat) (h : NoOverflow [11,8,9,2] s 0 0) :
    s = [5,14,4,1] ∨ s = [5,14,9,0] := by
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
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair := nine_two_pair a2 a3 z2 z3 ha2 ha3 hz2 hz3 hy2 hv2 hy3 hv3
  cases tail3
  rcases hpair with ⟨h2,h3⟩ | ⟨h2,h3⟩
  · left
    rw [hs0,hs1,hs2,hs3,heq0',heq1',h2,h3]
  · right
    rw [hs0,hs1,hs2,hs3,heq0',heq1',h2,h3]

/-- This refines a SUPPLIED actual nongrowing predecessor, without replacing its witness. -/
theorem actual_eleven_eight_nine_two_nongrowing_source
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (h : NoOverflow [11,8,9,2] (wordPrefix (columnSum d L) 4) 0 0) :
    wordPrefix (columnSum d L) 4 = [5,14,9,0] := by
  rcases eleven_eight_nine_two_nongrowing_sources _ h with hbad | hgood
  · exact False.elim (actual_five_fourteen_four_one_impossible t L d ht hL hd hbad)
  · exact hgood

/-- The final zero is inconsistent with the ports forced by [2,17,4]. -/
theorem two_seventeen_four_zero_impossible (s : List Nat)
    (h : LongCompatible [2,17,4,0] s) : False := by
  cases h with
  | noOverflow _hpositive hno =>
      obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons hno
      obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
        (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
      have hport0' : z0 = 0 := by simpa using hport0
      rw [hlow0,hport0'] at tail0
      obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
      obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 17 a1 0 0 z1
        (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
      have hport1' : z1 = 1 := by simpa using hport1
      rw [hlow1,hport1'] at tail1
      obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
      obtain ⟨_heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      have hport2' : z2 = 0 := by simpa using hport2
      rw [hlow2,hport2'] at tail2
      obtain ⟨a3,z3,_s4,_hs3,_ha3,_hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [17,4,0] _ 11 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons tail0
      have hb := growing_output_bounds 2 1 17 a1 z1 (by decide) hz1 hy1 hv1
      omega

private theorem nine_zero_pair (a b z w : Nat)
    (_ha : a < 19) (hb : b < 19) (hz : z < 2) (hw : w < 2)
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

/-- Joint use of the emitted nine and zero fixes the whole nongrowing prefix. -/
theorem five_fourteen_nine_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,14,9,0] s 0 0) :
    s = [2,17,4,0] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 17 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h2,h3⟩ := nine_zero_pair a2 a3 z2 z3 ha2 ha3 hz2 hz3 hy2 hv2 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',h2,h3]

/-- The same actual [5,14,9,0] row must have a growing predecessor. -/
theorem actual_five_fourteen_nine_zero_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,14,9,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  change nextWidth q K = L at hwidth
  have ha : Admissible K q := canonical_admissible _ _ _ he
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hip := (image_four q K L d (by omega) hcols).trans hp
    have hno := nongrowing_four q K [5,14,9,0] ha (by omega) ho hip
    have hsource := five_fourteen_nine_zero_nongrowing_source _ hno
    exact False.elim (actual_four_impossible [2,17,4,0]
      two_seventeen_four_zero_impossible (t-1) K e (by omega) (by omega) he hsource)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega

private theorem growing_nine_zero_pair (a b z w r : Nat)
    (ha : a < 19) (hb : b < 19) (hz : z < 2) (hw : w < 2) (hr : r < 2)
    (hv : 9 = lowDigit a 1 + lowDigit 18 z)
    (hy' : SevenColumn.carry a w = z)
    (hv' : 0 = lowDigit b (SevenColumn.carry a 1) + lowDigit a w)
    (hreverse : SevenColumn.carry b r = w) :
    (a = 0 ∧ b = 0) ∨ (a = 9 ∧ b = 9) := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hz' with rfl | rfl <;>
    rcases hw' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The last reverse carry is retained in both growing alternatives. -/
theorem five_fourteen_nine_zero_growing_sources
    (s : List Nat) (h : OverflowTail [14,9,0] s 14 1 1) :
    s = [18,0,0] ∨ s = [18,9,9] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ :=
    five_fourteen_growing_first a1 z1 r1 ha1 hz1 hr1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,_hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hpair := growing_nine_zero_pair a2 a3 z2 z3 r3
    ha2 ha3 hz2 hz3 hr3 hv2 hy3 hv3 hrev3
  cases tail3
  rcases hpair with ⟨h2,h3⟩ | ⟨h2,h3⟩
  · left
    rw [hs1,hs2,hs3,heq1,h2,h3]
  · right
    rw [hs1,hs2,hs3,heq1,h2,h3]

/-- The supplied growing forward source has one of exactly these necessary prefixes. -/
theorem five_fourteen_nine_zero_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,14,9,0]) :
    wordPrefix q 4 = [14,18,0,0] ∨ wordPrefix q 4 = [14,18,9,9] := by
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
  change segment (nextColumns q K) 1 3 = [14,9,0] at hrest
  rw [hrest,hzero] at htail
  rcases five_fourteen_nine_zero_growing_sources _ htail with hleft | hright
  · left
    change q 0 :: segment q 1 3 = [14,18,0,0]
    rw [hzero,hleft]
  · right
    change q 0 :: segment q 1 3 = [14,18,9,9]
    rw [hzero,hright]

/-- The actual zero-middle-port row has the exact next two incoming modes, zero then one. -/
theorem actual_eleven_eight_nine_two_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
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
        (wordPrefix (columnSum f H) 4 = [14,18,0,0] ∨
          wordPrefix (columnSum f H) 4 = [14,18,9,9]) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  change nextWidth q K = L at hwidth
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 11 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [11,8,9,2] ha (by omega) ho hip
  have hsource := actual_eleven_eight_nine_two_nongrowing_source
    (t-1) K e (by omega) (by omega) he hno
  obtain ⟨f,H,hf,hfwidth,hfcols,hfo⟩ :=
    actual_five_fourteen_nine_zero_growing_predecessor
      (t-1) K e (by omega) (by omega) he hsource
  have hHeq : H+1 = K := by simpa [nextWidth,hfo] using hfwidth
  have hfimage := (image_four (columnSum f H) H K e (by omega) hfcols).trans hsource
  have hfshape := five_fourteen_nine_zero_forward_shape (columnSum f H) H
    (canonical_admissible _ _ _ hf) (by omega) hfo hfimage
  have hftime : (t-1)-1 = t-2 := by omega
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource,
    f,H,by simpa only [hftime] using hf,hHeq,hfwidth,hfcols,hfo,hfshape⟩

/-- Append an older actual row to the SAME three-row LowFifthContinuation witnesses. -/
theorem actual_low_fifth_zero_branch_transport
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
        ∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
          (c2 = 0 → c1 = 0 ∧ c3 = 0) ∧
          wordPrefix (columnSum g H) 4 = [11,8+9*c1,9+9*c2,2+9*c3] ∧
          ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
            nextWidth (columnSum h N) N = H ∧
            (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            (c2 = 0 →
              wordPrefix (columnSum h N) 4 = [5,14,9,0] ∧
              ∃ j J, Canonical (orbit 196 (t-4)) j J ∧
                J+1 = N ∧ nextWidth (columnSum j J) J = N ∧
                (∀ i, i < N → nextColumns (columnSum j J) J i = columnSum h N i) ∧
                DecimalDigits.carry (columnSum j J) J = 1 ∧
                (wordPrefix (columnSum j J) 4 = [14,18,0,0] ∨
                  wordPrefix (columnSum j J) 4 = [14,18,9,9])) := by
  obtain ⟨e,K,he,hwidth,hcols,heo,heprefix,
    g,H,hg,hgwidth,hgcols,hgo,hshape,h,N,hh,hhwidth,hhcols,hho⟩ :=
    actual_low_fifth_zero_three_modes t L d (by omega) hL hd hp
  obtain ⟨c1,c2,c3,hc1,hc2,hc3,hcoupled,hgprefix⟩ := hshape
  refine ⟨e,K,he,hwidth,hcols,heo,heprefix,
    g,H,hg,hgwidth,hgcols,hgo,
    c1,c2,c3,hc1,hc2,hc3,hcoupled,hgprefix,
    h,N,hh,hhwidth,hhcols,hho,?_⟩
  intro hc2zero
  obtain ⟨hc1zero,hc3zero⟩ := hcoupled hc2zero
  have hgzero : wordPrefix (columnSum g H) 4 = [11,8,9,2] := by
    simpa only [hc1zero,hc2zero,hc3zero,Nat.mul_zero,Nat.add_zero] using hgprefix
  have hKeq : K = L := by simpa [nextWidth,heo] using hwidth
  have hHeq : H+1 = K := by simpa [nextWidth,hgo] using hgwidth
  have hNeq : N = H := by simpa [nextWidth,hho] using hhwidth
  have hhimage := (image_four (columnSum h N) N H g (by omega) hhcols).trans hgzero
  have hhno := nongrowing_four (columnSum h N) N [11,8,9,2]
    (canonical_admissible _ _ _ hh) (by omega) hho hhimage
  have hhprefix := actual_eleven_eight_nine_two_nongrowing_source
    (t-3) N h (by omega) (by omega) hh hhno
  obtain ⟨j,J,hj,hjwidth,hjcols,hjo⟩ :=
    actual_five_fourteen_nine_zero_growing_predecessor
      (t-3) N h (by omega) (by omega) hh hhprefix
  have hJeq : J+1 = N := by simpa [nextWidth,hjo] using hjwidth
  have hjimage := (image_four (columnSum j J) J N h (by omega) hjcols).trans hhprefix
  have hjshape := five_fourteen_nine_zero_forward_shape (columnSum j J) J
    (canonical_admissible _ _ _ hj) (by omega) hjo hjimage
  have hjtime : (t-3)-1 = t-4 := by omega
  exact ⟨hhprefix,j,J,by simpa only [hjtime] using hj,hJeq,hjwidth,hjcols,hjo,hjshape⟩

#print axioms one_eight_ten_fourteen_impossible
#print axioms actual_five_fourteen_four_one_impossible
#print axioms eleven_eight_nine_two_nongrowing_sources
#print axioms two_seventeen_four_zero_impossible
#print axioms actual_five_fourteen_nine_zero_growing_predecessor
#print axioms five_fourteen_nine_zero_forward_shape
#print axioms actual_eleven_eight_nine_two_transport
#print axioms actual_low_fifth_zero_branch_transport

end Actual196BSecondNongrowingRootOneLowFifthZeroBranch
