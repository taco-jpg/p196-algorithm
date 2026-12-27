import P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch

/-!
Symbolic exclusions for the actual families beginning [4,14,16].
Every transport keeps the SAME canonical predecessor, its exact width,
and all forward columns. The three fifth-column conditions are explicit.
The six constructor/projection utilities are attributed copies from
LowSixteenElevenTransport; that donor is not an import dependency.
No inverse enumeration, orbit census or global196 conclusion is used.
This is a source candidate pending independent review and strict Lean.
-/
namespace Actual196BSecondNongrowingRootOneLowFourFourteenSixteenObstruction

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

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

/-- A positive local source cannot emit [1,3,14]. -/
theorem one_three_fourteen_impossible (s : List Nat)
    (h : LongCompatible [1,3,14] s) : False := by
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
      change OverflowTail [3,14] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
        overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 2 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ :=
        overflow_uncons tail1
      have hb := growing_output_bounds 2 z1 14 a2 z2 hz1 hz2 hy2 hv2
      omega

/-- The local exclusion applies to a genuine row after one actual step. -/
theorem actual_one_three_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,3,14]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 3
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_three (columnSum e K) K L d (by omega) hcols,hp] at h
  exact one_three_fourteen_impossible _ h

private theorem two_seven_eight_cases_growing_impossible
    (v w : Nat) (s : List Nat)
    (hcase : (v = 6 ∧ 14 ≤ w) ∨ (v = 7 ∧ w ≤ 2) ∨ (v = 9 ∧ w ≤ 4))
    (h : OverflowTail [7,8,v,w] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hvlo : 4 ≤ v := by
    rcases hcase with h | h | h <;> omega
  have hvhi : v ≤ 11 := by
    rcases hcase with h | h | h <;> omega
  have hbalance : 3+(v-3) = lowDigit a3 z2 + lowDigit (3+9*z2) z3 := by
    have hh : 3+(v-3) = v := by omega
    rw [hh]
    exact hv3
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 3 (v-3) z2 a3 z3 r3
    (by omega) (by omega) hz2 ha3 hz3 hr3 hy3 hbalance hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,_hs4,_ha4,hz4,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hb := growing_output_bounds (v-3) z3 w a4 z4 hz3 hz4 hy4 hv4
  rcases hcase with h | h | h <;> omega

/-- Each displayed suffix condition excludes the growing mode. -/
theorem two_seven_eight_cases_forward_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (hcase : (v = 6 ∧ 14 ≤ w) ∨ (v = 7 ∧ w ≤ 2) ∨ (v = 9 ∧ w ≤ 4))
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [2,7,8,v,w]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 2 7 8 v w 11 1 (by decide) (by decide)
    (fun s h => two_seven_eight_cases_growing_impossible v w s hcase h) q K ha hK hp

/-- Every nongrowing source has the same locally dead first three columns. -/
theorem two_seven_eight_nongrowing_source
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [2,7,8,v,w] s 0 0) :
    ∃ tail, s = 1 :: 3 :: 14 :: tail ∧ NoOverflow [v,w] tail 1 0 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 3 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 14 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  refine ⟨_s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0',heq1',heq2']

/-- Two real ancestry steps exclude the three bounded suffix families. -/
theorem actual_two_seven_eight_cases_impossible
    (t L v w : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 6 ≤ L)
    (hcase : (v = 6 ∧ 14 ≤ w) ∨ (v = 7 ∧ w ≤ 2) ∨ (v = 9 ∧ w ≤ 4))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,7,8,v,w]) : False := by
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
  have ho := two_seven_eight_cases_forward_nongrowing v w q K hcase ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [2,7,8,v,w] ha hK ho hip
  obtain ⟨_tail,hsource,_hresidual⟩ := two_seven_eight_nongrowing_source v w _ hno
  have hthree := congrArg (fun x : List Nat => x.take 3) hsource
  change wordPrefix q 3 = [1,3,14] at hthree
  exact actual_one_three_fourteen_impossible
    (t-1) K e (by omega) (by omega) he hthree

private theorem four_fourteen_growing_impossible
    (v u : Nat) (s : List Nat)
    (h : OverflowTail [14,16,v,u] s 13 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,_hy1,hv1,_tail1⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv1
  omega

/-- The first two target columns already force nongrowth. -/
theorem four_fourteen_sixteen_forward_nongrowing
    (v u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [4,14,16,v,u]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 4 14 16 v u 13 1 (by decide) (by decide)
    (fun s h => four_fourteen_growing_impossible v u s h) q K ha hK hp

private theorem eighteen_zero_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

/-- The complete nongrowing word lands in one of the three bounded exit cases. -/
theorem four_fourteen_sixteen_cases_nongrowing_source
    (v u : Nat) (s : List Nat)
    (hcase : (v = 13 ∧ 12 ≤ u) ∨ (v = 14 ∧ u ≤ 5) ∨ (v = 18 ∧ u ≤ 9))
    (h : NoOverflow [4,14,16,v,u] s 0 0) :
    ∃ a b, s = [2,7,8,a,b] ∧
      ((a = 6 ∧ 14 ≤ b) ∨ (a = 7 ∧ b ≤ 2) ∨ (a = 9 ∧ b ≤ 4)) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 7 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 8 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases hcase with ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩
  · obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 13 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 6 := by simpa using heq3
    have hport3' : z3 = 1 := by simpa using hport3
    rw [hlow3,hport3'] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    have hb : 14 ≤ a4 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    cases tail4
    refine ⟨6,a4,?_,Or.inl ⟨rfl,hb⟩⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3']
  · obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 14 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 7 := by simpa using heq3
    have hport3' : z3 = 0 := by simpa using hport3
    rw [hlow3,hport3'] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    have hb : a4 ≤ 2 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    cases tail4
    refine ⟨7,a4,?_,Or.inr (Or.inl ⟨rfl,hb⟩)⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3']
  · obtain ⟨heq3,hport3,hlow3⟩ := eighteen_zero_zero_ports a3 z3 ha3 hz3 hy3 hv3
    rw [hlow3,hport3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    have hb : a4 ≤ 4 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    cases tail4
    refine ⟨9,a4,?_,Or.inr (Or.inr ⟨rfl,hb⟩)⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3]

/-- Preserve the SAME full actual predecessor while transporting the suffix case. -/
theorem actual_four_fourteen_sixteen_cases_transport
    (t L v u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hcase : (v = 13 ∧ 12 ≤ u) ∨ (v = 14 ∧ u ≤ 5) ∨ (v = 18 ∧ u ≤ 9))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,14,16,v,u]) :
    ∃ e K a b, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [2,7,8,a,b] ∧
      ((a = 6 ∧ 14 ≤ b) ∨ (a = 7 ∧ b ≤ 2) ∨ (a = 9 ∧ b ≤ 4)) := by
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
  have ho := four_fourteen_sixteen_forward_nongrowing v u q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [4,14,16,v,u] ha hK ho hip
  obtain ⟨a,b,hsource,hnextcase⟩ := four_fourteen_sixteen_cases_nongrowing_source v u _ hcase hno
  exact ⟨e,K,a,b,he,hKeq,hwidth,hcols,ho,hsource,hnextcase⟩

/-- Three actual ancestry steps exclude all three stated suffix families. -/
theorem actual_four_fourteen_sixteen_cases_impossible
    (t L v u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L)
    (hcase : (v = 13 ∧ 12 ≤ u) ∨ (v = 14 ∧ u ≤ 5) ∨ (v = 18 ∧ u ≤ 9))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,14,16,v,u]) : False := by
  obtain ⟨e,K,a,b,he,hKeq,_hwidth,_hcols,_ho,hsource,hnextcase⟩ :=
    actual_four_fourteen_sixteen_cases_transport t L v u d
      (by omega) hL hcase hd hp
  exact actual_two_seven_eight_cases_impossible
    (t-1) K a b e (by omega) (by omega) hnextcase he hsource

theorem actual_four_fourteen_sixteen_thirteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L) (hu : 12 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,14,16,13,u]) : False := by
  exact actual_four_fourteen_sixteen_cases_impossible t L 13 u d
    ht hL (Or.inl ⟨rfl,hu⟩) hd hp

theorem actual_four_fourteen_sixteen_fourteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L) (hu : u ≤ 5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,14,16,14,u]) : False := by
  exact actual_four_fourteen_sixteen_cases_impossible t L 14 u d
    ht hL (Or.inr (Or.inl ⟨rfl,hu⟩)) hd hp

theorem actual_four_fourteen_sixteen_eighteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L) (hu : u ≤ 9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,14,16,18,u]) : False := by
  exact actual_four_fourteen_sixteen_cases_impossible t L 18 u d
    ht hL (Or.inr (Or.inr ⟨rfl,hu⟩)) hd hp

#print axioms one_three_fourteen_impossible
#print axioms actual_one_three_fourteen_impossible
#print axioms two_seven_eight_cases_forward_nongrowing
#print axioms two_seven_eight_nongrowing_source
#print axioms actual_two_seven_eight_cases_impossible
#print axioms four_fourteen_sixteen_forward_nongrowing
#print axioms four_fourteen_sixteen_cases_nongrowing_source
#print axioms actual_four_fourteen_sixteen_cases_transport
#print axioms actual_four_fourteen_sixteen_cases_impossible
#print axioms actual_four_fourteen_sixteen_thirteen_impossible
#print axioms actual_four_fourteen_sixteen_fourteen_impossible
#print axioms actual_four_fourteen_sixteen_eighteen_impossible

end Actual196BSecondNongrowingRootOneLowFourFourteenSixteenObstruction
