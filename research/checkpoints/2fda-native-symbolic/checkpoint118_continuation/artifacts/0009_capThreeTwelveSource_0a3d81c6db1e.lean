import P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch

/-!
A symbolic obstruction for [3,12,5,v] and its two-step actual ancestors.
All actual transports retain the SAME predecessor, exact width, and every
forward column. Later coefficients remain unrestricted. No inverse query,
finite inverse census, or orbit calculation is used.
-/
namespace Actual196BSecondNongrowingRootOneLowThreeTwelveObstruction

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

/- The following six private utilities are attributed byte-identical copies
   from the current LowFifthZeroBranch source. -/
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

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

private theorem actual_two_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 2
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_two (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

/-- No positive local predecessor can emit the first two columns [1,16]. -/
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
      obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ :=
        overflow_uncons tail0
      have hb := growing_output_bounds 1 1 16 a1 z1
        (by decide) hz1 hy1 hv1
      omega

private theorem twelve_after_three_ports (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hv : 12 = lowDigit a 1 + lowDigit 12 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  refine ⟨?_,?_,?_⟩ <;>
    rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem three_twelve_five_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [12,5,v] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ :=
    overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ :=
    twelve_after_three_ports a1 z1 r1 ha1 hz1 hr1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ :=
    overflow_uncons tail1
  have hb := growing_output_bounds 9 1 5 a2 z2
    (by decide) hz2 hy2 hv2
  omega

/-- The reverse port after the second column rules out every growing source. -/
theorem three_twelve_five_forward_nongrowing
    (v : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [3,12,5,v]) :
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
    change nextColumns q K 0 = 3 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 3 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hbound,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 12 := by
      change 12 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [12,5,v] at hrest
    rw [hrest,hzero] at htail
    exact False.elim (three_twelve_five_growing_impossible v _ htail)

/-- The nongrowing source retains its exact residual fourth-column relation. -/
theorem three_twelve_five_nongrowing_source
    (v : Nat) (s : List Nat)
    (h : NoOverflow [3,12,5,v] s 0 0) :
    ∃ tail, s = 1 :: 16 :: 2 :: tail ∧ NoOverflow [v] tail 0 0 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 16 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 5 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 2 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  refine ⟨_s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0',heq1',heq2']

/-- Two genuine ancestry steps exclude every fourth coefficient in this family. -/
theorem actual_three_twelve_five_impossible
    (t L v : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,12,5,v]) : False := by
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
  have ho := three_twelve_five_forward_nongrowing v q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [3,12,5,v] ha hK ho hip
  obtain ⟨_tail,hsource,_hresidual⟩ :=
    three_twelve_five_nongrowing_source v (wordPrefix q 4) hno
  have htwo := congrArg (fun w : List Nat => w.take 2) hsource
  change wordPrefix q 2 = [1,16] at htwo
  exact actual_two_impossible [1,16] one_sixteen_impossible
    (t-1) K e (by omega) (by omega) he htwo

/-- The emitted nine keeps its forced source four and the final binary parameter. -/
theorem fourteen_nine_two_small_nongrowing_source
    (r : Nat) (hr : r ≤ 1) (s : List Nat)
    (h : NoOverflow [14,9,2,4+9*r] s 0 0) :
    s = [7,4,11,1+5*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 2 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 11 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (4+9*r) a3 1 0 z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 1+5*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']

/-- An image beginning with [7,4] cannot arise in the growing mode. -/
theorem seven_four_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (h0 : nextColumns q K 0 = 7) (h1 : nextColumns q K 1 = 4) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hb := growing_pair_bounds q K 7 4 ha hK
      (by decide) (by decide) ho1 h0 h1
    omega

/-- The second nongrowing step keeps the same binary parameter. -/
theorem seven_four_eleven_small_nongrowing_source
    (r : Nat) (hr : r ≤ 1) (s : List Nat)
    (h : NoOverflow [7,4,11,1+5*r] s 0 0) :
    s = [3,12,5,3*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 12 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 5 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (1+5*r) a3 0 0 z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 3*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

/-- The SAME actual predecessor of [14,9,2,4+9*r] has the exact same width. -/
theorem actual_fourteen_nine_two_small_previous
    (t L r : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hr : r ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,9,2,4+9*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [7,4,11,1+5*r] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [14,9,2,4+9*r] ha (by omega) ho hip
  have hsource := fourteen_nine_two_small_nongrowing_source r hr _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- The SAME actual predecessor of [7,4,11,1+5*r] is [3,12,5,3*r]. -/
theorem actual_seven_four_eleven_small_previous
    (t L r : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hr : r ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,4,11,1+5*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [3,12,5,3*r] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have h0 := congrArg (fun w : List Nat => w.headD 0) hip
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hip
  change nextColumns q K 0 = 7 at h0
  change nextColumns q K 1 = 4 at h1
  have ho := seven_four_forward_nongrowing q K ha hK h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [7,4,11,1+5*r] ha (by omega) ho hip
  have hsource := seven_four_eleven_small_nongrowing_source r hr _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- Three genuine ancestry steps exclude both members of the intermediate family. -/
theorem actual_seven_four_eleven_small_impossible
    (t L r : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hr : r ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,4,11,1+5*r]) : False := by
  obtain ⟨e,K,he,hKeq,_hwidth,_hcols,_ho,hsource⟩ :=
    actual_seven_four_eleven_small_previous t L r d
      (by omega) (by omega) hr hd hp
  exact actual_three_twelve_five_impossible
    (t-1) K (3*r) e (by omega) (by omega) he hsource

/-- Four genuine ancestry steps exclude both members of the initial family. -/
theorem actual_fourteen_nine_two_small_impossible
    (t L r : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L) (hr : r ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,9,2,4+9*r]) : False := by
  obtain ⟨e,K,he,hKeq,_hwidth,_hcols,_ho,hsource⟩ :=
    actual_fourteen_nine_two_small_previous t L r d
      (by omega) (by omega) hr hd hp
  exact actual_seven_four_eleven_small_impossible
    (t-1) K r e (by omega) (by omega) hr he hsource

#print axioms one_sixteen_impossible
#print axioms actual_three_twelve_five_impossible
#print axioms actual_fourteen_nine_two_small_previous
#print axioms actual_seven_four_eleven_small_previous
#print axioms actual_fourteen_nine_two_small_impossible

end Actual196BSecondNongrowingRootOneLowThreeTwelveObstruction
