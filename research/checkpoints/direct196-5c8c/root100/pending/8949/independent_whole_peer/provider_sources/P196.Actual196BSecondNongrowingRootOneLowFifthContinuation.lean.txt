import P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow

/-!
Continue the c=0 nongrowing fifth-row alternative through genuine actual
predecessors. Its prefix [5,1,16,4] forces the next modes zero,one,zero.
The middle growing source keeps three binary ports; no local predecessor
is substituted for an actual canonical row. Later coefficients are free.
This is a source candidate; independent review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowZeroFifthRow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- A positive compatible predecessor cannot emit this four-column prefix. -/
theorem one_five_eight_fifteen_impossible (s : List Nat)
    (h : LongCompatible [1,5,8,15] s) : False := by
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
      change OverflowTail [5,8,15] _ 10 1 1 at tail0
      obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 4 z1 a2 z2 r2
        (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hbound := growing_output_bounds 4 z2 15 a3 z3 hz2 hz3 hy3 hv3
      omega

/-- The four-column obstruction holds at every positive actual time. -/
theorem actual_one_five_eight_fifteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,5,8,15]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 4
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 4 =
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  rw [himage,hp] at hactual
  exact one_five_eight_fifteen_impossible _ hactual

private theorem two_ten_nongrowing_witness :
    NoOverflow [2,10,17,11] [1,5,8,15] 0 0 := by
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

/-- The nongrowing alternative would create the excluded earlier actual row. -/
theorem actual_two_ten_seventeen_eleven_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,10,17,11]) :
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
  · have hKeq : K = L := by
      change nextWidth q K = L at hwidth
      simpa [nextWidth,ho] using hwidth
    have hactual := actual_noOverflow q K 0 4 ha (by omega) ho
    simp only [Nat.sub_zero] at hactual
    rw [ho] at hactual
    change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0
      at hactual
    have himage : wordPrefix (nextColumns q K) 4 =
        wordPrefix (columnSum d L) 4 := by
      rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
        hcols 2 (by omega),hcols 3 (by omega)]
    rw [himage,hp] at hactual
    have hsafety : ∀ v, v ∈ [2,10,17,11] →
        1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      all_goals exact ⟨by decide,by decide,by decide⟩
    have hprefix := interior_nongrowing_unique [2,10,17,11]
      (wordPrefix q 4) [1,5,8,15] 0 0 hsafety
      (by decide) (by decide) hactual two_ten_nongrowing_witness
    exact False.elim (actual_one_five_eight_fifteen_impossible
      (t-1) K e (by omega) (by omega) he hprefix)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega

private theorem growing_eight_plus_nine_balance (p a z r : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (8+9*p) z = p)
    (hv : 17 = lowDigit a p + lowDigit (8+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 9+9*z ∧ SevenColumn.carry a p = z ∧ (z = 0 → p = 0) := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    refine ⟨by omega,by omega,?_⟩ <;>
    intro hzero <;> simp_all <;> omega

/-- The middle growing source retains all three coupled binary ports. -/
theorem two_ten_seventeen_eleven_growing_source
    (s : List Nat) (h : OverflowTail [10,17,11] s 11 1 1) :
    ∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
      (c2 = 0 → c1 = 0 ∧ c3 = 0) ∧
      s = [8+9*c1,9+9*c2,2+9*c3] := by
  obtain ⟨a1,z1,s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 8 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2,hzero⟩ := growing_eight_plus_nine_balance
    z1 a2 z2 r2 hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,_hlow3⟩ := growing_source_balance 9 2 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  have hcoupled : z2 = 0 → z1 = 0 ∧ z3 = 0 := by
    intro h
    refine ⟨hzero h,?_⟩
    rw [h] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  refine ⟨z1,z2,z3,by omega,by omega,by omega,hcoupled,?_⟩
  cases tail3
  rw [hs1,hs2,hs3,heq1,heq2,heq3]

/-- Extract the same supplied growing source; the unobserved suffix stays free. -/
theorem two_ten_seventeen_eleven_forward_source_shape
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,10,17,11]) :
    ∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
      (c2 = 0 → c1 = 0 ∧ c3 = 0) ∧
      wordPrefix q 4 = [11,8+9*c1,9+9*c2,2+9*c3] := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 2 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter2 : 2 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    exact houter
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter2
  have hzero : q 0 = 11 := by
    change 11 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [10,17,11] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨c1,c2,c3,hc1,hc2,hc3,hcoupled,hsource⟩ :=
    two_ten_seventeen_eleven_growing_source (segment q 1 3) htail
  refine ⟨c1,c2,c3,hc1,hc2,hc3,hcoupled,?_⟩
  change q 0 :: segment q 1 3 = [11,8+9*c1,9+9*c2,2+9*c3]
  rw [hzero,hsource]

/- The following private helper is an attributed verbatim reuse from
   Actual196BSecondNongrowingRootOneHighFourStepMode. It is not a new result. -/
private theorem forward_head_eleven_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hhead : nextColumns q K 0 = 11) :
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

/-- Growth is followed by nongrowth on the same two actual predecessor rows. -/
theorem actual_two_ten_seventeen_eleven_two_modes
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,10,17,11]) :
    ∃ g H, Canonical (orbit 196 (t-1)) g H ∧
      nextWidth (columnSum g H) H = L ∧
      (∀ i, i < L → nextColumns (columnSum g H) H i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum g H) H = 1 ∧
      (∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
        (c2 = 0 → c1 = 0 ∧ c3 = 0) ∧
        wordPrefix (columnSum g H) 4 = [11,8+9*c1,9+9*c2,2+9*c3]) ∧
      ∃ h N, Canonical (orbit 196 (t-2)) h N ∧
        nextWidth (columnSum h N) N = H ∧
        (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
        DecimalDigits.carry (columnSum h N) N = 0 := by
  obtain ⟨g,H,hg,hwidth,hcols,hgo⟩ :=
    actual_two_ten_seventeen_eleven_growing_predecessor t L d ht hL hd hp
  have hHeq : H+1 = L := by simpa [nextWidth,hgo] using hwidth
  have himage : wordPrefix (nextColumns (columnSum g H) H) 4 =
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  obtain ⟨c1,c2,c3,hc1,hc2,hc3,hcoupled,hshape⟩ :=
    two_ten_seventeen_eleven_forward_source_shape (columnSum g H) H
      (canonical_admissible _ _ _ hg) (by omega) hgo (himage.trans hp)
  have hhead := congrArg (fun w : List Nat => w.headD 0) hshape
  change columnSum g H 0 = 11 at hhead
  obtain ⟨h,N,hh,hhwidth,hhcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) H g (by omega) hg
  have hhhead : nextColumns (columnSum h N) N 0 = 11 :=
    (hhcols 0 (by omega)).trans hhead
  have hho := forward_head_eleven_nongrowing (columnSum h N) N
    (canonical_admissible _ _ _ hh) hhhead
  have hhtime : (t-1)-1 = t-2 := by omega
  exact ⟨g,H,hg,hwidth,hcols,hgo,⟨c1,c2,c3,hc1,hc2,hc3,hcoupled,hshape⟩,
    h,N,by simpa only [hhtime] using hh,hhwidth,hhcols,hho⟩

/-- Head five followed by one excludes a growing supplied predecessor. -/
theorem five_one_forward_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 2 ≤ K)
    (h0 : nextColumns q K 0 = 5) (h1 : nextColumns q K 1 = 1) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail [nextColumns q K 1] [q 1]
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter5 : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← h0]
      exact houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter5
    have hzero : q 0 = 14 := by
      change 14 = q 0 at heq
      exact heq.symm
    rw [h1,hzero] at htail
    obtain ⟨a,z1,r,_hs,_ha,hz1,hy1,hv1,_tail⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 5 1 1 a z1
      (by decide) hz1 hy1 hv1
    omega

private theorem five_one_nongrowing_witness :
    NoOverflow [5,1,16,4] [2,10,17,11] 0 0 := by
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) (NoOverflow.nil _ _)

/-- The c=0 nongrowing fifth-row branch has three more exact incoming modes. -/
theorem actual_low_fifth_zero_three_modes
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L)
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
        (∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
          (c2 = 0 → c1 = 0 ∧ c3 = 0) ∧
          wordPrefix (columnSum g H) 4 = [11,8+9*c1,9+9*c2,2+9*c3]) ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 0 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have himage : wordPrefix (nextColumns q K) 4 =
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  have hip := himage.trans hp
  have h0 := congrArg (fun w : List Nat => w.headD 0) hip
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hip
  change nextColumns q K 0 = 5 at h0
  change nextColumns q K 1 = 1 at h1
  have ho := five_one_forward_nongrowing q K ha (by omega) h0 h1
  have hactual := actual_noOverflow q K 0 4 ha (by omega) ho
  simp only [Nat.sub_zero] at hactual
  rw [ho] at hactual
  change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0
    at hactual
  rw [hip] at hactual
  have hsafety : ∀ v, v ∈ [5,1,16,4] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide,by decide,by decide⟩
  have hsource := interior_nongrowing_unique [5,1,16,4]
    (wordPrefix q 4) [2,10,17,11] 0 0 hsafety
    (by decide) (by decide) hactual five_one_nongrowing_witness
  obtain ⟨g,H,hg,hgwidth,hgcols,hgo,hshape,h,N,hh,hhwidth,hhcols,hho⟩ :=
    actual_two_ten_seventeen_eleven_two_modes (t-1) K e
      (by omega) hK he hsource
  have hgtime : (t-1)-1 = t-2 := by omega
  have hhtime : (t-1)-2 = t-3 := by omega
  exact ⟨e,K,he,hwidth,hcols,ho,hsource,
    g,H,by simpa only [hgtime] using hg,hgwidth,hgcols,hgo,hshape,
    h,N,by simpa only [hhtime] using hh,hhwidth,hhcols,hho⟩

#print axioms one_five_eight_fifteen_impossible
#print axioms actual_one_five_eight_fifteen_impossible
#print axioms actual_two_ten_seventeen_eleven_growing_predecessor
#print axioms two_ten_seventeen_eleven_growing_source
#print axioms two_ten_seventeen_eleven_forward_source_shape
#print axioms actual_two_ten_seventeen_eleven_two_modes
#print axioms five_one_forward_nongrowing
#print axioms actual_low_fifth_zero_three_modes

end Actual196BSecondNongrowingRootOneLowFifthContinuation
