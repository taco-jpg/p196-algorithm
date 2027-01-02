import P196.Actual196BSecondNongrowingRootOneThreeStepMode

/-!
The low branch has four forced genuine incoming modes: zero, zero, zero, one.
The boundary coefficient zero is handled by scalar carry equations; no inverse
enumeration is used. Both binary values of b4 and arbitrary later coefficients
remain allowed. Independent review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowFourStepMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneThreeStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The zero boundary emission retains a unique incoming source at ports zero,one. -/
theorem low_return_nongrowing_source (b : Nat) (s : List Nat)
    (hb : b ≤ 1) (h : NoOverflow [2,8,12,5,3*b] s 0 0) :
    s = [1,4,6,2,10+b] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 4 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 6 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 5 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 2 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have heq4 : a4 = 10+b := by
    have hbit : b = 0 ∨ b = 1 := by omega
    rcases hbit with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4]

/-- A positive-time actual row with head one has a growing genuine predecessor. -/
theorem actual_head_one_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 2 ≤ L)
    (hd : Canonical (orbit 196 t) d L) (hhead : columnSum d L 0 = 1) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have ha := canonical_admissible _ _ _ he
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 1 ≤ K := by omega
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry (columnSum e K) K = 0
  · have hno := actual_noOverflow (columnSum e K) K 0 1 ha (by omega) ho
    simp only [Nat.sub_zero,DecimalDigits.carry,ho] at hno
    change NoOverflow [nextColumns (columnSum e K) K 0] [columnSum e K 0] 0 0
      at hno
    rw [hcols 0 (by omega),hhead] at hno
    have hpositive := ha.2.1
    cases hno with
    | cons _ha _hz hy hv _tail =>
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
        omega
  · have hc := DecimalDigits.carry_bounded (columnSum e K) K ha.2.2.1 K
      (Nat.le_refl K)
    omega

/-- Two actual predecessor rows and all their forward links are retained. -/
theorem actual_low_return_two_predecessors
    (t L b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 6 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,12,5,3*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [1,4,6,2,10+b] ∧
      ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
        nextWidth (columnSum f J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f J) J = 1 := by
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_two_eight_twelve_five_nongrowing_predecessor t L (3*b) d
      (by omega) hL (by omega) hd hp
  have ha := canonical_admissible _ _ _ he
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hK : 5 ≤ K := by omega
  have hno := actual_noOverflow (columnSum e K) K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero,DecimalDigits.carry,ho] at hno
  change NoOverflow (wordPrefix (nextColumns (columnSum e K) K) 5)
    (wordPrefix (columnSum e K) 5) 0 0 at hno
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  rw [himage,hp] at hno
  have hprefix := low_return_nongrowing_source b _ hb hno
  have hhead := congrArg (fun w : List Nat => w.headD 0) hprefix
  change columnSum e K 0 = 1 at hhead
  obtain ⟨f,J,hf,hfwidth,hfcols,hfo⟩ :=
    actual_head_one_growing_predecessor (t-1) K e
      (by omega) (by omega) he hhead
  have htime : (t-1)-1 = t-2 := by omega
  exact ⟨e,K,he,hwidth,hcols,ho,hprefix,f,J,
    by simpa only [htime] using hf,hfwidth,hfcols,hfo⟩

private theorem four_low_growing_tail_impossible
    (s : List Nat) (h : OverflowTail [14,10,2] s 18 1 1) : False := by
  obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 9 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 5 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 5 z2 2 a3 z3 hz2 hz3 hy3 hv3
  omega

/-- These four emitted coefficients force the mode of the supplied SAME source. -/
theorem low_four_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [9,14,10,2]) :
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
    change nextColumns q K 0 = 9 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter9 : 9 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      exact houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter9
    have hzero : q 0 = 18 := by
      change 18 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [14,10,2] at hrest
    rw [hrest,hzero] at htail
    exact False.elim (four_low_growing_tail_impossible _ htail)

/-- The complete low-branch transport keeps four actual rows and forces 0,0,0,1. -/
theorem actual_low_family_four_step_modes
    (t L b : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 7 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,14,10,2,4+9*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
        nextWidth (columnSum f J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f J) J = 0 ∧
        wordPrefix (columnSum f J) 5 = [2,8,12,5,3*b] ∧
        ∃ g H, Canonical (orbit 196 (t-3)) g H ∧
          nextWidth (columnSum g H) H = J ∧
          (∀ i, i < J → nextColumns (columnSum g H) H i = columnSum f J i) ∧
          DecimalDigits.carry (columnSum g H) H = 0 ∧
          wordPrefix (columnSum g H) 5 = [1,4,6,2,10+b] ∧
          ∃ h N, Canonical (orbit 196 (t-4)) h N ∧
            nextWidth (columnSum h N) N = H ∧
            (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
            DecimalDigits.carry (columnSum h N) N = 1 := by
  have hp0 : wordPrefix (columnSum d L) 5 = [9,14,10,2+9*0,4+9*b] := by
    simpa using hp
  obtain ⟨e,K,he,hwidth,hcols,hmode⟩ :=
    actual_family_two_step_transport t L 0 b d
      (by omega) (by omega) (by decide) hb hd hp0
  have ha := canonical_admissible _ _ _ he
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hshort := congrArg (fun w : List Nat =>
    [w.headD 0,w.tail.headD 0,w.tail.tail.headD 0,w.tail.tail.tail.headD 0]) hp
  change wordPrefix (columnSum d L) 4 = [9,14,10,2] at hshort
  have himage : wordPrefix (nextColumns (columnSum e K) K) 4 =
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  have ho0 := low_four_forward_nongrowing (columnSum e K) K ha hK
    (himage.trans hshort)
  rcases hmode with hgrow | ⟨ho,f,J,hf,hfwidth,hfcols,hfo,hB⟩
  · omega
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hJeq : J = K := by simpa [nextWidth,hfo] using hfwidth
    have hB0 : wordPrefix (columnSum f J) 5 = [2,8,12,5,3*b] := by
      simpa using hB
    obtain ⟨g,H,hg,hgwidth,hgcols,hgo,hgprefix,h,N,hh,hhwidth,hhcols,hho⟩ :=
      actual_low_return_two_predecessors (t-2) J b f
        (by omega) (by omega) hb hf hB0
    have hgtime : (t-2)-1 = t-3 := by omega
    have hhtime : (t-2)-2 = t-4 := by omega
    exact ⟨e,K,he,hwidth,hcols,ho,f,J,hf,hfwidth,hfcols,hfo,hB0,
      g,H,by simpa only [hgtime] using hg,hgwidth,hgcols,hgo,hgprefix,
      h,N,by simpa only [hhtime] using hh,hhwidth,hhcols,hho⟩

#print axioms low_return_nongrowing_source
#print axioms actual_head_one_growing_predecessor
#print axioms actual_low_return_two_predecessors
#print axioms low_four_forward_nongrowing
#print axioms actual_low_family_four_step_modes

end Actual196BSecondNongrowingRootOneLowFourStepMode
