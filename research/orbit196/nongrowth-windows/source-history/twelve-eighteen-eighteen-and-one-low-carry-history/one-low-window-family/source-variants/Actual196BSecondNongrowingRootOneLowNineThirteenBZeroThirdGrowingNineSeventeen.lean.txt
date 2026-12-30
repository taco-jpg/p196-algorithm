import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext

/-!
Extend the SAME actual growing-source row [9,17,4+v+9*p,x] from ThirdGrowingNext.
Both incoming modes are retained.  A growing predecessor forces p=1,c=0 and
x=9+v+w.  In either mode, that new actual row has a nongrowing predecessor.
The terminal zero/nine cases in the nongrowing scalar remain explicit.
This is a source candidate; independent review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- The following five private structural utilities are exact attributed copies
   from the directly imported ThirdGrowingNext, source ab197eb6. -/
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

/-- The two source-nine boundary cases are separate from the ordinary formula. -/
def LowOneBoundary (x y a z : Nat) : Prop :=
  (a = 9 ∧ z = 1 ∧ y = 1 ∧ x = 0) ∨
  (a = 9 ∧ z = 0 ∧ y = 0 ∧ x = 9) ∨
  (1 ≤ x ∧ a = 10*y+(x-1)/2 ∧ z = (x-1)%2 ∧
    SevenColumn.carry a 1 = y)

theorem nongrowing_low_one_boundary (x y a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = y)
    (hv : x = lowDigit a 1 + lowDigit a z) :
    LowOneBoundary x y a z := by
  have hmod1 := Nat.mod_add_div (a+1) 10
  have hmodz := Nat.mod_add_div (a+z) 10
  by_cases heq : a = 9
  · subst a
    have hz' : z = 0 ∨ z = 1 := by omega
    rcases hz' with rfl | rfl
    · apply Or.inr
      apply Or.inl
      refine ⟨rfl,rfl,?_,?_⟩ <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
    · apply Or.inl
      refine ⟨rfl,rfl,?_,?_⟩ <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · apply Or.inr
    apply Or.inr
    by_cases hsmall : a < 9
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    · have hlarge : 10 ≤ a := by omega
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem nine_nongrowing_head (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    a = 4 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  have hmod0 := Nat.mod_add_div a 10
  have hmodz := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

/-- The final reverse port and both exceptional source-nine cases are retained. -/
def NineSeventeenNongrowingSources (v p x : Nat) (s : List Nat) : Prop :=
  ∃ a z, a < 19 ∧ z < 2 ∧
    SevenColumn.carry a z = (3+v+9*p)%2 ∧
    x = lowDigit a 1 + lowDigit a z ∧
    LowOneBoundary x ((3+v+9*p)%2) a z ∧
    s = [4,18,10+(3+v+9*p)/2,a]

/-- Necessary growing sources, with every new carry bit retained. -/
def NineSeventeenGrowingSources
    (v w c p x : Nat) (s : List Nat) : Prop :=
  p = 1 ∧ c = 0 ∧ x = 9+v+w ∧
    ∃ a b z, a < 2 ∧ b < 2 ∧ z < 2 ∧
      s = [18,8+9*a,5+v+9*b,4+w+9*z]

theorem nine_seventeen_nongrowing_source
    (v p x : Nat) (hv : v ≤ 1) (hp : p < 2) (s : List Nat)
    (h : NoOverflow [9,17,4+v+9*p,x] s 0 0) :
    NineSeventeenNongrowingSources v p x s := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nine_nongrowing_head a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 17 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 18 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (4+v+9*p) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have hsub : 4+v+9*p-1 = 3+v+9*p := by omega
  have heq2' : a2 = 10+(3+v+9*p)/2 := by
    change a2 = 10+(4+v+9*p-1)/2 at heq2
    simpa only [hsub] using heq2
  have hport2' : z2 = (3+v+9*p)%2 := by
    simpa only [hsub] using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hlast := nongrowing_low_one_boundary x ((3+v+9*p)%2) a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,z3,ha3,hz3,hy3,hv3,hlast,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0,heq1',heq2']

theorem nine_seventeen_growing_source
    (v w c p x : Nat) (hv : v ≤ 1) (hw : w ≤ 1) (hp : p < 2)
    (hfinal : NextGrowingFourth v w c p x) (s : List Nat)
    (h : OverflowTail [17,4+v+9*p,x] s 18 1 1) :
    p = 1 ∧ c = 0 ∧ x = 9+v+w ∧
      ∃ a b z, a < 2 ∧ b < 2 ∧ z < 2 ∧
        s = [8+9*a,5+v+9*b,4+w+9*z] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 9 8 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hbound2 := growing_output_bounds 8 z1 (4+v+9*p) a2 z2 hz1 hz2 hy2 hv2
  have hpone : p = 1 := by omega
  have hv2' : 8+(5+v) = lowDigit a2 z1 + lowDigit (8+9*z1) z2 := by
    rw [hpone] at hv2
    omega
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 8 (5+v) z1 a2 z2 r2
    (by omega) (by omega) hz1 ha2 hz2 hr2 hy2 hv2' hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hbound3 := growing_output_bounds (5+v) z2 x a3 z3 hz2 hz3 hy3 hv3
  have hcx : c = 0 ∧ x = 9+v+w := by
    rcases hfinal with hN | hG
    · obtain ⟨hc0,hx,_hexception⟩ := hN
      rcases hx with hx | hx
      · omega
      · exact ⟨hc0,by omega⟩
    · obtain ⟨_hc1,_hsum,hx,hxport,_hsumone⟩ := hG
      rcases hx with hx | hx
      · have hpzero := hxport hx
        omega
      · omega
  have hv3' : (5+v)+(4+w) =
      lowDigit a3 z2 + lowDigit (5+v+9*z2) z3 := by
    rw [hcx.2] at hv3
    omega
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,_hlow3⟩ := growing_source_balance (5+v) (4+w) z2 a3 z3 r3
    (by omega) (by omega) hz2 ha3 hz3 hr3 hy3 hv3' hrev3
  cases tail3
  refine ⟨hpone,hcx.1,hcx.2,z1,z2,z3,hz1,hz2,hz3,?_⟩
  rw [hs1,hs2,hs3,heq1,heq2,heq3]

theorem nine_seventeen_growing_forward_source
    (v w c p x : Nat) (hv : v ≤ 1) (hw : w ≤ 1) (hp : p < 2)
    (hfinal : NextGrowingFourth v w c p x)
    (q : Nat → Nat) (K : Nat)
    (hA : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hip : wordPrefix (nextColumns q K) 4 = [9,17,4+v+9*p,x]) :
    NineSeventeenGrowingSources v w c p x (wordPrefix q 4) := by
  have htail := actual_overflowTail q K 1 3 hA (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 9 at hhead
  have hemit := folded_emission_overflow q K 0 hA.1 ho
  have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter9 : 9 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [hhead] using houter
  have hq0 : q 0 < 19 := by
    have hh := hA.2.2.1 0 hA.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter9
  have hzero : q 0 = 18 := by
    change 18 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 3 = [17,4+v+9*p,x] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [17,4+v+9*p,x] (segment q 1 3) 18 1 1 at htail
  obtain ⟨hpone,hczero,hxeq,a,b,z,ha,hb,hz,hsource⟩ :=
    nine_seventeen_growing_source v w c p x hv hw hp hfinal _ htail
  refine ⟨hpone,hczero,hxeq,a,b,z,ha,hb,hz,?_⟩
  change q 0 :: segment q 1 3 = [18,8+9*a,5+v+9*b,4+w+9*z]
  rw [hzero,hsource]

/-- The unequal middle coefficients exclude width four. -/
theorem nine_seventeen_width (v p x L : Nat) (q : Nat → Nat)
    (hv : v ≤ 1) (hp : p < 2) (hL : 4 ≤ L)
    (hA : Admissible L q)
    (hprefix : wordPrefix q 4 = [9,17,4+v+9*p,x]) :
    5 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 1 = 17 at h1
  change q 2 = 4+v+9*p at h2
  have hne : L ≠ 4 := by
    intro hfour
    have hsym := hA.2.2.2.1 1 (by omega)
    have hsym' : q 1 = q 2 := by simpa only [hfour] using hsym
    rw [h1,h2] at hsym'
    omega
  omega

/-- Both mode alternatives concern the same actual predecessor. -/
def NineSeventeenNextHistory (v w c p x t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 4 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      NineSeventeenNongrowingSources v p x (wordPrefix (columnSum e K) 4)) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      NineSeventeenGrowingSources v w c p x (wordPrefix (columnSum e K) 4)))

theorem actual_nine_seventeen_next_history
    (v w c p x t L : Nat) (d : Nat → Nat)
    (hv : v ≤ 1) (hw : w ≤ 1) (hp : p < 2)
    (hfinal : NextGrowingFourth v w c p x)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 4 = [9,17,4+v+9*p,x]) :
    NineSeventeenNextHistory v w c p x t L d := by
  have hLfive := nine_seventeen_width v p x L (columnSum d L)
    hv hp hL (canonical_admissible _ _ _ hd) hprefix
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hA : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hprefix
  refine ⟨e,K,he,hK,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_four q K [9,17,4+v+9*p,x] hA hK ho hip
    exact Or.inl ⟨ho,hKeq,nine_seventeen_nongrowing_source v p x hv hp _ hno⟩
  · have hbound := DecimalDigits.carry_bounded q K hA.2.2.1 K (Nat.le_refl K)
    have hgo : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,hgo] using hwidth
    exact Or.inr ⟨hgo,hKeq,
      nine_seventeen_growing_forward_source v w c p x hv hw hp hfinal q K hA hK hgo hip⟩

private theorem four_eighteen_forward_nongrowing
    (q : Nat → Nat) (K : Nat) (hA : Admissible K q) (hK : 2 ≤ K)
    (hhead : nextColumns q K 0 = 4)
    (hsecond : nextColumns q K 1 = 18) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hbound := DecimalDigits.carry_bounded q K hA.2.2.1 K (Nat.le_refl K)
    have hgo : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 1 hA (by decide) (by omega) hgo
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,hgo] at htail
    change OverflowTail (segment (nextColumns q K) 1 1) (segment q 1 1)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hemit := folded_emission_overflow q K 0 hA.1 hgo
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hgo,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter4 : 4 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [hhead] using houter
    have hq0 : q 0 < 19 := by
      have hh := hA.2.2.1 0 hA.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter4
    have hzero : q 0 = 13 := by
      change 13 = q 0 at heq
      exact heq.symm
    have hrest : segment (nextColumns q K) 1 1 = [18] := by
      change [nextColumns q K 1] = [18]
      rw [hsecond]
    rw [hrest,hzero] at htail
    change OverflowTail [18] (segment q 1 1) 13 1 1 at htail
    obtain ⟨a,z,_s,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons htail
    have hb := growing_output_bounds 4 1 18 a z (by decide) hz hy hv
    omega

/-- After either incoming mode, one more SAME actual predecessor is nongrowing. -/
def NineSeventeenTwoStepHistory (v w c p x t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 4 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      NineSeventeenNongrowingSources v p x (wordPrefix (columnSum e K) 4)) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      NineSeventeenGrowingSources v w c p x (wordPrefix (columnSum e K) 4))) ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0

theorem actual_nine_seventeen_two_step_history
    (v w c p x t L : Nat) (d : Nat → Nat)
    (hv : v ≤ 1) (hw : w ≤ 1) (hp : p < 2)
    (hfinal : NextGrowingFourth v w c p x)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 4 = [9,17,4+v+9*p,x]) :
    NineSeventeenTwoStepHistory v w c p x t L d := by
  obtain ⟨e,K,he,hK,hwidth,hcols,hchoice⟩ :=
    actual_nine_seventeen_next_history v w c p x t L d
      hv hw hp hfinal (by omega) hL hd hprefix
  obtain ⟨f,H,hf,hfwidth,hfcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) K e (by omega) he
  let q := columnSum f H
  have hA : Admissible H q := canonical_admissible _ _ _ hf
  change nextWidth q H = K at hfwidth
  have hmax : nextWidth q H ≤ H+1 := by
    unfold nextWidth
    split <;> omega
  have hH : 2 ≤ H := by omega
  have hfo : DecimalDigits.carry q H = 0 := by
    rcases hchoice with hN | hG
    · obtain ⟨_heo,_hKeq,a,z,_ha,_hz,_hy,_hv,_hboundary,hsource⟩ := hN
      have hip := (image_four q H K e hK hfcols).trans hsource
      have hhead := congrArg (fun s : List Nat => s.headD 0) hip
      have hsecond := congrArg (fun s : List Nat => s.getD 1 0) hip
      change nextColumns q H 0 = 4 at hhead
      change nextColumns q H 1 = 18 at hsecond
      exact four_eighteen_forward_nongrowing q H hA hH hhead hsecond
    · obtain ⟨_heo,_hKeq,_hpone,_hczero,_hxeq,
        a,b,z,_ha,_hb,_hz,hsource⟩ := hG
      have hip := (image_four q H K e hK hfcols).trans hsource
      have hhead := congrArg (fun s : List Nat => s.headD 0) hip
      change nextColumns q H 0 = 18 at hhead
      exact forward_head_gt_ten_nongrowing q H hA (by omega)
  have hHeq : H = K := by simpa [nextWidth,hfo] using hfwidth
  have htime : (t-1)-1 = t-2 := by omega
  exact ⟨e,K,he,hK,hwidth,hcols,hchoice,
    f,H,by simpa only [htime] using hf,hHeq,hfwidth,hfcols,hfo⟩

/-- The old U history, with the SAME growing-source witness refined. -/
def NextPredecessorNineSeventeenHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧
      ∃ p x, p < 2 ∧
        wordPrefix (columnSum e K) 4 = [9,17,4+v+9*p,x] ∧
        NextGrowingFourth v w c p x ∧
        NineSeventeenTwoStepHistory v w c p x (t-1) K e))

/-- Refine the growing alternative on the already selected actual predecessor. -/
theorem refine_next_predecessor_nine_seventeen_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hc : c < 2) (hv : v ≤ 1) (hw : w ≤ 1)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c])
    (history : NextPredecessorHistory a b c v w t L d) :
    NextPredecessorNineSeventeenHistory a b c v w t L d := by
  have hLfive := ten_seven_plus_width a b c v w L (columnSum d L)
    hc hv hw hL (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨hgo,hKeq,hAzero,hBone,p,x,hpbound,hsource,hlast⟩ := hG
    have hK : 4 ≤ K := by omega
    have hnext := actual_nine_seventeen_two_step_history v w c p x (t-1) K e
      hv hw hpbound hlast (by omega) hK he hsource
    exact Or.inr ⟨hgo,hKeq,hAzero,hBone,p,x,hpbound,hsource,hlast,hnext⟩

/-- The complete inherited zero-port history remains visible. -/
def ZeroPortThirdGrowingNineSeventeenHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0 ∧
              wordPrefix (columnSum h N) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
              r+w ≤ 1+v ∧
              ∃ i P, Canonical (orbit 196 (t-5)) i P ∧ P = N ∧
                nextWidth (columnSum i P) P = N ∧
                (∀ a, a < N → nextColumns (columnSum i P) P a = columnSum h N a) ∧
                DecimalDigits.carry (columnSum i P) P = 0 ∧
                wordPrefix (columnSum i P) 4 =
                  [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] ∧
                ∃ j Q, Canonical (orbit 196 (t-6)) j Q ∧ Q = P ∧
                  nextWidth (columnSum j Q) Q = P ∧
                  (∀ a, a < P → nextColumns (columnSum j Q) Q a = columnSum i P a) ∧
                  DecimalDigits.carry (columnSum j Q) Q = 0 ∧
                  wordPrefix (columnSum j Q) 4 = [1,8,10+v,7+3*v+w] ∧
                  ∃ l R, Canonical (orbit 196 (t-7)) l R ∧ R+1 = Q ∧
                    nextWidth (columnSum l R) R = Q ∧
                    (∀ a, a < Q → nextColumns (columnSum l R) R a = columnSum j Q a) ∧
                    DecimalDigits.carry (columnSum l R) R = 1 ∧
                    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
                      wordPrefix (columnSum l R) 4 =
                        [10,7+9*a,3+v+9*b,4+2*v+w+9*c] ∧
                      NextPredecessorNineSeventeenHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Preserve the complete history and refine only its retained growing-source row. -/
theorem refine_third_growing_nine_seventeen_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 10 ≤ t) (hL : 6 ≤ L)
    (history : ZeroPortThirdGrowingNextHistory t L d r z) :
    ZeroPortThirdGrowingNineSeventeenHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩ := hG
    have hR : 4 ≤ R := by omega
    have hrefined := refine_next_predecessor_nine_seventeen_history
      a b c v w (t-7) R l hc (by omega) (by omega)
      (by omega) hR hl hU hnext
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hrefined⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_nine_seventeen_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 10 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortThirdGrowingNineSeventeenHistory t L d r z := by
  apply refine_third_growing_nine_seventeen_history t L d r z ht hL
  exact actual_zero_ports_third_growing_next_history t L d r z
    (by omega) hL hr hz hd hp

/-- The original b-zero alternative and its four initial rows remain unchanged. -/
theorem actual_nine_thirteen_bzero_third_growing_nine_seventeen_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 7 ≤ L)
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
                ZeroPortThirdGrowingNineSeventeenHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_next_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_nine_seventeen_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms nongrowing_low_one_boundary
#print axioms nine_seventeen_nongrowing_source
#print axioms nine_seventeen_growing_source
#print axioms nine_seventeen_growing_forward_source
#print axioms nine_seventeen_width
#print axioms actual_nine_seventeen_next_history
#print axioms actual_nine_seventeen_two_step_history
#print axioms refine_next_predecessor_nine_seventeen_history
#print axioms refine_third_growing_nine_seventeen_history
#print axioms actual_zero_ports_third_growing_nine_seventeen_history
#print axioms actual_nine_thirteen_bzero_third_growing_nine_seventeen_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen
