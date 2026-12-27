import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext

/-!
Extend only the nongrowing alternative of ThirdGrowingNext.
The same actual predecessor is retained in both of its incoming modes.
The growing alternative forces a = b = 1 and retains both boundary nines,
with their different terminal reverse carries. The nongrowing alternative
has an explicit source and excludes the all-one parameter combination.
All unrelated history alternatives and all later coefficients remain.
This is a source candidate; independent review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- These five private utilities are exact attributed copies from the directly
   imported ThirdGrowingNext, source ab197eb6. -/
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

private theorem parameter_bounds
    (a b c v w : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) :
    1 ≤ 10*(1-a)+(3+v+9*b)/2 ∧
    10*(1-a)+(3+v+9*b)/2 ≤ 17 ∧
    10*(1-a)+(3+v+9*b)/2 ≠ 9 ∧
    1 ≤ 10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 ∧
    10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 ≤ 18 ∧
    10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 ≠ 9 ∧
    10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 ≠ 5 ∧
    ((10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 = 18) ↔
      a = 1 ∧ b = 1 ∧ c = 1 ∧ v = 1 ∧ w = 1) ∧
    10*(1-a)+(10*(1-a)+(3+v+9*b)/2-1)/2 = 15*(1-a)+2*b := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hv' : v = 0 ∨ v = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> rcases hv' with rfl | rfl <;>
    rcases hw' with rfl | rfl
  all_goals decide

private theorem eighteen_zero_one_impossible (x z : Nat)
    (hx : x < 19) (hz : z < 2)
    (hy : SevenColumn.carry x z = 1)
    (hout : 18 = lowDigit x 0 + lowDigit x z) : False := by
  have hmod0 := Nat.mod_add_div x 10
  have hmodz := Nat.mod_add_div (x+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

/-- Both terminal nines retain their distinct reverse carry, rather than being merged. -/
def BranchGrowingFourth (v w c p x z r : Nat) : Prop :=
  z < 2 ∧ r < 2 ∧ SevenColumn.carry x r = z ∧
    ((c = 0 ∧ x = 9 ∧ p = 1-v ∧ z = v ∧ r = v) ∨
     (c = 1 ∧ v = 0 ∧ x = 3+w+9*z ∧ SevenColumn.carry x p = z))

/-- The new source keeps its two inner ports and its terminal reverse carry. -/
def BranchGrowingSources (v w c : Nat) (s : List Nat) : Prop :=
  ∃ p q x z r, p < 2 ∧ q < 2 ∧ x < 19 ∧
    s = [14,3+9*p,3+9*q,x] ∧ BranchGrowingFourth v w c q x z r

private theorem growing_last_boundary (v w c p x z r : Nat)
    (hv : v ≤ 1) (hw : w ≤ 1) (hc : c < 2) (hp : p < 2)
    (hx : x < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (3+9*p) z = p)
    (hout : 10*((12+v)%2)+(4+2*v+w+9*c)/2 =
      lowDigit x p + lowDigit (3+9*p) z)
    (hreverse : SevenColumn.carry x r = z) :
    BranchGrowingFourth v w c p x z r := by
  have hmodp := Nat.mod_add_div (x+p) 10
  have hmodr := Nat.mod_add_div (x+r) 10
  have hv' : v = 0 ∨ v = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl
  all_goals
    simp only [BranchGrowingFourth,SevenColumn.carry,SevenColumn.lowDigit] at *
    omega

/-- Nongrowing emission fixes every listed coefficient and excludes the sole output-eighteen case. -/
theorem five_three_plus_nongrowing_source
    (a b c v w : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (s : List Nat)
    (h : NoOverflow
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] s 0 0) :
    a+b+c+v+w ≤ 4 ∧
    s = [2,11+3*a,15*(1-a)+2*b,
      10*((10*(1-a)+(3+v+9*b)/2-1)%2)+
        (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2-(1-a))/2] := by
  obtain ⟨hBpos,hBbound,hBnine,hDpos,hDbound,hDnine,_hDfive,hDeighteen,hBsource⟩ :=
    parameter_bounds a b c v w ha hb hc hv hw
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (3+5*a) a1 0 1 z1
      (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have ha' : a = 0 ∨ a = 1 := by omega
  have heq1' : a1 = 11+3*a := by
    rcases ha' with rfl | rfl <;> simpa using heq1
  have hport1' : z1 = 1-a := by
    rcases ha' with rfl | rfl <;> simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (10*(1-a)+(3+v+9*b)/2) a2 1 (1-a) z2
      hBpos hBbound hBnine ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 15*(1-a)+2*b := heq2.trans hBsource
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hDseventeen :
      10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 ≤ 17 := by
    by_cases h18 : 10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 = 18
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hDeighteen.mp h18
      change SevenColumn.carry a3 z3 = 1 at hy3
      change 18 = lowDigit a3 0 + lowDigit a3 z3 at hv3
      exact False.elim (eighteen_zero_one_impossible a3 z3 ha3 hz3 hy3 hv3)
    · omega
  have hsum : a+b+c+v+w ≤ 4 := by
    by_cases hall : a = 1 ∧ b = 1 ∧ c = 1 ∧ v = 1 ∧ w = 1
    · have h18 := hDeighteen.mpr hall
      omega
    · omega
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique
      (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2)
      a3 (1-a) ((10*(1-a)+(3+v+9*b)/2-1)%2) z3
      hDpos hDseventeen hDnine ha3 (by omega) hz3 hy3 hv3
  cases tail3
  refine ⟨hsum,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3]

/-- The apparent one-unit deficit in the third output is excluded by the following output. -/
theorem five_three_plus_growing_source
    (a b c v w : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (s : List Nat)
    (h : OverflowTail
      [3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] s 14 1 1) :
    a = 1 ∧ b = 1 ∧
      ∃ p q x z r, p < 2 ∧ q < 2 ∧ x < 19 ∧
        s = [3+9*p,3+9*q,x] ∧ BranchGrowingFourth v w c q x z r := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  have hbound1 := growing_output_bounds 5 1 (3+5*a) a1 z1
    (by decide) hz1 hy1 hv1
  have hAone : a = 1 := by omega
  subst a
  have hout1 : 5+3 = lowDigit a1 1 + lowDigit 14 z1 := hv1
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hout1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hbound2 := growing_output_bounds 3 z1 ((3+v+9*b)/2) a2 z2
    hz1 hz2 hy2 hv2
  have hBone : b = 1 := by
    by_cases hbzero : b = 0
    · have hvone : v = 1 := by
        rw [hbzero] at hbound2
        omega
      have hout2 : 3-1 = lowDigit a2 z1 + lowDigit (3+9*z1) z2 := by
        simpa only [hbzero,hvone] using hv2
      obtain ⟨_hport1,hport2,heq2,hlow2⟩ :=
        growing_minus_one_balance 3 z1 a2 z2 (by decide)
          hz1 ha2 hz2 hy2 hout2
      rw [hlow2,heq2,hport2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,_hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hport3 : z3 = 0 := by
        simp only [SevenColumn.carry] at hy3
        omega
      rw [hport3] at hv3
      have hlower : 9 ≤ 10*((3+v+9*b)%2)+(4+2*v+w+9*c)/2 := by
        change 10*((3+v+9*b)%2)+(4+2*v+w+9*c)/2 =
          lowDigit a3 1 + 9 at hv3
        omega
      rw [hbzero,hvone] at hlower
      omega
    · omega
  subst b
  have hout2 : 3+3 = lowDigit a2 z1 + lowDigit (3+9*z1) z2 := by
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl <;> simpa using hv2
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 3 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hout2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hout3 : 10*((12+v)%2)+(4+2*v+w+9*c)/2 =
      lowDigit a3 z2 + lowDigit (3+9*z2) z3 := by
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hv3
  have hlast := growing_last_boundary v w c z2 a3 z3 r3
    hv hw hc hz2 ha3 hz3 hr3 hy3 hout3 hrev3
  cases tail3
  refine ⟨rfl,rfl,z1,z2,a3,z3,r3,hz1,hz2,ha3,?_,hlast⟩
  rw [hs1,hs2,hs3,heq1,heq2]

/-- The complete growing forward source keeps the same supplied admissible row. -/
theorem five_three_plus_growing_forward_source
    (a b c v w : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (q : Nat → Nat) (K : Nat)
    (hA : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    a = 1 ∧ b = 1 ∧ BranchGrowingSources v w c (wordPrefix q 4) := by
  have htail := actual_overflowTail q K 1 3 hA (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 5 at hhead
  have hemit := folded_emission_overflow q K 0 hA.1 ho
  have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := hA.2.2.1 0 hA.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 14 := by
    change 14 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 =
    [3+5*a,10*(1-a)+(3+v+9*b)/2,
      10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail
    [3+5*a,10*(1-a)+(3+v+9*b)/2,
      10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]
    (segment q 1 3) 14 1 1 at htail
  obtain ⟨hAone,hBone,p,r,x,z,u,hpbound,hrbound,hx,hsource,hlast⟩ :=
    five_three_plus_growing_source a b c v w ha hb hc hv hw _ htail
  refine ⟨hAone,hBone,p,r,x,z,u,hpbound,hrbound,hx,?_,hlast⟩
  change q 0 :: segment q 1 3 = [14,3+9*p,3+9*r,x]
  rw [hzero,hsource]

/-- The all-one specialization has no compatible positive predecessor in either mode. -/
theorem five_eight_six_eighteen_impossible
    (s : List Nat) (h : LongCompatible [5,8,6,18] s) : False := by
  cases h with
  | noOverflow _hpositive hno =>
      obtain ⟨hsum,_hsource⟩ := five_three_plus_nongrowing_source
        1 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ hno
      omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [8,6,18] _ 14 1 1 at tail0
      obtain ⟨_haone,_hbone,_p,q,x,z,r,_hp,_hq,_hx,_hsource,hlast⟩ :=
        five_three_plus_growing_source
          1 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ tail0
      rcases hlast with ⟨_hz,_hr,_hreverse,hcase⟩
      rcases hcase with hzero | hone
      · omega
      · omega

/-- Reflection excludes width four for every member of the nongrowing-source family. -/
theorem five_three_plus_width
    (a b c v w L : Nat) (q : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (hL : 4 ≤ L)
    (hA : Admissible L q)
    (hp : wordPrefix q 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    5 ≤ L := by
  obtain ⟨_hBpos,_hBbound,_hBnine,_hDpos,_hDbound,_hDnine,hDfive,_hD18,_hBsource⟩ :=
    parameter_bounds a b c v w ha hb hc hv hw
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 5 at h0
  change q 3 = 10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2 at h3
  have hne : L ≠ 4 := by
    intro hfour
    have hsym := hA.2.2.2.1 0 (by omega)
    have hsym' : q 0 = q 3 := by simpa only [hfour] using hsym
    rw [h0,h3] at hsym'
    omega
  omega

/-- The same additional actual row, with exact width and every forward column. -/
def NongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      a+b+c+v+w ≤ 4 ∧
      wordPrefix (columnSum e K) 4 =
        [2,11+3*a,15*(1-a)+2*b,
          10*((10*(1-a)+(3+v+9*b)/2-1)%2)+
            (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2-(1-a))/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 1 ∧ b = 1 ∧ BranchGrowingSources v w c (wordPrefix (columnSum e K) 4)))

/-- Every actual member has precisely the retained necessary mode alternatives. -/
theorem actual_five_three_plus_next_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    NongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hA : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_four q K
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] hA hK ho hip
    obtain ⟨hsum,hsource⟩ := five_three_plus_nongrowing_source a b c v w
      ha hb hc hv hw _ hno
    exact Or.inl ⟨ho,hKeq,hsum,hsource⟩
  · have hbound := DecimalDigits.carry_bounded q K hA.2.2.1 K (Nat.le_refl K)
    have hgo : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,hgo] using hwidth
    obtain ⟨hAone,hBone,hsource⟩ := five_three_plus_growing_forward_source
      a b c v w ha hb hc hv hw q K hA hK hgo hip
    exact Or.inr ⟨hgo,hKeq,hAone,hBone,hsource⟩

/-- At positive actual time the all-one specialization is impossible. -/
theorem actual_five_eight_six_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,8,6,18]) : False := by
  obtain ⟨e,K,_he,_hwidth,_hcols,hchoice⟩ :=
    actual_five_three_plus_next_history 1 1 1 1 1 t L d
      (by decide) (by decide) (by decide) (by decide) (by decide) ht hL hd hp
  rcases hchoice with hN | hG
  · obtain ⟨_ho,_hK,hsum,_hsource⟩ := hN
    omega
  · obtain ⟨_ho,_hK,_ha,_hb,_p,q,x,z,r,_hp,_hq,_hx,_hsource,
      _hz,_hr,_hreverse,hcase⟩ := hG
    rcases hcase with hzero | hone
    · omega
    · omega

/-- Refine only the previous nongrowing arm and preserve its original witness. -/
def RefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      NongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

/-- The old growing arm is copied without strengthening or discarding it. -/
theorem refine_next_nongrowing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 2 ≤ t) (hL : 4 ≤ L)
    (history : NextPredecessorHistory a b c v w t L d) :
    RefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource⟩ := hN
    have hnext := actual_five_three_plus_next_history a b c v w (t-1) K e
      ha hb hc hv hw (by omega) (by omega) he hsource
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

/-- The parent history with only its specified nongrowing arm extended. -/
def ZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      RefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Keep every prior witness while extending the oldest nongrowing arm. -/
theorem refine_third_growing_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 9 ≤ t) (hL : 6 ≤ L)
    (history : ZeroPortThirdGrowingNextHistory t L d r z) :
    ZeroPortThirdGrowingNongrowingHistory t L d r z := by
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
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hprevious⟩ := hG
    have hR : 4 ≤ R := by omega
    have hnext := refine_next_nongrowing_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

/-- Generic actual zero-port rows retain all original alternatives. -/
theorem actual_zero_ports_third_growing_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 9 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_nongrowing_history t L d r z ht hL
  exact actual_zero_ports_third_growing_next_history t L d r z
    (by omega) hL hr hz hd hp

/-- The original b-zero family keeps its first-growing alternative and full ancestry. -/
theorem actual_nine_thirteen_bzero_third_growing_nongrowing_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 13 ≤ t) (hL : 7 ≤ L)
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
                ZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_next_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_nongrowing_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms five_three_plus_nongrowing_source
#print axioms five_three_plus_growing_source
#print axioms five_three_plus_growing_forward_source
#print axioms five_eight_six_eighteen_impossible
#print axioms five_three_plus_width
#print axioms actual_five_three_plus_next_history
#print axioms actual_five_eight_six_eighteen_impossible
#print axioms refine_next_nongrowing_history
#print axioms refine_third_growing_nongrowing_history
#print axioms actual_zero_ports_third_growing_nongrowing_history
#print axioms actual_nine_thirteen_bzero_third_growing_nongrowing_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
