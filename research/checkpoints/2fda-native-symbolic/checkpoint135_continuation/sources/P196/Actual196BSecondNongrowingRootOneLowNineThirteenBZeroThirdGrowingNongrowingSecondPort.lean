import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort

/-!
The fourth coefficient excludes the remaining second inner port equal to one.
The same actual rows pass through [7,1,16,y] and [3,10,17,u].
Their last coefficients satisfy y > 0 and u >= 10; a growing input to the
last row instead forces u <= 9 through the same reverse-carry equation.
The nongrowing alternative reuses the existing head-one and large-second
mode theorems on one and the same actual predecessor.
All original terminal-nine alternatives are retained until this contradiction.
This source is pending independent review and strict compilation.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- Exact attributed private utility copies: uncons, nongrowing_prefix and
   short_forward_nongrowing from FirstPort8e668f81; prefix_four and
   image_four from ThirdGrowingNongrowing7b2824ca. -/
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

private theorem nongrowing_prefix
    (q : Nat → Nat) (K n : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

private theorem short_forward_nongrowing
    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 p.length)
      (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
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
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 p.length = p at hrest
    rw [hrest,hzero,hlow] at htail
    exact False.elim (hdead _ htail)

/-- A two-column interface adapter using the existing same-row mode theorems. -/
theorem actual_one_fifteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 15) : False := by
  obtain ⟨e,K,he,hwidth,hcols,hgo⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd h0
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by omega
  have he0 : nextColumns (columnSum e K) K 0 = 1 :=
    (hcols 0 (by omega)).trans h0
  have he1 : nextColumns (columnSum e K) K 1 = 15 :=
    (hcols 1 (by omega)).trans h1
  have hno := forward_large_second_nongrowing (columnSum e K) K 1 15
    (canonical_admissible _ _ _ he) hK (by decide) (by decide) (by decide) he0 he1
  omega

/-- A positive fourth coefficient is forced without discarding emitted-nine cases. -/
theorem fourteen_three_twelve_nongrowing_source
    (x : Nat) (hx : 3 ≤ x) (s : List Nat)
    (h : NoOverflow [14,3,12,x] s 0 0) :
    ∃ y, 0 < y ∧ s = [7,1,16,y] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 16 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,_hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpositive : 0 < a3 := by
    by_cases hzero : a3 = 0
    · have hzsmall : z3 % 10 = z3 := Nat.mod_eq_of_lt (by omega)
      simp only [hzero,SevenColumn.lowDigit,Nat.zero_add,hzsmall] at hv3
      omega
    · omega
  cases tail3
  refine ⟨a3,hpositive,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2']

private theorem seven_one_growing_impossible
    (y : Nat) (s : List Nat)
    (h : OverflowTail [1,16,y] s 16 1 1) : False := by
  obtain ⟨a,z,_rest,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 1 a z (by decide) hz hy hv
  omega

/-- The final outgoing reverse carry one forces the same source coefficient at least ten. -/
theorem seven_one_sixteen_nongrowing_source
    (y : Nat) (hypos : 0 < y) (s : List Nat)
    (h : NoOverflow [7,1,16,y] s 0 0) :
    ∃ u, 10 ≤ u ∧ s = [3,10,17,u] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 10 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 17 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hlarge : 10 ≤ a3 := by
    by_cases hnine : a3 = 9
    · have hone : z3 = 1 := by
        simp only [hnine,SevenColumn.carry] at hy3
        omega
      have hzero : y = 0 := by
        simpa only [hnine,hone,SevenColumn.lowDigit] using hv3
      omega
    · simp only [SevenColumn.carry] at hy3
      omega
  cases tail3
  refine ⟨a3,hlarge,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2']

private theorem three_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,10] s 0 0) :
    s = [1,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 10 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 15 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,heq0',heq1']

/-- The fourth constructor keeps the same reverse port and bounds its output by nine. -/
theorem three_ten_seventeen_growing_impossible
    (u : Nat) (hu : 10 ≤ u) (s : List Nat)
    (h : OverflowTail [10,17,u] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  have hout1 : 3+7 = lowDigit a1 1 + lowDigit (3+9*1) z1 := hv1
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hout1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,_hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hboundary : z1 = 0 ∧ z2 = 1 ∧ a2 = 9 := by
    by_cases hpzero : z1 = 0
    · have hsmall : (7+z2) % 10 = 7+z2 := Nat.mod_eq_of_lt (by omega)
      have hseventeen : 17 = a2 % 10 + (7+z2) := by
        simpa only [hpzero,SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,hsmall]
          using hv2
      have hmodbound : a2 % 10 < 10 := Nat.mod_lt a2 (by decide)
      have hone : z2 = 1 := by omega
      have hmod := Nat.mod_add_div a2 10
      have hnine : a2 = 9 := by omega
      exact ⟨hpzero,hone,hnine⟩
    · have hpone : z1 = 1 := by omega
      have hleft : lowDigit a2 z1 ≤ 9 := by
        simp only [SevenColumn.lowDigit]
        omega
      have hright : lowDigit (7+9*z1) z2 ≤ 7 := by
        rw [hpone]
        simp only [SevenColumn.lowDigit]
        omega
      omega
  obtain ⟨hpzero,hzone,hanine⟩ := hboundary
  rw [hpzero,hzone,hanine] at tail2
  change OverflowTail [u] _ 9 0 1 at tail2
  obtain ⟨a3,z3,_s4,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hzone3 : z3 = 1 := by
    simp only [SevenColumn.carry] at hy3
    omega
  rw [hzone3] at hv3
  change u = lowDigit a3 0 at hv3
  simp only [SevenColumn.lowDigit] at hv3
  omega

/-- Both incoming modes contradict the same actual prefix and fourth coefficient. -/
theorem actual_three_ten_seventeen_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hu : 10 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,10,17,u]) : False := by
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
  have ho := short_forward_nongrowing 3 [10,17,u] (by decide) (by decide)
    (three_ten_seventeen_growing_impossible u hu) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hip2 := congrArg (List.take 2) hip
  change wordPrefix (nextColumns q K) 2 = [3,10] at hip2
  have hno := nongrowing_prefix q K 2 [3,10] ha (by omega) ho hip2
  have hsource := three_ten_nongrowing_source _ hno
  have hzero := congrArg (fun s : List Nat => s.headD 0) hsource
  have hone := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change columnSum e K 0 = 1 at hzero
  change columnSum e K 1 = 15 at hone
  exact actual_one_fifteen_impossible (t-1) K e
    (by omega) (by omega) he hzero hone

/-- The nongrowing predecessor has fourth coefficient at least ten; growth is impossible. -/
theorem actual_seven_one_sixteen_positive_impossible
    (t L y : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hy : 0 < y)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,1,16,y]) : False := by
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
  have ho := short_forward_nongrowing 7 [1,16,y] (by decide) (by decide)
    (seven_one_growing_impossible y) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [7,1,16,y] ha (by omega) ho hip
  obtain ⟨u,hu,hsource⟩ := seven_one_sixteen_nongrowing_source y hy _ hno
  exact actual_three_ten_seventeen_large_impossible (t-1) K u e
    (by omega) (by omega) hu he hsource

/-- Actual ancestry excludes the second port one when the fourth coefficient is at least three. -/
theorem actual_fourteen_three_twelve_large_impossible
    (t L x : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L) (hx : 3 ≤ x)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,12,x]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [14,3,12,x] ha (by omega) ho hip
  obtain ⟨y,hy,hsource⟩ := fourteen_three_twelve_nongrowing_source x hx _ hno
  exact actual_seven_one_sixteen_positive_impossible (t-1) K y e
    (by omega) (by omega) hy he hsource

theorem actual_fourteen_second_port_zero
    (t L q x : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L) (hq : q < 2) (hx : 3 ≤ x)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3+9*q,x]) : q = 0 := by
  by_cases hzero : q = 0
  · exact hzero
  · have hone : q = 1 := by omega
    have hsource : wordPrefix (columnSum d L) 4 = [14,3,12,x] := by
      simpa only [hone] using hp
    exact False.elim (actual_fourteen_three_twelve_large_impossible
      t L x d ht hL hx hd hsource)

private theorem branch_fourth_bounds
    (v w c q x z r : Nat) (hw : w ≤ 1)
    (h : BranchGrowingFourth v w c q x z r) : 3 ≤ x ∧ x ≤ 13 := by
  rcases h with ⟨hz,_hr,_hreverse,hcase⟩
  rcases hcase with hzero | hone
  · rcases hzero with ⟨_hc,hx,_hq,_hz,_hr⟩
    constructor <;> omega
  · rcases hone with ⟨_hc,_hv,hx,_hcarry⟩
    constructor <;> omega

private theorem first_port_width
    (L q x : Nat) (a : Nat → Nat)
    (hL : 4 ≤ L) (hx : x ≤ 13) (ha : Admissible L a)
    (hp : wordPrefix a 4 = [14,3,3+9*q,x]) : 5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change a 0 = 14 at h0
  change a 3 = x at h3
  have hne : L ≠ 4 := by
    intro hfour
    have hsym := ha.2.2.2.1 0 (by omega)
    have hsym' : a 0 = a 3 := by simpa only [hfour] using hsym
    omega
  omega

/-- Both inner ports are zero, with the old fourth coefficient and reverse ports retained. -/
def BothPortsBranchGrowingSources (v w c : Nat) (s : List Nat) : Prop :=
  ∃ x z r, x < 19 ∧
    s = [14,3,3,x] ∧ BranchGrowingFourth v w c 0 x z r

/-- Reflection upgrades the supplied width before the second port is restricted. -/
theorem actual_first_port_sources_second_port
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : FirstPortBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4) := by
  obtain ⟨q,x,z,r,hq,hx,hsource,hterminal⟩ := hs
  obtain ⟨hxlow,hxhigh⟩ := branch_fourth_bounds v w c q x z r hw hterminal
  have hLfive := first_port_width L q x (columnSum d L) hL hxhigh
    (canonical_admissible _ _ _ hd) hsource
  have hqzero := actual_fourteen_second_port_zero t L q x d
    ht hLfive hq hxlow hd hsource
  refine ⟨x,z,r,hx,?_,?_⟩
  · simpa only [hqzero,Nat.mul_zero,Nat.add_zero] using hsource
  · simpa only [hqzero] using hterminal

/-- The complete parent histories with only the specified second port restricted. -/
def BothPortsNongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ BothPortsBranchGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_nongrowing_branch_second_port
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 5 ≤ t) (hL : 5 ≤ L)
    (history : FirstPortNongrowingBranchHistory a b c v w t L d) :
    BothPortsNongrowingBranchHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hsource⟩ := hG
    have hnew := actual_first_port_sources_second_port v w c (t-1) K e
      hw (by omega) (by omega) he hsource
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    BothPortsNongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_second_port a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_first_port_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def BothPortsRefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      BothPortsNongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 6 ≤ t) (hL : 4 ≤ L)
    (history : FirstPortRefinedNextPredecessorHistory a b c v w t L d) :
    BothPortsRefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_second_port a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def BothPortsZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      BothPortsRefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_third_growing_second_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 13 ≤ t) (hL : 6 ≤ L)
    (history : FirstPortZeroPortThirdGrowingNongrowingHistory t L d r z) :
    BothPortsZeroPortThirdGrowingNongrowingHistory t L d r z := by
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
    have hnext := refine_next_second_port_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_second_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 13 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    BothPortsZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_second_port_history t L d r z ht hL
  exact actual_zero_ports_third_growing_first_port_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_growing_second_port_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 17 ≤ t) (hL : 7 ≤ L)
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
                BothPortsZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_first_port_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_second_port_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms actual_one_fifteen_impossible
#print axioms fourteen_three_twelve_nongrowing_source
#print axioms seven_one_sixteen_nongrowing_source
#print axioms three_ten_seventeen_growing_impossible
#print axioms actual_three_ten_seventeen_large_impossible
#print axioms actual_seven_one_sixteen_positive_impossible
#print axioms actual_fourteen_three_twelve_large_impossible
#print axioms actual_fourteen_second_port_zero
#print axioms actual_first_port_sources_second_port
#print axioms refine_nongrowing_branch_second_port
#print axioms actual_five_three_plus_second_port_history
#print axioms refine_next_second_port_history
#print axioms refine_third_growing_second_port_history
#print axioms actual_zero_ports_third_growing_second_port_history
#print axioms actual_nine_thirteen_bzero_third_growing_second_port_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort
