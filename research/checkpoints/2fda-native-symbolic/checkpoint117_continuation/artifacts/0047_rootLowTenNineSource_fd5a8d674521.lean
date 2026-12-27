import P196.Actual196BSecondNongrowingRootOneLowSixthTwelve
import P196.Actual196BSecondNongrowingRootOneLowThreeTwelveObstruction

/-!
The actual prefix [10,9,4,4+9*c], c<=1, cannot have a nongrowing
predecessor after the stated time threshold. Its remaining growing
predecessor has prefix [9,9,14,9] or [9,9,14,8+9*r].
All actual rows and complete forward maps are retained.
The sibling LowThreeTwelveObstruction is a separately reserved pending
Lean source. This file is a candidate, not a compiled result.
Private constructor/projection helpers are attributed source-body copies
from LowSixthTwelve and LowSixteenElevenTransport.
-/
namespace Actual196BSecondNongrowingRootOneLowTenNineGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowSixthTwelve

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


private theorem four_forward_nongrowing
    (v a b c start x : Nat)
    (hfirst : overflowFirst v = start) (hport : SevenColumn.carry start 0 = x)
    (hdead : ∀ s, OverflowTail [a,b,c] s start x 1 → False)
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
    have hzero : q 0 = start := by
      rw [hfirst] at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)


private theorem nine_zero_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    a = 4 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem ten_nine_four_nongrowing_source
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : NoOverflow [10,9,4,4+9*c] s 0 0) :
    s = [5,4,12,1+5*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1',hport1',hlow1⟩ := nine_zero_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 12 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have heq3 : a3 = 1+5*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    all_goals
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3]

theorem five_four_twelve_nongrowing_source
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : NoOverflow [5,4,12,1+5*c] s 0 0) :
    s = [2,12,5,10+3*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 12 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 5 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have heq3 : a3 = 10+3*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    all_goals
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3]

theorem two_twelve_five_nongrowing_source
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : NoOverflow [2,12,5,10+3*c] s 0 0) :
    s = [1,6,2,15+c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 6 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 5 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 2 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have heq3 : a3 = 15+c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    all_goals
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3]


theorem one_six_two_impossible
    (v : Nat) (s : List Nat)
    (h : LongCompatible [1,6,2,v] s) : False := by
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
      change OverflowTail [6,2,v] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
      have hbound := growing_output_bounds 5 z1 2 a2 z2 hz1 hz2 hy2 hv2
      omega

private theorem two_twelve_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [12,5,u] s 11 1 1) : False := by
  obtain ⟨a,z,r,_hs,ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  obtain ⟨hbad,_hz,_ha,_hc⟩ := growing_plus_ten_balance 2 1 a z
    (by decide) ha hz hy hv
  omega

theorem two_twelve_five_forward_nongrowing
    (u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [2,12,5,u]) :
    DecimalDigits.carry q K = 0 :=
  four_forward_nongrowing 2 12 5 u 11 1 (by decide) (by decide)
    (two_twelve_growing_impossible u) q K ha hK hp

theorem actual_two_twelve_five_impossible
    (t L c : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,12,5,10+3*c]) : False := by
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
  have ho := two_twelve_five_forward_nongrowing (10+3*c) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [2,12,5,10+3*c] ha hK ho hip
  have hsource := two_twelve_five_nongrowing_source c _ hc hno
  exact actual_four_impossible [1,6,2,15+c] (one_six_two_impossible (15+c))
    (t-1) K e (by omega) (by omega) he hsource


private theorem twelve_after_nine_source (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 0)
    (hv : 12 = lowDigit a 1 + lowDigit 9 z)
    (hrev : SevenColumn.carry a r = z) :
    a = 2 ∧ z = 0 ∧ SevenColumn.carry a 1 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem five_four_twelve_growing_source
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : OverflowTail [4,12,1+5*c] s 14 1 1) :
    ∃ r, c = 1 ∧ r ≤ 1 ∧ s = [9,2,4+9*r] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨_hp1,hport1,heq1,hlow1⟩ := growing_minus_one_balance 5 1 a1 z1
    (by decide) (by decide) ha1 hz1 hy1 hv1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hport2,hlow2⟩ := twelve_after_nine_source
    a2 z2 r2 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2,hport2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  · obtain ⟨hbad,_hz,_ha,_hc⟩ := growing_minus_one_balance 2 0 a3 z3
      (by decide) (by decide) ha3 hz3 hy3 hv3
    omega
  · obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
    obtain ⟨heq3,_hlow3⟩ := growing_source_balance 2 4 0 a3 z3 r3
      (by decide) (by decide) (by decide) ha3 hz3 hr3 hy3 hv3 hrev3
    cases tail3
    refine ⟨z3,rfl,by omega,?_⟩
    rw [hs1,hs2,hs3,heq1,heq2,heq3]

theorem five_four_twelve_forward_shape
    (c : Nat) (q : Nat → Nat) (K : Nat) (hc : c ≤ 1)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,4,12,1+5*c]) :
    ∃ r, c = 1 ∧ r ≤ 1 ∧ wordPrefix q 4 = [14,9,2,4+9*r] := by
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
  change segment (nextColumns q K) 1 3 = [4,12,1+5*c] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨r,hc1,hr,hsource⟩ := five_four_twelve_growing_source c _ hc htail
  refine ⟨r,hc1,hr,?_⟩
  change q 0 :: segment q 1 3 = [14,9,2,4+9*r]
  rw [hzero,hsource]

theorem five_four_twelve_width
    (q : Nat → Nat) (L c : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hc : c ≤ 1)
    (hp : wordPrefix q 4 = [5,4,12,1+5*c]) : 6 ≤ L := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change q 0 = 5 at h0
  change q 1 = 4 at h1
  change q 3 = 1+5*c at h3
  by_cases h4 : L = 4
  · have hs := ha.2.2.2.1 0 ha.1
    rw [h4] at hs
    change q 0 = q 3 at hs
    omega
  · by_cases h5 : L = 5
    · have hs := ha.2.2.2.1 1 (by omega)
      rw [h5] at hs
      change q 1 = q 3 at hs
      omega
    · omega

theorem actual_five_four_twelve_impossible
    (t L c : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,4,12,1+5*c]) : False := by
  have hL6 := five_four_twelve_width (columnSum d L) L c
    (canonical_admissible _ _ _ hd) hL hc hp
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
  have hip := (image_four q K L d hL hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hno := nongrowing_four q K [5,4,12,1+5*c] ha (by omega) ho hip
    have hsource := five_four_twelve_nongrowing_source c _ hc hno
    exact actual_two_twelve_five_impossible (t-1) K c e
      (by omega) hK hc he hsource
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨r,_hc1,hr,hsource⟩ := five_four_twelve_forward_shape c q K hc
      ha (by omega) ho1 hip
    exact Actual196BSecondNongrowingRootOneLowThreeTwelveObstruction.actual_fourteen_nine_two_small_impossible
      (t-1) K r e (by omega) hK hr he hsource


theorem actual_ten_nine_four_growing_predecessor
    (t L c : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,4,4+9*c]) :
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
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hip := (image_four q K L d hL hcols).trans hp
    have hno := nongrowing_four q K [10,9,4,4+9*c] ha (by omega) ho hip
    have hsource := ten_nine_four_nongrowing_source c _ hc hno
    exact False.elim (actual_five_four_twelve_impossible
      (t-1) K c e (by omega) (by omega) hc he hsource)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega

private theorem nine_after_nine_high_source (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry 9 z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit 9 z) :
    a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem four_after_nine_high_source (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 1)
    (hv : 4 = lowDigit a 0 + lowDigit 9 z)
    (hrev : SevenColumn.carry a r = z) :
    a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem ten_nine_four_growing_sources
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : OverflowTail [9,4,4+9*c] s 9 0 1) :
    (c = 0 ∧ s = [9,14,9]) ∨
      (c = 1 ∧ ∃ r, r ≤ 1 ∧ s = [9,14,8+9*r]) := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨heq1,hport1,hlow1⟩ := nine_after_nine_high_source
    a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hport2,hlow2⟩ := four_after_nine_high_source
    a2 z2 r2 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2,hport2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  · obtain ⟨_hp3,_hz3,heq3,_hlow3⟩ := growing_minus_one_balance 5 1 a3 z3
      (by decide) (by decide) ha3 hz3 hy3 hv3
    cases tail3
    left
    refine ⟨rfl,?_⟩
    rw [hs1,hs2,hs3,heq1,heq2,heq3]
  · obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
    obtain ⟨heq3,_hlow3⟩ := growing_source_balance 5 8 1 a3 z3 r3
      (by decide) (by decide) (by decide) ha3 hz3 hr3 hy3 hv3 hrev3
    cases tail3
    right
    refine ⟨rfl,z3,by omega,?_⟩
    rw [hs1,hs2,hs3,heq1,heq2,heq3]

theorem ten_nine_four_forward_shape
    (c : Nat) (q : Nat → Nat) (K : Nat) (hc : c ≤ 1)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,9,4,4+9*c]) :
    (c = 0 ∧ wordPrefix q 4 = [9,9,14,9]) ∨
      (c = 1 ∧ ∃ r, r ≤ 1 ∧ wordPrefix q 4 = [9,9,14,8+9*r]) := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 9 := by
    change 9 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [9,4,4+9*c] at hrest
  rw [hrest,hzero] at htail
  rcases ten_nine_four_growing_sources c _ hc htail with
    ⟨hc0,hsource⟩ | ⟨hc1,r,hr,hsource⟩
  · left
    refine ⟨hc0,?_⟩
    change q 0 :: segment q 1 3 = [9,9,14,9]
    rw [hzero,hsource]
  · right
    refine ⟨hc1,r,hr,?_⟩
    change q 0 :: segment q 1 3 = [9,9,14,8+9*r]
    rw [hzero,hsource]


theorem ten_nine_four_width
    (q : Nat → Nat) (L c : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hc : c ≤ 1)
    (hp : wordPrefix q 4 = [10,9,4,4+9*c]) : 6 ≤ L := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change q 0 = 10 at h0
  change q 1 = 9 at h1
  change q 3 = 4+9*c at h3
  by_cases h4 : L = 4
  · have hs := ha.2.2.2.1 0 ha.1
    rw [h4] at hs
    change q 0 = q 3 at hs
    omega
  · by_cases h5 : L = 5
    · have hs := ha.2.2.2.1 1 (by omega)
      rw [h5] at hs
      change q 1 = q 3 at hs
      omega
    · omega

/-- The nongrowing branch is excluded; both surviving growing shapes retain
the same actual predecessor, its width and every forward column. -/
theorem actual_ten_nine_four_transport
    (t L c : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,4,4+9*c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ((c = 0 ∧ wordPrefix (columnSum e K) 4 = [9,9,14,9]) ∨
       (c = 1 ∧ ∃ r, r ≤ 1 ∧ wordPrefix (columnSum e K) 4 = [9,9,14,8+9*r])) := by
  have hL6 := ten_nine_four_width (columnSum d L) L c
    (canonical_admissible _ _ _ hd) hL hc hp
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_ten_nine_four_growing_predecessor t L c d ht hL hc hd hp
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four (columnSum e K) K L d hL hcols).trans hp
  have hshape := ten_nine_four_forward_shape c (columnSum e K) K hc
    (canonical_admissible _ _ _ he) (by omega) ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hshape⟩

#print axioms ten_nine_four_nongrowing_source
#print axioms five_four_twelve_nongrowing_source
#print axioms two_twelve_five_nongrowing_source
#print axioms one_six_two_impossible
#print axioms two_twelve_five_forward_nongrowing
#print axioms actual_two_twelve_five_impossible
#print axioms five_four_twelve_growing_source
#print axioms five_four_twelve_forward_shape
#print axioms five_four_twelve_width
#print axioms actual_five_four_twelve_impossible
#print axioms actual_ten_nine_four_growing_predecessor
#print axioms ten_nine_four_growing_sources
#print axioms ten_nine_four_forward_shape
#print axioms ten_nine_four_width
#print axioms actual_ten_nine_four_transport

end Actual196BSecondNongrowingRootOneLowTenNineGrowing
