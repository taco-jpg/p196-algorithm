import P196.Actual196FourteenSourceEighteenZeroReturn

/-!
Exact attributed extraction of the two nongrowing predecessors and the
following growing-mode restriction from R25 (fbddf66d).  This bounded module
imports only already native-verified Return dependencies.  R25 as a whole
is not imported or treated as compiled.  The eighteen-column utility is
copied from native Branch bf2bf77f, including its unused-binder correction.
No case or reverse carry is discarded.
-/
namespace Actual196TwoFourteenOuterAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (actual_one_large_impossible)
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_eighteen_source
    (a x y z : Nat) (_ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hy : SevenColumn.carry a z = y)
    (hv : 18 = lowDigit a x + lowDigit a z) :
    a = 10*y+(18-x)/2 ∧ z = (18-x)%2 ∧ SevenColumn.carry a x = y := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

def FourteenTwoFourth (p z r : Nat) : Nat :=
  13-10*z+(5-p)*r

theorem fourteen_two_seven_nongrowing_source
    (p z r : Nat) (hp : p < 2) (hz : z < 2) (hr : r < 2)
    (s : List Nat) (h : NoOverflow [14,2+9*p,7+9*z,7+9*r] s 0 0) :
    s = [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (2+9*p) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1+4*p := by omega
  have hz1' : z1 = p := by omega
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (7+9*z) a2 0 p z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3+5*z+10*p := by omega
  have hz2' : z2 = 1-z := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (7+9*r) a3 p (1-z) z3
    (by omega) (by omega) (by omega) ha3 hp hz3 hy3 hv3
  have h3 : a3 = FourteenTwoFourth p z r := by
    unfold FourteenTwoFourth
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def FourteenTwoNongrowingPorts (q : Nat → Nat) (K p z r : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 0 ∧
    DecimalDigits.carry q (K-2) = p ∧
    DecimalDigits.carry q (K-3) = 1-z ∧
    DecimalDigits.carry q (K-4) = (if p = 0 then 1-r else r) ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = p ∧ DecimalDigits.carry q 4 = 1-z ∧
    SevenColumn.carry (q 3) (if p = 0 then 1-r else r) = 1-z

theorem fourteen_two_nongrowing_ports
    (q : Nat → Nat) (K p z r : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [14,2+9*p,7+9*z,7+9*r])
    (hs : wordPrefix q 4 = [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r]) :
    FourteenTwoNongrowingPorts q K p z r := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 7 at h0
  change q 1 = 1+4*p at h1
  change q 2 = 3+5*z+10*p at h2
  change q 3 = FourteenTwoFourth p z r at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 14 at he0
  change nextColumns q K 1 = 2+9*p at he1
  change nextColumns q K 2 = 7+9*z at he2
  change nextColumns q K 3 = 7+9*r at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
    omega
  have hc3 : DecimalDigits.carry q 3 = p := by
    change (q 2+DecimalDigits.carry q 2)/10 = p
    rw [h2,hc2]
    omega
  have hc4 : DecimalDigits.carry q 4 = 1-z := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1-z
    rw [h3,hc3]
    unfold FourteenTwoFourth
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> omega
  have hb1 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) hadm.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 0 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = p := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1-z := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = (if p = 0 then 1-r else r) := by
    unfold FourteenTwoFourth at em3
    by_cases hpzero : p = 0
    · rw [if_pos hpzero]
      rw [hpzero] at em3
      omega
    · have hpone : p = 1 := by omega
      rw [if_neg hpzero]
      rw [hpone] at em3
      omega
  have hreverse := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi4,hr3,hr4] at hreverse
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hreverse.symm⟩

theorem actual_fourteen_two_nongrowing_predecessor
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,2+9*p,7+9*z,7+9*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
      FourteenTwoNongrowingPorts (columnSum e K) K p z r := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 14 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 _ hadm hK ho hip
  have hs := fourteen_two_seven_nongrowing_source p z r hpbit hzbit hrbit _ hno
  have hports := fourteen_two_nongrowing_ports q K p z r hadm hK hpbit hzbit hrbit ho hip hs
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hs,hports⟩

theorem seven_one_plus_nongrowing_source
    (p z r : Nat) (hp : p < 2) (hz : z < 2) (hr : r < 2)
    (s : List Nat)
    (h : NoOverflow [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] s 0 0) :
    s = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (1+4*p) a1 0 1 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 10+2*p := by omega
  have hz1' : z1 = 1 := by omega
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hrel2 : a2 = 10+(3+5*z+10*p-1)/2 ∧
      z2 = (3+5*z+10*p-1)%2 ∧ SevenColumn.carry a2 1 = 1 := by
    by_cases h18 : 3+5*z+10*p = 18
    · have hv18 : 18 = lowDigit a2 1 + lowDigit a2 z2 := by simpa only [h18] using hv2
      have hrel := nongrowing_eighteen_source a2 1 1 z2 ha2 (by decide) hz2 hy2 hv18
      simpa only [h18] using hrel
    · exact nongrowing_inverse_unique (3+5*z+10*p) a2 1 1 z2
        (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  obtain ⟨heq2,hport2,hlow2⟩ := hrel2
  have h2 : a2 = 11+5*p+2*z := by omega
  have hz2' : z2 = z := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hb : 1 ≤ FourteenTwoFourth p z r ∧ FourteenTwoFourth p z r ≤ 18 ∧
      FourteenTwoFourth p z r ≠ 9 := by
    unfold FourteenTwoFourth
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> omega
  have hrel3 : a3 = 10*z+(FourteenTwoFourth p z r-1)/2 ∧
      z3 = (FourteenTwoFourth p z r-1)%2 ∧ SevenColumn.carry a3 1 = z := by
    by_cases h18 : FourteenTwoFourth p z r = 18
    · have hv18 : 18 = lowDigit a3 1 + lowDigit a3 z3 := by simpa only [h18] using hv3
      have hrel := nongrowing_eighteen_source a3 1 z z3 ha3 (by decide) hz3 hy3 hv18
      simpa only [h18] using hrel
    · exact nongrowing_inverse_unique (FourteenTwoFourth p z r) a3 1 z z3
        hb.1 (by omega) hb.2.2 ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 6+5*z+2*r := by
    have heq3 := hrel3.1
    unfold FourteenTwoFourth at heq3
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def SevenOnePlusNongrowingPorts (q : Nat → Nat) (K p z r : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = z ∧
    DecimalDigits.carry q (K-4) = (1-p)*r ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = z ∧
    SevenColumn.carry (q 3) ((1-p)*r) = z

theorem seven_one_plus_nongrowing_ports
    (q : Nat → Nat) (K p z r : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 =
      [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r])
    (hs : wordPrefix q 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r]) :
    SevenOnePlusNongrowingPorts q K p z r := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 3 at h0
  change q 1 = 10+2*p at h1
  change q 2 = 11+5*p+2*z at h2
  change q 3 = 6+5*z+2*r at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 7 at he0
  change nextColumns q K 1 = 1+4*p at he1
  change nextColumns q K 2 = 3+5*z+10*p at he2
  change nextColumns q K 3 = FourteenTwoFourth p z r at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 1
    rw [h1,hc1]
    omega
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
    omega
  have hc4 : DecimalDigits.carry q 4 = z := by
    change (q 3+DecimalDigits.carry q 3)/10 = z
    rw [h3,hc3]
    omega
  have hb1 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) hadm.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 1 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = z := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = (1-p)*r := by
    unfold FourteenTwoFourth at em3
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> omega
  have hreverse := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi4,hr3,hr4] at hreverse
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hreverse.symm⟩

theorem actual_seven_one_plus_nongrowing_predecessor
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
      SevenOnePlusNongrowingPorts (columnSum e K) K p z r := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hdead : ∀ s, OverflowTail
      [1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] s 16 1 1 → False := by
    intro s h
    obtain ⟨a,v,_tail,_hs,_ha,hv,hy,hemit,_hrest⟩ := overflow_uncons h
    have hb := growing_output_bounds 7 1 (1+4*p) a v (by decide) hv hy hemit
    omega
  have ho := short_forward_nongrowing 7
    [1+4*p,3+5*z+10*p,FourteenTwoFourth p z r]
    (by decide) (by decide) hdead q K hadm (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 _ hadm hK ho hip
  have hs := seven_one_plus_nongrowing_source p z r hpbit hzbit hrbit _ hno
  have hports := seven_one_plus_nongrowing_ports q K p z r hadm hK hpbit hzbit hrbit ho hip hs
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hs,hports⟩

theorem three_ten_plus_nongrowing_prefix
    (p : Nat) (hp : p < 2) (s : List Nat)
    (h : NoOverflow [3,10+2*p] s 0 0) :
    s = [1,15+p] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique (10+2*p) a1 0 1 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 15+p := by omega
  cases tail1
  rw [hs0,hs1,h0,h1]

theorem actual_three_ten_plus_growing_predecessor
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [3,10+2*p,11+5*p+2*z,6+5*z+2*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hzero] using hwidth
      have hip2 := congrArg (List.take 2) hip
      change wordPrefix (nextColumns q K) 2 = [3,10+2*p] at hip2
      have hno := nongrowing_prefix q K 2 _ hadm (by omega) hzero hip2
      have hs := three_ten_plus_nongrowing_prefix p hpbit _ hno
      have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
      have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
      change q 0 = 1 at h0
      change q 1 = 15+p at h1
      have hprev := actual_width_four_positive (t-1) K e (by omega) he
      exact False.elim (actual_one_large_impossible (t-1) K e hprev (by omega) he h0
        (by change 11 ≤ q 1; omega))
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩

#print axioms fourteen_two_seven_nongrowing_source
#print axioms fourteen_two_nongrowing_ports
#print axioms actual_fourteen_two_nongrowing_predecessor
#print axioms seven_one_plus_nongrowing_source
#print axioms seven_one_plus_nongrowing_ports
#print axioms actual_seven_one_plus_nongrowing_predecessor
#print axioms three_ten_plus_nongrowing_prefix
#print axioms actual_three_ten_plus_growing_predecessor

end Actual196TwoFourteenOuterAncestry

