import P196.Actual196TwoFourteenOuterAncestry

/-!
The first two actual predecessor steps of [2,14,11,17], extracted from
R23 source 5be4088a.  Complete original canonical, width, forward-column
and carry witnesses are retained.  Only the required existing declarations
are copied; the pending whole R23 module is not imported.
-/
namespace Actual196TwoFourteenOuterAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem width_five_of_unequal_outer_four
    (q : Nat → Nat) (L a b c v : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 4 = [a,b,c,v]) (hne : a ≠ v) : 5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 3 = v at h3
  by_cases h4 : L = 4
  · have hr := ha.2.2.2.1 0 (by omega)
    have heq : q 0 = q 3 := by simpa only [h4] using hr
    omega
  · omega

theorem two_fourteen_eleven_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [14,11,17] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 14 a z (by decide) hz hy hv
  omega

theorem two_fourteen_eleven_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,14,11,17] s 0 0) :
    s = [1,7,5,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 17 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 18 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def TwoFourteenNongrowingPorts (q : Nat → Nat) (K : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 0 ∧ DecimalDigits.carry q (K-2) = 0 ∧
    DecimalDigits.carry q (K-3) = 1 ∧ DecimalDigits.carry q (K-4) = 1 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 0 ∧ DecimalDigits.carry q 4 = 1 ∧
    SevenColumn.carry (q 3) 1 = 1

theorem two_fourteen_nongrowing_ports
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [2,14,11,17])
    (hsource : wordPrefix q 4 = [1,7,5,18]) :
    TwoFourteenNongrowingPorts q K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 0 = 1 at h0
  change q 1 = 7 at h1
  change q 2 = 5 at h2
  change q 3 = 18 at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 2 at he0
  change nextColumns q K 1 = 14 at he1
  change nextColumns q K 2 = 11 at he2
  change nextColumns q K 3 = 17 at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [h2,hc2]
  have hc4 : DecimalDigits.carry q 4 = 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1
    rw [h3,hc3]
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
  have hr2 : DecimalDigits.carry q (K-2) = 0 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1 := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = 1 := by omega
  have hterminal : SevenColumn.carry (q 3) 1 = 1 := by
    change (q 3+1)/10 = 1
    rw [h3]
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hterminal⟩

theorem actual_two_fourteen_eleven_seventeen_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,7,5,18] ∧
      TwoFourteenNongrowingPorts (columnSum e K) K := by
  have hL5 := width_five_of_unequal_outer_four (columnSum d L) L 2 14 11 17
    (canonical_admissible _ _ _ hd) hL hp (by decide)
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := short_forward_nongrowing 2 [14,11,17] (by decide) (by decide)
    two_fourteen_eleven_seventeen_growing_impossible q K hadm
    (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,14,11,17] hadm hK ho hip
  have hsource := two_fourteen_eleven_seventeen_nongrowing_source _ hno
  have hports := two_fourteen_nongrowing_ports q K hadm hK ho hip hsource
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩

def OneSevenFiveGrowingPorts (q : Nat → Nat) (K n : Nat) : Prop :=
  n < 2 ∧ DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = 0 ∧ DecimalDigits.carry q (K-3) = 0 ∧
    n = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = 0 ∧
    SevenColumn.carry (q 2) 0 = 0 ∧ SevenColumn.carry (q 3) n = 0

theorem one_seven_five_eighteen_growing_source
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [1,7,5,18]) :
    ∃ n, OneSevenFiveGrowingPorts q K n ∧ wordPrefix q 4 = [10,15,9,8] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 1 7 5 18
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 10 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hzbit : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [z]
    omega
  have hrbit : r < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
    dsimp [r]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 7 at he1
  change nextColumns q K 2 = 5 at he2
  change nextColumns q K 3 = 18 at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 1 6 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 6+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi12 : K-1-1 = K-2 := by omega
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse1 := (folded_carry_transition q K 1 (by omega) hadm.2.2.2.1).2
  rw [hi12,h1] at hreverse1
  have hy1 : SevenColumn.carry (6+9*p) z = p := hreverse1.symm
  have hdelay1 := folded_delay_update q K 1 (by omega) hadm.2.2.2.1
  rw [hi12,h1] at hdelay1
  have em2 := folded_emission_overflow q K 2 (by omega) ho
  rw [he2,hc2,hdelay1] at em2
  change 6-1 = SevenColumn.lowDigit (q 2) p + SevenColumn.lowDigit (6+9*p) z at em2
  have hbound2 := hadm.2.2.1 2 (by omega)
  obtain ⟨hpone,hzzero,h2,hlow3⟩ := growing_minus_one_balance 6 p (q 2) z
    (by decide) hpbit (by omega) hzbit hy1 em2
  have h1t : q 1 = 15 := by omega
  have hc2t : DecimalDigits.carry q 2 = 1 := hc2.trans hpone
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2) = 1
    rw [hc2]
    exact hlow3
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23,h2] at hreverse2
  have hy2 : SevenColumn.carry 9 r = z := hreverse2.symm
  have hrzero : r = 0 := by
    rw [hzzero] at hy2
    simp only [SevenColumn.carry] at hy2
    omega
  have hdelay2 := folded_delay_update q K 2 (by omega) hadm.2.2.2.1
  rw [hi23,h2] at hdelay2
  have em3 := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay2] at em3
  change 18 = SevenColumn.lowDigit (q 3) 1 + SevenColumn.lowDigit 9 r at em3
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hterminal0 : SevenColumn.carry (q 3) n = 0 := hterminal.trans hrzero
  have h3 : q 3 = 8 := by
    rw [hrzero] at em3
    simp only [SevenColumn.lowDigit] at em3
    simp only [SevenColumn.carry] at hterminal0
    omega
  have hc4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 0
    rw [h3,hc3]
  have hboundary : SevenColumn.carry (q 2) 0 = 0 := by
    change (q 2+0)/10 = 0
    rw [h2]
  have hports : OneSevenFiveGrowingPorts q K n :=
    ⟨hnbit,hpone,hzzero,hrzero,rfl,hc1,hc2t,hc3,hc4,hboundary,hterminal0⟩
  have hsource : wordPrefix q 4 = [10,15,9,8] := by
    rw [prefix_four,h0,h1t,h2,h3]
  exact ⟨n,hports,hsource⟩

theorem one_seven_five_growing_source_width
    (q : Nat → Nat) (K n : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (hports : OneSevenFiveGrowingPorts q K n)
    (hsource : wordPrefix q 4 = [10,15,9,8]) :
    7 ≤ K ∧ (K = 7 → n = 1) := by
  have hK5 := width_five_of_unequal_outer_four q K 10 15 9 8
    hadm hK hsource (by decide)
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 1 = 15 at h1
  change q 2 = 9 at h2
  change q 3 = 8 at h3
  have hK6 : 6 ≤ K := by
    by_cases h5 : K = 5
    · have hs := hadm.2.2.2.1 1 (by omega)
      have heq : q 1 = q 3 := by simpa only [h5] using hs
      omega
    · omega
  have hK7 : 7 ≤ K := by
    by_cases h6 : K = 6
    · have hs := hadm.2.2.2.1 2 (by omega)
      have heq : q 2 = q 3 := by simpa only [h6] using hs
      omega
    · omega
  obtain ⟨_hn,_hr1,_hr2,_hr3,hneq,_hc1,_hc2,hc3,_hc4,_hboundary,_hterminal⟩ := hports
  refine ⟨hK7,?_⟩
  intro h7
  have hidx : K-4 = 3 := by omega
  rw [hidx,hc3] at hneq
  exact hneq

def OneSevenFiveEighteenGrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [1,7,5,18] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ n, OneSevenFiveGrowingPorts (columnSum e K) K n ∧
        wordPrefix (columnSum e K) 4 = [10,15,9,8] ∧ (K = 7 → n = 1)

theorem actual_one_seven_five_eighteen_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,7,5,18]) :
    OneSevenFiveEighteenGrowingHistory t L d := by
  have hL5 := width_five_of_unequal_outer_four (columnSum d L) L 1 7 5 18
    (canonical_admissible _ _ _ hd) hL hp (by decide)
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  obtain ⟨n,hports,hsource⟩ :=
    one_seven_five_eighteen_growing_source q K hadm hK ho hip
  obtain ⟨hK7,hcenter⟩ :=
    one_seven_five_growing_source_width q K n hadm hK hports hsource
  exact ⟨hp,by omega,e,K,he,hKL,hK7,hwidth,hcols,ho,n,hports,hsource,hcenter⟩

def TwoFourteenIncomingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,7,5,18] ∧
      TwoFourteenNongrowingPorts (columnSum e K) K ∧
      OneSevenFiveEighteenGrowingHistory (t-1) K e

theorem actual_two_fourteen_incoming_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    TwoFourteenIncomingHistory t L d := by
  obtain ⟨e,K,he,hKL,hew,hec,heo,hep,heports⟩ :=
    actual_two_fourteen_eleven_seventeen_nongrowing_predecessor t L d hL hd hp
  have hmore := actual_one_seven_five_eighteen_growing_history (t-1) K e
    (by omega) he hep
  have hK8 := hmore.2.1
  exact ⟨hp,by omega,e,K,he,hKL,hew,hec,heo,hep,heports,hmore⟩

#print axioms two_fourteen_eleven_seventeen_growing_impossible
#print axioms two_fourteen_eleven_seventeen_nongrowing_source
#print axioms two_fourteen_nongrowing_ports
#print axioms actual_two_fourteen_eleven_seventeen_nongrowing_predecessor
#print axioms one_seven_five_eighteen_growing_source
#print axioms one_seven_five_growing_source_width
#print axioms actual_one_seven_five_eighteen_growing_history
#print axioms actual_two_fourteen_incoming_history

end Actual196TwoFourteenOuterAncestry
