import P196.Actual196FourteenSourceNineReturnSlice03

/-!
Dependency-ordered defining slice of existing source-nine obstruction proofs.
Every copied declaration is attributed below and in the complete slice ledger.
Public visibility permits cross-file reuse only. These reused proofs are not
new discoveries. Native strict/replay/imported-endpoint checks remain pending.
-/
namespace Actual196FourteenSourceNineReturnSlice

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.one_four_sixteen_growing_impossible
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem one_four_sixteen_growing_impossible
    (s : List Nat) (h : OverflowTail [4,16] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 1 3 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hbound := growing_output_bounds 3 z 16 b w hz hw hy2 hv2
  omega

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.actual_one_four_sixteen_impossible
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem actual_one_four_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,4,16]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [4,16] (by decide) (by decide)
    one_four_sixteen_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.two_nine_growing_shape
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem two_nine_growing_shape
    (q : Nat → Nat) (K a : Nat) (hadm : Admissible K q) (hK : 6 ≤ K)
    (ha : a < 2) (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,9,10+2*a,2+5*a]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      wordPrefix q 2 = [11,7+9*p] ∧ TwoNineGrowingSourceCases a p z r n q := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 2 9 (10+2*a) (2+5*a)
    (by decide) (by decide) q K hadm (by omega) ho hp
  change q 0 = 11 at h0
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
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 10+2*a at he2
  change nextColumns q K 3 = 2+5*a at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 2 7 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 7+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  have he2' : nextColumns q K 2 = 7+(3+2*a) := by omega
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 7 (3+2*a) p hadm
    (by decide) (by omega) ho (by omega) (by omega) hpbit h1 hc2 hupper2 he2'
  change q 2 = 3+2*a+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hy2 : SevenColumn.carry (q 2) r = z := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K p z r n :=
    ⟨hpbit,hzbit,hrbit,hnbit,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hy2,hterminal⟩
  have hprefix2 : wordPrefix q 2 = [11,7+9*p] := by
    rw [prefix_two,h0,h1]
  refine ⟨p,z,r,n,hports,hprefix2,?_⟩
  by_cases ha0 : a = 0
  · have hdelay := folded_delay_update q K 2 (by omega) hadm.2.2.2.1
    rw [hi23,h2] at hdelay
    have em3 := folded_emission_overflow q K 3 (by omega) ho
    rw [he3,hc3,hdelay] at em3
    change 2+5*a = lowDigit (q 3) z + lowDigit (3+2*a+9*z) r at em3
    have hy0 : SevenColumn.carry (3+9*z) r = z := by
      rw [h2] at hy2
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hy2
    have hv0 : 3-1 = lowDigit (q 3) z + lowDigit (3+9*z) r := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using em3
    have hbound := hadm.2.2.1 3 (by omega)
    obtain ⟨hz1,hr0,h3,hlow⟩ := growing_minus_one_balance 3 z (q 3) r
      (by decide) hzbit (by omega) hrbit hy0 hv0
    have hn0 : n = 0 := by
      rw [h3,hr0] at hterminal
      simp only [SevenColumn.carry] at hterminal
      omega
    have h2t : q 2 = 12 := by omega
    have hsource : wordPrefix q 4 = [11,7+9*p,12,9] := by
      rw [prefix_four,h0,h1,h2t,h3]
    have hc4 : DecimalDigits.carry q 4 = 1 := by
      change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = 1
      rw [hc3]
      exact hlow
    exact Or.inl ⟨ha0,hz1,hr0,hn0,hsource,hc4⟩
  · have ha1 : a = 1 := by omega
    have h2t : q 2 = 5+9*z := by
      simpa only [ha1] using h2
    have hi3 : K-3+1 = K-2 := by omega
    have hupper3 : DecimalDigits.carry q (K-3+1) = z := by rw [hi3]
    have he3' : nextColumns q K 3 = 5+2 := by omega
    obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 5 2 z hadm
      (by decide) (by omega) ho (by decide) (by decide) hzbit
      (by simpa using h2t) hc3 hupper3 he3'
    change q 3 = 2+9*r at h3
    change DecimalDigits.carry q 4 = r at hc4
    have hsource : wordPrefix q 4 = [11,7+9*p,5+9*z,2+9*r] := by
      rw [prefix_four,h0,h1,h2t,h3]
    exact Or.inr ⟨ha1,hsource,hc4⟩

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.eleven_sixteen_nongrowing_source
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem eleven_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [11,16] s 0 0) :
    s = [5,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 16 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 18 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,h0,h1]

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.actual_eleven_sixteen_impossible
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem actual_eleven_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [11,16]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 11 at hhead
  have ho := forward_head_gt_ten_nongrowing
    q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 2 [11,16] ha (by omega) ho hip
  have hsource := eleven_sixteen_nongrowing_source _ hno
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196BSecondNongrowingRootOneLowFifthFirstPort.actual_five_eighteen_impossible
    (t-1) K e htime (by omega) he hsource

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.actual_eleven_seven_port_zero
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem actual_eleven_seven_port_zero
    (t L p : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [11,7+9*p]) : p = 0 := by
  by_cases hpzero : p = 0
  · exact hpzero
  · have hpone : p = 1 := by omega
    have hbad : wordPrefix (columnSum d L) 2 = [11,16] := by
      simpa only [hpone] using hp
    exact False.elim (actual_eleven_sixteen_impossible t L d hL hd hbad)

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.two_nine_growing_source_width
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem two_nine_growing_source_width
    (a p z r n K : Nat) (q : Nat → Nat)
    (hadm : Admissible K q) (hK : 6 ≤ K)
    (hports : FiveTwelveGrowingPorts q K p z r n)
    (hcases : TwoNineGrowingSourceCases a p z r n q) :
    7 ≤ K ∧ (a = 0 → 8 ≤ K) ∧ (K = 7 → a = 1 ∧ r = 0) := by
  obtain ⟨_hp,hz,hr,_hn,_hpeq,_hzeq,_hreq,_hneq,_hc1,_hc2,_hc3,_hy2,_hterm⟩ := hports
  have hK7 : 7 ≤ K := by
    by_cases h6 : K = 6
    · have hsym := hadm.2.2.2.1 2 (by omega)
      have heq : q 2 = q 3 := by simpa only [h6] using hsym
      rcases hcases with hzero | hone
      · have h2 := congrArg (fun s : List Nat => s.getD 2 0) hzero.2.2.2.2.1
        have h3 := congrArg (fun s : List Nat => s.getD 3 0) hzero.2.2.2.2.1
        change q 2 = 12 at h2
        change q 3 = 9 at h3
        omega
      · have h2 := congrArg (fun s : List Nat => s.getD 2 0) hone.2.1
        have h3 := congrArg (fun s : List Nat => s.getD 3 0) hone.2.1
        change q 2 = 5+9*z at h2
        change q 3 = 2+9*r at h3
        omega
    · omega
  have hzeroWidth : a = 0 → 8 ≤ K := by
    intro ha0
    by_cases h7 : K = 7
    · rcases hcases with hzero | hone
      · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hzero.2.2.2.2.1
        change q 3 = 9 at h3
        have heven := hadm.2.2.2.2 3 (by omega) (by omega)
        rw [h3] at heven
        omega
      · have ha1 := hone.1
        omega
    · omega
  have hcenter : K = 7 → a = 1 ∧ r = 0 := by
    intro h7
    rcases hcases with hzero | hone
    · have h8 := hzeroWidth hzero.1
      omega
    · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hone.2.1
      change q 3 = 2+9*r at h3
      have heven := hadm.2.2.2.2 3 (by omega) (by omega)
      rw [h3] at heven
      exact ⟨hone.1,by omega⟩
  exact ⟨hK7,hzeroWidth,hcenter⟩

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.actual_two_nine_shape_growing_history
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem actual_two_nine_shape_growing_history
    (t L a : Nat) (d : Nat → Nat) (hL : 7 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10+2*a,2+5*a]) :
    TwoNineActualGrowingHistory t L a d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho1 : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
      have hshort := first_three_of_four (nextColumns q K) 2 9 (10+2*a) (2+5*a) hip
      have hno := nongrowing_prefix q K 3 [2,9,10+2*a] hadm (by omega) ho hshort
      have htime := actual_width_four_positive (t-1) K e (by omega) he
      by_cases ha0 : a = 0
      · have hno0 : NoOverflow [2,9,10] (wordPrefix q 3) 0 0 := by
          simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hno
        have hsource := two_nine_ten_nongrowing_source _ hno0
        exact False.elim (actual_one_four_fifteen_impossible
          (t-1) K e htime (by omega) he hsource)
      · have ha1 : a = 1 := by omega
        have hno1 : NoOverflow [2,9,12] (wordPrefix q 3) 0 0 := by
          simpa only [ha1] using hno
        have hsource := two_nine_twelve_nongrowing_source _ hno1
        exact False.elim (actual_one_four_sixteen_impossible
          (t-1) K e htime (by omega) he hsource)
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho1] using hwidth
  obtain ⟨p,z,r,n,hports,hprefix2,hcases⟩ :=
    two_nine_growing_shape q K a hadm hK ha ho1 hip
  have hpzero := actual_eleven_seven_port_zero (t-1) K p e
    (by omega) hports.1 he hprefix2
  have hports0 : FiveTwelveGrowingPorts q K 0 z r n := by
    simpa only [hpzero] using hports
  have hprefix0 : wordPrefix q 2 = [11,7] := by
    simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hprefix2
  have hcases0 : TwoNineGrowingSourceCases a 0 z r n q := by
    simpa only [hpzero] using hcases
  obtain ⟨hK7,hzeroWidth,hcenter⟩ :=
    two_nine_growing_source_width a 0 z r n K q hadm hK hports0 hcases0
  exact ⟨hp,by omega,e,K,he,hKL,hK7,hwidth,hcols,ho1,z,r,n,
    hports0,hprefix0,hcases0,hzeroWidth,hcenter⟩

-- Existing declaration: P196.Actual196AZeroElevenSevenHistory.eleven_seven_twelve_nine_nongrowing_source
-- Source 28e480f6bbc2307c63559e4ef6febddb4dfba0d9.
theorem eleven_seven_twelve_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [11,7,12,9] s 0 0) :
    s = [5,13,15,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  have hc1 : SevenColumn.carry a1 0 = 1 := by simpa using hlow1
  rw [hc1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 15 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  have hc2 : SevenColumn.carry a2 1 = 1 := by simpa using hlow2
  rw [hc2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 14 := by
    have hdivision := Nat.mod_add_div (a3+1) 10
    have hreverse := Nat.mod_add_div (a3+z3) 10
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

-- Existing declaration: P196.Actual196AZeroElevenSevenHistory.actual_eleven_seven_twelve_nine_nongrowing_history
-- Source 28e480f6bbc2307c63559e4ef6febddb4dfba0d9.
theorem actual_eleven_seven_twelve_nine_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,7,12,9]) :
    ElevenSevenTwelveNineNongrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 7 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 11 at hhead
  have ho := forward_head_gt_ten_nongrowing
    q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [11,7,12,9] ha (by omega) ho hip
  have hsource := eleven_seven_twelve_nine_nongrowing_source _ hno
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource⟩

end Actual196FourteenSourceNineReturnSlice
