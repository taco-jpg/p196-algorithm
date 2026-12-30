import P196.Actual196FourteenSourceNineReturnSlice02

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

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.one_eight_eight_thirteen_growing_impossible
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem one_eight_eight_thirteen_growing_impossible
    (s : List Nat) (tail0 : OverflowTail [8,8,13] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 1 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 1 z2 13 a3 z3 hz2 hz3 hy3 hv3
  omega

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.actual_one_eight_eight_thirteen_impossible
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem actual_one_eight_eight_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,8,13]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 8 8 13
    (by decide) (by decide) q K ha (by omega) ho hip
  exact one_eight_eight_thirteen_growing_impossible _ htail

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.actual_two_sixteen_seventeen_six_impossible
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem actual_two_sixteen_seventeen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,16,17,6]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hzero := congrArg (fun s : List Nat => s.getD 0 0) hip
  have hone := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 2 at hzero
  change nextColumns q K 1 = 16 at hone
  have hdead : ∀ s, OverflowTail [16,17,6] s 11 1 1 → False := by
    intro s htail
    obtain ⟨a,k,_s,_heq,_ha,hk,_hy,hv,_tail⟩ := overflow_uncons htail
    simp only [SevenColumn.lowDigit] at hv
    omega
  have ho := short_forward_nongrowing 2 [16,17,6] (by decide) (by decide)
    hdead q K ha (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,16,17,6] ha hK ho hip
  have hsource := two_sixteen_seventeen_six_nongrowing_source _ hno
  exact actual_one_eight_eight_thirteen_impossible (t-1) K e (by omega) he hsource

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.actual_five_thirteen_fifteen_fourteen_growing_predecessor
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem actual_five_thirteen_fifteen_fourteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,15,14]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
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
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hwidth
      have hno := nongrowing_prefix q K 4 [5,13,15,14] ha (by omega) hz hip
      have hsource := five_thirteen_fifteen_fourteen_nongrowing_source _ hno
      exact False.elim (actual_two_sixteen_seventeen_six_impossible
        (t-1) K e (by omega) he hsource)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory.growing_actual_interior_balance
-- Source e542c7f8759a9d471ae500b4473e91bd0aa3c3d5.
theorem growing_actual_interior_balance
    (q : Nat → Nat) (K i A B p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A+B) :
    q i = B+9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A+B = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p := by
    exact hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := by
    exact hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext⟩ := growing_source_balance A B p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hB hB8 hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.five_thirteen_fifteen_fourteen_growing_source
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem five_thirteen_fifteen_fourteen_growing_source
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,13,15,14]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      DecimalDigits.carry q 4 = r ∧
      wordPrefix q 4 = [14,8+9*p,7+9*z,7+9*r] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 13 15 14
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 14 at h0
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
  change nextColumns q K 1 = 13 at he1
  change nextColumns q K 2 = 15 at he2
  change nextColumns q K 3 = 14 at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 8 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 8+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by
    rw [hi2]
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 8 7 p hadm
    (by decide) (by omega) ho (by decide) (by decide) hpbit
    h1 hc2 hupper2 he2
  change q 2 = 7+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi3 : K-3+1 = K-2 := by omega
  have hupper3 : DecimalDigits.carry q (K-3+1) = z := by
    rw [hi3]
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 7 7 z hadm
    (by decide) (by omega) ho (by decide) (by decide) hzbit
    h2 hc3 hupper3 he3
  change q 3 = 7+9*r at h3
  change DecimalDigits.carry q 4 = r at hc4
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hport2 : SevenColumn.carry (q 2) r = z := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K p z r n :=
    ⟨hpbit,hzbit,hrbit,hnbit,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hport2,hterminal⟩
  have hsource : wordPrefix q 4 = [14,8+9*p,7+9*z,7+9*r] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨p,z,r,n,hports,hc4,hsource⟩

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.five_thirteen_fifteen_growing_source_center
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem five_thirteen_fifteen_growing_source_center
    (K p z r n : Nat) (e : Nat → Nat)
    (hports : FiveTwelveGrowingPorts (columnSum e K) K p z r n)
    (hsource : wordPrefix (columnSum e K) 4 = [14,8+9*p,7+9*z,7+9*r])
    (hK : K = 7) : r = 1 ∧ n = z := by
  obtain ⟨_hp,_hz,hr,_hn,_hpeq,_hzeq,_hreq,hneq,_hc1,_hc2,hc3,_hport2,_hterminal⟩ := hports
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change columnSum e K 3 = 7+9*r at h3
  have hcenter : columnSum e K 3 = 2*e 3 := by
    simpa only [hK] using (FoldedDecimal.odd_center_input e 3)
  have hidxn : K-4 = 3 := by omega
  rw [hidxn,hc3] at hneq
  exact ⟨by omega,hneq⟩

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.actual_five_thirteen_fifteen_fourteen_growing_history
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem actual_five_thirteen_fifteen_fourteen_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,15,14]) :
    FiveThirteenFifteenFourteenGrowingHistory t L d := by
  obtain ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩ :=
    actual_five_thirteen_fifteen_fourteen_growing_predecessor t L d hL hd hp
  have hip := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨p,z,r,n,hports,hc4,hsource⟩ :=
    five_thirteen_fifteen_fourteen_growing_source (columnSum e K) K
      (canonical_admissible _ _ _ he) (by omega) ho hip
  refine ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,?_⟩
  intro hK7
  exact five_thirteen_fifteen_growing_source_center K p z r n e hports hsource hK7

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.refine_eleven_seven_twelve_nine_growing_history
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem refine_eleven_seven_twelve_nine_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenSevenTwelveNineNongrowingHistory t L d) :
    ElevenSevenTwelveNineGrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource⟩ := history
  have hnew := actual_five_thirteen_fifteen_fourteen_growing_history
    (t-1) K e (by omega) he hsource
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hnew⟩

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.refine_two_nine_zero_growing_history
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem refine_two_nine_zero_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineZeroNongrowingHistory t L d) :
    TwoNineZeroGrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hmore⟩ := history
  have hnew := refine_eleven_seven_twelve_nine_growing_history (t-1) K e hmore
  exact ⟨hp,hL,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,hports,hprefix2,hcases,hnew⟩

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.TwoNineActualGrowingHistory
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
def TwoNineActualGrowingHistory (t L a : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,10+2*a,2+5*a] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases a 0 z r n (columnSum e K) ∧
        (a = 0 → 8 ≤ K) ∧ (K = 7 → a = 1 ∧ r = 0)

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingSecondPort.two_nine_ten_nongrowing_source
-- Source 1d64a34df91f0be8a2f39b6023508976e9653fdc.
theorem two_nine_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,9,10] s 0 0) :
    s = [1,4,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 10 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 15 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingSecondPort.one_four_fifteen_growing_impossible
-- Source 1d64a34df91f0be8a2f39b6023508976e9653fdc.
theorem one_four_fifteen_growing_impossible
    (s : List Nat) (h : OverflowTail [4,15] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 1 3 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hbound := growing_output_bounds 3 z 15 b w hz hw hy2 hv2
  omega

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingSecondPort.actual_one_four_fifteen_impossible
-- Source 1d64a34df91f0be8a2f39b6023508976e9653fdc.
theorem actual_one_four_fifteen_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,4,15]) : False := by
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
  have hz := short_forward_nongrowing 1 [4,15] (by decide) (by decide)
    one_four_fifteen_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.two_nine_twelve_nongrowing_source
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
theorem two_nine_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,9,12] s 0 0) :
    s = [1,4,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 12 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 16 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

end Actual196FourteenSourceNineReturnSlice
