import P196.Actual196FourteenSourceNineReturnSlice04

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

-- Existing declaration: P196.Actual196AZeroElevenSevenHistory.refine_two_nine_zero_nongrowing_history
-- Source 28e480f6bbc2307c63559e4ef6febddb4dfba0d9.
theorem refine_two_nine_zero_nongrowing_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L 0 d) :
    TwoNineZeroNongrowingHistory t L d := by
  obtain ⟨hp,_hL,e,K,he,hKL,_hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,_hcenter⟩ := history
  have hK8 : 8 ≤ K := hzeroWidth rfl
  have hp0 : wordPrefix (columnSum d L) 4 = [2,9,10,2] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hp
  have hprefix4 : wordPrefix (columnSum e K) 4 = [11,7,12,9] := by
    rcases hcases with hzero | hone
    · simpa only [Nat.mul_zero,Nat.add_zero] using hzero.2.2.2.2.1
    · have hbad : (0 : Nat) = 1 := hone.1
      omega
  have hnew := actual_eleven_seven_twelve_nine_nongrowing_history
    (t-1) K e hK8 he hprefix4
  exact ⟨hp0,by omega,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hnew⟩

-- Existing declaration: P196.Actual196AZeroElevenSevenHistory.actual_two_nine_zero_nongrowing_history
-- Source 28e480f6bbc2307c63559e4ef6febddb4dfba0d9.
theorem actual_two_nine_zero_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10,2]) :
    TwoNineZeroNongrowingHistory t L d := by
  have hp0 : wordPrefix (columnSum d L) 4 = [2,9,10+2*0,2+5*0] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hp
  have hprior := actual_two_nine_shape_growing_history t L 0 d hL
    (by decide) hd hp0
  exact refine_two_nine_zero_nongrowing_history t L d hprior

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.actual_two_nine_zero_growing_history
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem actual_two_nine_zero_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10,2]) :
    TwoNineZeroGrowingHistory t L d := by
  exact refine_two_nine_zero_growing_history t L d
    (actual_two_nine_zero_nongrowing_history t L d hL hd hp)

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.actual_two_nine_ten_two_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem actual_two_nine_ten_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10,2]) : False := by
  exact two_nine_zero_growing_history_impossible t L d
    (actual_two_nine_zero_growing_history t L d hL hd hp)

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.TwoSixteenFifteenRestrictedHistory
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
def TwoSixteenFifteenRestrictedHistory
    (t L z r : Nat) (d : Nat → Nat) : Prop :=
  z = 0 ∧ r = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,8,7,9]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.FiveThirteenTwelvePlusRestrictedHistory
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
def FiveThirteenTwelvePlusRestrictedHistory
    (t L z r : Nat) (d : Nat → Nat) : Prop :=
  z = 0 ∧ r = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,16,15+2*z,9+5*z+3*r] ∧
      TwoSixteenFifteenRestrictedHistory (t-1) K z r e

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.ElevenSevenFivePlusRestrictedHistory
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
def ElevenSevenFivePlusRestrictedHistory
    (t L z r : Nat) (d : Nat → Nat) : Prop :=
  z = 0 ∧ r = 0 ∧
    wordPrefix (columnSum d L) 4 = [11,7,5+9*z,2+9*r] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,13,12+4*z,10*z+5*r] ∧
      FiveThirteenTwelvePlusRestrictedHistory (t-1) K z r e

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.TwoNineOneRestrictedHistory
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
def TwoNineOneRestrictedHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,12,7] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases 1 0 z r n (columnSum e K) ∧
        ((1 : Nat) = 0 → 8 ≤ K) ∧ (K = 7 → (1 : Nat) = 1 ∧ r = 0) ∧
        ElevenSevenFivePlusRestrictedHistory (t-1) K z r e

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.one_eight_seven_nine_width_six
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem one_eight_seven_nine_width_six
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 4 = [1,8,7,9]) : 6 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 8 at h1
  change q 2 = 7 at h2
  change q 3 = 9 at h3
  by_cases hsmall : 6 ≤ L
  · exact hsmall
  · exfalso
    have hcases : L = 4 ∨ L = 5 := by omega
    have hs := ha.2.2.2.1 1 (by omega)
    rcases hcases with hfour | hfive
    · have heq : q 1 = q 2 := by simpa only [hfour] using hs
      omega
    · have heq : q 1 = q 3 := by simpa only [hfive] using hs
      omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.OneEightSevenNineGrowingPorts
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
def OneEightSevenNineGrowingPorts
    (q : Nat → Nat) (K p u v n : Nat) : Prop :=
  p < 2 ∧ u < 2 ∧ v < 2 ∧ n < 2 ∧
    (u ≤ p ∧ u ≤ v) ∧
    (p = DecimalDigits.carry q (K-1) ∧
      u = DecimalDigits.carry q (K-2) ∧
      v = DecimalDigits.carry q (K-3) ∧
      n = DecimalDigits.carry q (K-4)) ∧
    (DecimalDigits.carry q K = 1 ∧
      DecimalDigits.carry q 1 = 1 ∧
      DecimalDigits.carry q 2 = p ∧
      DecimalDigits.carry q 3 = u ∧
      DecimalDigits.carry q 4 = v) ∧
    (SevenColumn.carry 10 p = 1 ∧
      SevenColumn.carry (7+9*p) u = p ∧
      SevenColumn.carry (9*u) v = u ∧
      SevenColumn.carry (9+9*v) n = v) ∧
    wordPrefix q 4 = [10,7+9*p,9*u,9+9*v]

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.OneEightSevenNineActualGrowingHistory
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
def OneEightSevenNineActualGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 4 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ∃ p u v n, OneEightSevenNineGrowingPorts (columnSum e K) K p u v n

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.growing_prefix_frame
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem growing_prefix_frame
    (v : Nat) (p : List Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    q 0 = overflowFirst v ∧
      OverflowTail p (segment q 1 p.length) (overflowFirst v)
        (SevenColumn.carry (overflowFirst v) 0) 1 := by
  have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 p.length)
    (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = overflowFirst v := heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 p.length = p at hrest
  rw [hrest,hzero] at htail
  exact ⟨hzero,htail⟩

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.growing_equal_balance
-- Source 5a13357eb33ca2af48a9f0de2852a4c12aec2d88.
theorem growing_equal_balance (A p a z r : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : carry a r = z) :
    a = 9*z ∧ carry a p = z ∧ z ≤ p := by
  have _hp_preserved := hp
  have hprev := Nat.mod_add_div (A+9*p+z) 10
  have hsource := Nat.mod_add_div (a+p) 10
  have hreverse_sum := Nat.mod_add_div (a+r) 10
  simp only [SevenColumn.carry] at hy hreverse
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hprev
  rw [hreverse] at hreverse_sum
  have hbit : z ≤ p := by omega
  have heq : a = 9*z := by omega
  have hcarry : carry a p = z := by
    simp only [SevenColumn.carry]
    omega
  exact ⟨heq,hcarry,hbit⟩

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.growing_actual_equal_balance
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem growing_actual_equal_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A) :
    q i = 9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (K-i) ≤ p := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A = SevenColumn.lowDigit (q i) p +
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
  obtain ⟨hsource,hnext,horder⟩ := growing_equal_balance A p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_,horder⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.zero_nine_growing_terminal_source
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem zero_nine_growing_terminal_source
    (u v a n : Nat) (hu : u < 2) (hv : v < 2)
    (ha : a < 19) (hn : n < 2)
    (hy : SevenColumn.carry (9*u) v = u)
    (he : 9 = SevenColumn.lowDigit a u + SevenColumn.lowDigit (9*u) v)
    (hr : SevenColumn.carry a n = v) :
    a = 9+9*v ∧ SevenColumn.carry a u = v ∧ u ≤ v := by
  have hlow := Nat.mod_add_div (a+u) 10
  have hhigh := Nat.mod_add_div (a+n) 10
  have hu' : u = 0 ∨ u = 1 := by omega
  have hv' : v = 0 ∨ v = 1 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  refine ⟨?_,?_,?_⟩ <;>
    rcases hu' with rfl | rfl <;>
    rcases hv' with rfl | rfl <;>
    rcases hn' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.one_eight_seven_nine_growing_source
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem one_eight_seven_nine_growing_source
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [1,8,7,9]) :
    ∃ p u v n, OneEightSevenNineGrowingPorts q K p u v n := by
  obtain ⟨hfirst,_htail⟩ := growing_prefix_frame 1 [8,7,9] q K ha
    (by change 4 ≤ K; exact hK) ho hp
  have h0 : q 0 = 10 := by simpa [overflowFirst] using hfirst
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let u := DecimalDigits.carry q (K-2)
  let v := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hubit : u < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [u]
    omega
  have hvbit : v < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [v]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 8 at he1
  change nextColumns q K 2 = 7 at he2
  change nextColumns q K 3 = 9 at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 1 7 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 7+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  obtain ⟨h2,hc3,hup⟩ := growing_actual_equal_balance q K 2 7 p ha
    (by decide) (by omega) ho hpbit h1 hc2 hupper2 he2
  change q 2 = 9*u at h2
  change DecimalDigits.carry q 3 = u at hc3
  change u ≤ p at hup
  have hi12 : K-1-1 = K-2 := by omega
  have hrev2 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [hi12,h1] at hrev2
  have hr2 : SevenColumn.carry (7+9*p) u = p := by
    exact hrev2.symm
  have hi23 : K-1-2 = K-3 := by omega
  have hrev3 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23,h2] at hrev3
  have hr3 : SevenColumn.carry (9*u) v = u := by
    exact hrev3.symm
  have hi34 : K-1-3 = K-4 := by omega
  have hrev4 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hrev4
  have hr4 : SevenColumn.carry (q 3) n = v := by
    exact hrev4.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi23,h2] at hdelay
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at hemit
  change 9 = SevenColumn.lowDigit (q 3) u +
    SevenColumn.lowDigit (9*u) v at hemit
  have hq3 : q 3 < 19 := by
    have hb := ha.2.2.1 3 (by omega)
    omega
  obtain ⟨h3,hlow4,huv⟩ := zero_nine_growing_terminal_source
    u v (q 3) n hubit hvbit hq3 hnbit hr3 hemit hr4
  have hc4 : DecimalDigits.carry q 4 = v := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = v
    rw [hc3]
    exact hlow4
  have hr1 : SevenColumn.carry 10 p = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hr4' : SevenColumn.carry (9+9*v) n = v := by
    rw [← h3]
    exact hr4
  have hprefix : wordPrefix q 4 = [10,7+9*p,9*u,9+9*v] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨p,u,v,n,hpbit,hubit,hvbit,hnbit,⟨hup,huv⟩,
    ⟨rfl,rfl,rfl,rfl⟩,⟨ho,hc1,hc2,hc3,hc4⟩,⟨hr1,hr2,hr3,hr4'⟩,hprefix⟩

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_one_eight_seven_nine_growing_history
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_one_eight_seven_nine_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,7,9]) :
    OneEightSevenNineActualGrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨p,u,v,n,hports⟩ := one_eight_seven_nine_growing_source q K hadm
    (by omega) ho hip
  exact ⟨e,K,he,hKL,by omega,hwidth,hcols,p,u,v,n,hports⟩

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.nongrowing_eighteen_upper_one_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem nongrowing_eighteen_upper_one_impossible
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 18 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) : False := by
  have hlow := Nat.mod_add_div a 10
  have hhigh := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
  omega

end Actual196FourteenSourceNineReturnSlice
