import P196.Direct196Nongrowth.Future0001000ClockFamily
import P196.Direct196Nongrowth.IncomingFutureElevenNinth
import P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory

/-! Two actual196 current8 exclusions under the original0001000 clock.
The supplied canonical current row and the accepted SAME predecessor
are retained. Generic incoming/future ninth exclusions are prerequisites. -/
namespace P196.Direct196Nongrowth.ActualElevenNinthBridge
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem actual_eleven_family_nine
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (p s z : List Nat) (options : List (List Nat))
    (hp : (p,s,z,options) ∈ FocusedElevenIncomingClock0000111.focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (k : Nat → Nat) (K : Nat) (D : Nat → Nat → Nat) (W : Nat → Nat),
      Canonical (orbit 196 (t-1)) k K ∧
      9 ≤ K ∧ wordPrefix (columnSum k K) 6 = s ∧
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit 196 (t+i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → 9 ≤ W i) ∧
      (∀ i : Nat, i < 9 → columnSum (D 6) (W 6) i ≤ 9) ∧
      t - 1 + 1 = t := by
  obtain ⟨hwide,htime,_hupper,_hlower,_h,_a,_b,_c,_e,_f,_j,k,
      _H,_A,_B,_C,_E,F,_J,K,_hh,_ha,_hb,_hc,_he,_hf,_hj,hk,
      hHistory,_hOlder⟩ :=
    FocusedElevenSevenLiftHistory.actual196_history
      t d L hd hL p s z options hp hcurrent
  obtain ⟨_hA,_hB,_hC,_hE,_hF,_hJ,_hK,
      _haPrefix,_hbPrefix,_hcPrefix,_hePrefix,_hfOptions,_hjPrefix,hprevious,
      _hAF,_hBF,_hCF,_hEF,_hJF,hKF,hLF,
      _hca,_hcb,_hcc,_hce,_hcf,_hcj,_hck,_hback⟩ := hHistory
  have hKwide : 9 ≤ K := by omega
  have hbacktime : t - 1 + 1 = t := by omega
  obtain ⟨D,W,hD,hW,hc,hw,hlow⟩ :=
    Future0001000ClockFamily.numeric_clock_family
      196 t 9 d L hd (by omega) hclock hpal
  exact ⟨k,K,D,W,hk,hKwide,hprevious,hD,hW,hc,hw,hlow,hbacktime⟩

theorem actual196_0001000_no_eleven_five_thirteen_six
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 8 = [1,7,15,11,4,5,13,6]) :
    False := by
  have hcurrent6 : wordPrefix (columnSum d L) 6 = [1,7,15,11,4,5] := by
    have hh := congrArg (fun w : List Nat => w.take 6) hcurrent
    change wordPrefix (columnSum d L) 6 = [1,7,15,11,4,5] at hh
    exact hh
  obtain ⟨k,K,D,W,hk,hKwide,hprevious,hD,hW,hc,hw,hlow,hbacktime⟩ :=
    actual_eleven_family_nine t d L hd hL hclock hpal
      [1,7,15,11,4,5] [10,6,9,2,2,3] [9,16,11,9,11,10]
      [[18,16,13,5,15,4],[18,16,13,5,15,13]] (by decide) hcurrent6
  have hcshift : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit 196 (((t-1)+1)+i)) (D i) (W i) := by
    intro i hi
    simpa only [hbacktime] using hc i hi
  have hcurrentD : wordPrefix (columnSum (D 0) (W 0)) 8 =
      [1,7,15,11,4,5,13,6] := by
    simpa only [hD,hW] using hcurrent
  exact IncomingFutureElevenNinth.numeric_no_eleven_five_thirteen_six
    196 (t-1) k K hk hKwide D W hcshift hw hprevious hcurrentD hlow

theorem actual196_0001000_no_eleven_six_six_four
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 8 = [1,7,15,11,4,6,6,4]) :
    False := by
  have hcurrent6 : wordPrefix (columnSum d L) 6 = [1,7,15,11,4,6] := by
    have hh := congrArg (fun w : List Nat => w.take 6) hcurrent
    change wordPrefix (columnSum d L) 6 = [1,7,15,11,4,6] at hh
    exact hh
  obtain ⟨k,K,D,W,hk,hKwide,hprevious,hD,hW,hc,hw,hlow,hbacktime⟩ :=
    actual_eleven_family_nine t d L hd hL hclock hpal
      [1,7,15,11,4,6] [10,6,9,2,2,4] [9,16,11,9,11,11]
      [[18,16,13,5,15,5],[18,16,13,5,15,14]] (by decide) hcurrent6
  have hcshift : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit 196 (((t-1)+1)+i)) (D i) (W i) := by
    intro i hi
    simpa only [hbacktime] using hc i hi
  have hcurrentD : wordPrefix (columnSum (D 0) (W 0)) 8 =
      [1,7,15,11,4,6,6,4] := by
    simpa only [hD,hW] using hcurrent
  exact IncomingFutureElevenNinth.numeric_no_eleven_six_six_four
    196 (t-1) k K hk hKwide D W hcshift hw hprevious hcurrentD hlow

#print axioms actual196_0001000_no_eleven_five_thirteen_six
#print axioms actual196_0001000_no_eleven_six_six_four
end P196.Direct196Nongrowth.ActualElevenNinthBridge
