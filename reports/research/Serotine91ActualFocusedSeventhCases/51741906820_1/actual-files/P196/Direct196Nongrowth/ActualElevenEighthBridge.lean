import P196.Direct196Nongrowth.Future0001000ClockFamily
import P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory
import P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds
import P196.Direct196Nongrowth.IncomingFutureElevenEighth

/-!
The actual current row and its accepted canonical predecessor are coupled
to one future family. The imported finite eighth-coordinate obstructions
remove one additional seventh coefficient in each of the two Eleven cases.
No extra age or first-hit assumption is introduced.
-/
namespace P196.Direct196Nongrowth.ActualElevenEighthBridge
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem actual_eleven_family
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (p s z : List Nat) (options : List (List Nat))
    (hp : (p,s,z,options) ∈ FocusedElevenIncomingClock0000111.focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (k : Nat → Nat) (K : Nat) (D : Nat → Nat → Nat) (W : Nat → Nat),
      Canonical (orbit 196 (t-1)) k K ∧
      8 ≤ K ∧ wordPrefix (columnSum k K) 6 = s ∧
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit 196 (t+i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → 8 ≤ W i) ∧
      (∀ i : Nat, i < 8 → columnSum (D 6) (W 6) i ≤ 9) ∧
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
  have hKwide : 8 ≤ K := by omega
  have hbacktime : t - 1 + 1 = t := by omega
  obtain ⟨D,W,hD,hW,hc,hw,hlow⟩ :=
    Future0001000ClockFamily.numeric_clock_family
      196 t 8 d L hd (by omega) hclock hpal
  exact ⟨k,K,D,W,hk,hKwide,hprevious,hD,hW,hc,hw,hlow,hbacktime⟩

private theorem future_allowed_from_eight
    (n t : Nat) (p allowed : List Nat)
    (hcase : (p,allowed) ∈ FutureSixLowSeventh.futureCases)
    (D : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 → Canonical (orbit n (t+i)) (D i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hp : wordPrefix (columnSum (D 0) (W 0)) 6 = p)
    (hlow : ∀ i : Nat, i < 8 → columnSum (D 6) (W 6) i ≤ 9) :
    columnSum (D 0) (W 0) 6 ∈ allowed := by
  have hwseven : ∀ i : Nat, i ≤ 6 → 7 ≤ W i := by
    intro i hi
    have h := hw i hi
    omega
  have hlowseven : ∀ i : Nat, i < 7 → columnSum (D 6) (W 6) i ≤ 9 := by
    intro i hi
    exact hlow i (by omega)
  exact FutureSixLowSeventh.numeric_future_seventh_allowed
    n t p allowed hcase D W hc hwseven hp hlowseven

theorem actual196_0001000_eleven_five_seventh
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,11,4,5]) :
    columnSum d L 6 ∈ [3,4,5,6,9,12,13] := by
  obtain ⟨k,K,D,W,hk,hKwide,hprevious,hD,hW,hc,hw,hlow,hbacktime⟩ :=
    actual_eleven_family t d L hd hL hclock hpal
      [1,7,15,11,4,5] [10,6,9,2,2,3] [9,16,11,9,11,10]
      [[18,16,13,5,15,4],[18,16,13,5,15,13]] (by decide) hcurrent
  have hcshift : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit 196 (((t-1)+1)+i)) (D i) (W i) := by
    intro i hi
    simpa only [hbacktime] using hc i hi
  have hcurrentD :
      wordPrefix (columnSum (D 0) (W 0)) 6 = [1,7,15,11,4,5] := by
    simpa only [hD,hW] using hcurrent
  have hnot : columnSum d L 6 ≠ 7 := by
    intro hs
    exact IncomingFutureElevenEighth.numeric_no_seven
      196 (t-1) k K hk hKwide D W hcshift hw hprevious hcurrentD
      (by simpa only [hD,hW] using hs) hlow
  have hin := FocusedIncomingSeventhTerminalBounds.actual196_eleven_bounds
    t d L hd hL [1,7,15,11,4,5] [10,6,9,2,2,3] [9,16,11,9,11,10]
    [[18,16,13,5,15,4],[18,16,13,5,15,13]] (by decide) hcurrent
  have hbounds : 3 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 13 := by
    simpa [FocusedIncomingSeventhTerminalBounds.SeventhBounds] using hin
  have hfuture := future_allowed_from_eight
    196 t [1,7,15,11,4,5] [0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18] (by decide)
    D W hc hw hcurrentD hlow
  have hallowed : columnSum d L 6 ∈ ([0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18] : List Nat) := by
    simpa only [hD,hW] using hfuture
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hallowed ⊢
  omega

theorem actual196_0001000_eleven_six_seventh
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,11,4,6]) :
    columnSum d L 6 ∈ [5,6,7,8,9] := by
  obtain ⟨k,K,D,W,hk,hKwide,hprevious,hD,hW,hc,hw,hlow,hbacktime⟩ :=
    actual_eleven_family t d L hd hL hclock hpal
      [1,7,15,11,4,6] [10,6,9,2,2,4] [9,16,11,9,11,11]
      [[18,16,13,5,15,5],[18,16,13,5,15,14]] (by decide) hcurrent
  have hcshift : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit 196 (((t-1)+1)+i)) (D i) (W i) := by
    intro i hi
    simpa only [hbacktime] using hc i hi
  have hcurrentD :
      wordPrefix (columnSum (D 0) (W 0)) 6 = [1,7,15,11,4,6] := by
    simpa only [hD,hW] using hcurrent
  have hnot : columnSum d L 6 ≠ 14 := by
    intro hs
    exact IncomingFutureElevenEighth.numeric_no_fourteen
      196 (t-1) k K hk hKwide D W hcshift hw hprevious hcurrentD
      (by simpa only [hD,hW] using hs) hlow
  have hin := FocusedIncomingSeventhTerminalBounds.actual196_eleven_bounds
    t d L hd hL [1,7,15,11,4,6] [10,6,9,2,2,4] [9,16,11,9,11,11]
    [[18,16,13,5,15,5],[18,16,13,5,15,14]] (by decide) hcurrent
  have hbounds : 5 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 14 := by
    simpa [FocusedIncomingSeventhTerminalBounds.SeventhBounds] using hin
  have hfuture := future_allowed_from_eight
    196 t [1,7,15,11,4,6] [2,3,4,5,6,7,8,9,14,15,16,17,18] (by decide)
    D W hc hw hcurrentD hlow
  have hallowed : columnSum d L 6 ∈ ([2,3,4,5,6,7,8,9,14,15,16,17,18] : List Nat) := by
    simpa only [hD,hW] using hfuture
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hallowed ⊢
  omega

#print axioms actual196_0001000_eleven_five_seventh
#print axioms actual196_0001000_eleven_six_seventh
end P196.Direct196Nongrowth.ActualElevenEighthBridge
