import P196.Direct196Nongrowth.Future0001000ClockFamily
import P196.Direct196Nongrowth.FocusedTenSevenLiftHistory
import P196.Direct196Nongrowth.IncomingFutureTenNineEighth

/-!
The supplied current row and its accepted actual predecessor are coupled
to one future family.  No extra age or first-hit assumption is required.
The two finite eighth-coordinate certificates are imported unchanged.
-/
namespace P196.Direct196Nongrowth.ActualTenNineEighthBridge
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem actual196_0001000_ten_nine_seventh
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Future0001000ClockFamily.Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,9]) :
    columnSum d L 6 ∈ [0,1,4,8,9] := by
  obtain ⟨hwide,htime,_hupper,_hlower,_e,_f,_j,k,_E,F,_J,K,
      _he,_hf,_hj,hk,_z,_options,_hcase,hHistory,_hOlder⟩ :=
    FocusedTenSevenLiftHistory.actual196_history t d L hd hL
      [1,7,15,10,9,9] [10,6,9,1,17,10]
      [[9,16,11,9,7,3],[9,16,11,9,7,12]] (by decide) hcurrent
  obtain ⟨_hE,_hF,_hJ,_hK,_hezero,_hfzero,_hfoptions,_hjprefix,hprevious,
      _hEF,_hJF,hKF,hLF,_hce,_hcf,_hcj,_hck,_hback⟩ := hHistory
  have hKwide : 8 ≤ K := by omega
  have hbacktime : t - 1 + 1 = t := by omega
  obtain ⟨D,W,hD,hW,hc,hw,hlow⟩ :=
    Future0001000ClockFamily.numeric_clock_family
      196 t 8 d L hd (by omega) hclock hpal
  have hcshift : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit 196 (((t-1)+1)+i)) (D i) (W i) := by
    intro i hi
    simpa only [hbacktime] using hc i hi
  have hcurrentD :
      wordPrefix (columnSum (D 0) (W 0)) 6 = [1,7,15,10,9,9] := by
    simpa only [hD,hW] using hcurrent
  have hnot : columnSum d L 6 ∉ ([5,6] : List Nat) := by
    intro hsmall
    exact IncomingFutureTenNineEighth.numeric_no_five_six
      196 (t-1) k K hk hKwide D W hcshift hw hprevious hcurrentD
      (by simpa only [hD,hW] using hsmall) hlow
  have hwseven : ∀ i : Nat, i ≤ 6 → 7 ≤ W i := by
    intro i hi
    have h := hw i hi
    omega
  have hlowseven : ∀ i : Nat, i < 7 → columnSum (D 6) (W 6) i ≤ 9 := by
    intro i hi
    exact hlow i (by omega)
  have hfuture := FutureSixLowSeventh.numeric_future_seventh_allowed
    196 t [1,7,15,10,9,9] [0,1,4,6,8,9] (by decide)
    D W hc hwseven hcurrentD hlowseven
  have hallowed : columnSum d L 6 ∈ ([0,1,4,6,8,9] : List Nat) := by
    simpa only [hD,hW] using hfuture
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hnot hallowed ⊢
  omega

#print axioms actual196_0001000_ten_nine_seventh
end P196.Direct196Nongrowth.ActualTenNineEighthBridge
