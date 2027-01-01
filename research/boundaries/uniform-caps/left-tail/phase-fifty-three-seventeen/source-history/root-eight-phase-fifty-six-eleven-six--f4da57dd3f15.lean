import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact phase56 target-head11 attachment. The SAME source state6,
source reverse outlet0 and complete map force source head6/following0.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftySixElevenSix

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem lower_five (d : Nat) (h : 6≤d+1) : 5≤d := by omega

private theorem first_six (d s u : Nat)
    (hd : 5≤d) (hs : s≤1) (hu : u≤1)
    (hr : (d+s)/10=0)
    (he : ((d%10+(d+s)%10)+1)%10+7+
      ((d%10+(d+s)%10+u)/10)=11) : d=6 ∧ s=0 := by
  have hdCases : d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  rcases hdCases with rfl|rfl|rfl|rfl|rfl <;>
    rcases hsCases with rfl|rfl <;> rcases huCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem twelve_bit (u : Nat) (hu : u≤1) :
    (12+u)/10=1 ∧ (12+u)%10=2+u := by omega

theorem phase56_eleven_source_six (D E1 : List Nat)
    (hD : bounded D) (hDI : bounded (aligned D 0 0))
    (hState : Terminal16State (D++[10]) 6)
    (hReverse : exitCarry D.reverse 0=0)
    (hMap : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=11::(E1++[16])) :
    ∃ D1, D=6::D1 ∧ bounded D1 ∧ bounded (aligned D1 0 0) ∧
      exitCarry D1.reverse 0=0 ∧
      Terminal16State (D1++[10]) 0 ∧
      paddedScan (aligned D1 0 0) 1 0
        (2+exitCarry (aligned D1 0 0).reverse 0) 8=E1++[16] := by
  have hDne : D≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,hn,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  obtain ⟨d,D1,hWord⟩ := List.exists_cons_of_ne_nil hDne
  have hD1 : bounded D1 := fun x hx => hD x
    (by rw [hWord]; exact List.mem_cons_of_mem d hx)
  have hs := reverse_bit D1 0 hD1 (by decide)
  have hd5 : 5≤d := lower_five d
    (by simpa only [hWord,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (D++[10]) 6 hState).1)
  have hQuot : (d+exitCarry D1.reverse 0)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hReverse
  let g := d%10+(d+exitCarry D1.reverse 0)%10
  let G := aligned D1 (d/10) 0
  have hImage : aligned D 0 0=g::G := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun x hx => hDI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  have hu := reverse_bit G 0 hG (by decide)
  have hPort : exitCarry (aligned D 0 0).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : (g+1)%10+7+(g+exitCarry G.reverse 0)/10=11 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hPort,hImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  obtain ⟨hd6,hD1zero⟩ :=
    first_six d (exitCarry D1.reverse 0) (exitCarry G.reverse 0)
      hd5 hs hu hQuot (by simpa only [g] using hFirst)
  have hD6 : D=6::D1 := by simpa only [hd6] using hWord
  have hImageTwelve : aligned D 0 0=12::aligned D1 0 0 := by
    rw [hD6,aligned_cons,hD1zero] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJ : bounded (aligned D1 0 0) := fun x hx => hDI x
    (by rw [hImageTwelve]; exact List.mem_cons_of_mem 12 hx)
  have hJbit := reverse_bit (aligned D1 0 0) 0 hJ (by decide)
  have hTwelve := twelve_bit (exitCarry (aligned D1 0 0).reverse 0) hJbit
  have hImageOne : exitCarry (aligned D 0 0).reverse 0=1 := by
    rw [hImageTwelve,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using hTwelve.1
  have hCut : paddedScan (aligned D1 0 0) 1 0
      (2+exitCarry (aligned D1 0 0).reverse 0) 8=E1++[16] := by
    have hh := hMap
    rw [hImageOne,hImageTwelve,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hTwelve.2] using ht
  have hD1state : Terminal16State (D1++[10]) 0 :=
    terminal16_normal_step (D1++[10]) 6 6
      (by simpa only [hD6,List.cons_append] using hState)
      (by decide) (by decide)
  exact ⟨D1,hD6,hD1,hJ,hD1zero,hD1state,hCut⟩

#print axioms phase56_eleven_source_six
end PhaseFiftySixElevenSix
end UniformCapLeftTailDynamics
