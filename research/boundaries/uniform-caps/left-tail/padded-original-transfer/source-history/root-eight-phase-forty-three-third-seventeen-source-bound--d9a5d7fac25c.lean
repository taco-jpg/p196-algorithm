import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources

/-! Retain the actual leading history while separating the surviving
phase53 third17 and third18 branches. A fourth coefficient12 at phase49
forces third18 at phase53. No original occurrence or whole-D exclusion
is inferred. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyThreeSevenEightLeadingSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeThirdSeventeenSourceBound

/-- The full phase50 map makes the actual phase51 following head at least10;
the literal Leading rows then force phase53 third18. -/
theorem third_twelve_fourth_twelve_forces_eighteen
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hNhead : N.headD 0=12) :
    (Q 53).tail.tail.headD 0=18 := by
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  have hr12 : r=12 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0)
      (h49.symm.trans hWord49)
    simpa only [List.tail_cons,List.headD_cons,List.cons_append,
      List.nil_append] using hh
  have hTN : T=N := by
    have hh := congrArg (List.drop 3) (h49.symm.trans hWord49)
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hN : bounded N := by simpa only [hTN] using hT
  have hNne : N≠[] := by
    intro hNil
    simp only [hNil,List.headD_nil] at hNhead
    omega
  obtain ⟨n,D,hNword⟩ := List.exists_cons_of_ne_nil hNne
  have hn12 : n=12 := by
    simpa only [hNword,List.headD_cons] using hNhead
  subst n
  have hD : bounded D := fun y hy => hN y
    (by rw [hNword]; exact List.mem_cons_of_mem 12 hy)
  let u := exitCarry D.reverse 0
  have hu : u≤1 := exit_bound D.reverse 0 (by decide)
    (fun y hy => hD y (List.mem_reverse.mp hy))
  have hNr : exitCarry N.reverse 0=1 := by
    simp only [hNword,List.reverse_cons,exit_append,exitCarry]
    change (12+u)/10=1
    omega
  have hTr : exitCarry T.reverse 0=1 := by
    simpa only [hTN] using hNr
  have hx5 : x=5 := by
    simpa only [hr12,hTr,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hx
  have hU13 : U.headD 0=13 := by
    simpa only [hx5,Nat.reduceAdd] using hUhead
  let G := aligned D 1 0
  have hBword : B=(5+u)::G := by
    have hStep : aligned (12::D) 1 0=(5+u)::G := by
      rw [aligned_cons]
      change ((12+1)%10+(12+u)%10)::G=(5+u)::G
      have hCoeff : (12+1)%10+(12+u)%10=5+u := by omega
      rw [hCoeff]
    exact hBdef.trans
      ((congrArg (fun W : List Nat => aligned W 1 0)
        (hTN.trans hNword)).trans hStep)
  let q := exitCarry B.reverse 0
  have hq : q≤1 := exit_bound B.reverse 0 (by decide)
    (fun y hy => hB y (List.mem_reverse.mp hy))
  have hEr5 : exitCarry (5::B).reverse 0=0 := by
    simpa only [hx5] using hEr
  have hInner : eightPhase50Inner (5::B)=
      13::paddedScan B 0 0 (5+q) 8 := by
    change paddedScan (5::B) 1 0
      (7+exitCarry (5::B).reverse 0) 8=13::paddedScan B 0 0 (5+q) 8
    rw [hEr5,padded_scan_cons]
    change 13::paddedScan B 0 0 ((5+q)%10) 8=
      13::paddedScan B 0 0 (5+q) 8
    rw [Nat.mod_eq_of_lt (show 5+q<10 by omega)]
  obtain ⟨v,A,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hv13 : v=13 := by
    simpa only [hUword,List.headD_cons] using hU13
  subst v
  have hCut : paddedScan B 0 0 (5+q) 8=A++[16] := by
    have hh : 13::paddedScan B 0 0 (5+q) 8=13::(A++[16]) := by
      simpa only [hx5,hUword,hInner,List.cons_append] using hCut50
    exact (List.cons.inj hh).2
  have hAne : A≠[] := by
    intro hNil
    have hh := congrArg List.length hCut
    rw [hBword] at hh
    simp only [padded_scan_length,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hA : bounded A := fun y hy => hU y
    (by rw [hUword]; exact List.mem_cons_of_mem 13 hy)
  obtain ⟨a,E,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hE : bounded E := fun y hy => hA y
    (by rw [hAword]; exact List.mem_cons_of_mem a hy)
  have ha : a=10+u+q := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    rw [hBword,padded_scan_cons] at hh
    simp only [hAword,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    change (5+u)%10+(5+q)=a at hh
    have hm : (5+u)%10=5+u := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hh
    omega
  have hEb : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun y hy => hE y (List.mem_reverse.mp hy))
  have hAr : exitCarry A.reverse 1=1 := by
    simp only [hAword,List.reverse_cons,exit_append,exitCarry]
    change (a+exitCarry E.reverse 1)/10=1
    omega
  have hUrTail : exitCarry U.tail.reverse 1=1 := by
    simpa only [hUword,List.tail_cons] using hAr
  have hSelected : V.headD 0=18 := by
    have hh : EightLeadingRows 12 1 5 13 1 (F.headD 0) (V.headD 0)
        (exitCarry F.tail.reverse 1) := by
      simpa only [hr12,hTr,hx5,hU13,hUrTail] using hRows
    rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> omega
  simpa only [h53,List.tail_cons] using hSelected

/-- In the retained9..12 source range, actual third17 removes precisely
the fourth12 arm. The entire leading history stays an explicit premise. -/
theorem third_seventeen_fourth_at_most_eleven
    (Q : Nat → List Nat) (N : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hWord49 : Q 49=[7,8,12]++N)
    (hUpper : N.headD 0≤12)
    (hSeventeen : (Q 53).tail.tail.headD 0=17) :
    N.headD 0≤11 := by
  by_cases hTwelve : N.headD 0=12
  · have hEighteen := third_twelve_fourth_twelve_forces_eighteen
      Q N hLeading hWord49 hTwelve
    omega
  · omega

#print axioms third_twelve_fourth_twelve_forces_eighteen
#print axioms third_seventeen_fourth_at_most_eleven
end PhaseFortyThreeThirdSeventeenSourceBound
end UniformCapLeftTailDynamics
