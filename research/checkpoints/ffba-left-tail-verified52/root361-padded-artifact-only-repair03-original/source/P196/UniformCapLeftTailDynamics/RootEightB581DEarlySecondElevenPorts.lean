import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact phase32/34 port forcing from complete maps alone.
The phase35 second coefficient11 forces both earlier following ports zero.
No phase35 following carry or phase38--44 map is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DEarlySecondElevenPorts

private theorem word_of_nonzero_head (X : List Nat) (k : Nat)
    (hk : k≠0) (h : X.headD 0=k) : X=k::X.tail := by
  cases X with
  | nil =>
    have hh : (0 : Nat)=k := by simpa only [List.headD_nil] using h
    exact False.elim (hk hh.symm)
  | cons x A =>
    have hh : x=k := by simpa only [List.headD_cons] using h
    exact congrArg (fun y : Nat => y::A) hh


/-- The complete32/34 maps force the two forbidden zero ports before
any later LOW guard, following35 condition, or terminal-state refinement. -/
theorem phase32_phase34_second_eleven_zero_ports
    (W V P : List Nat)
    (hW : bounded W.tail) (hV : bounded V.tail)
    (hImage32 : bounded (aligned W.tail 1 0))
    (hImage34 : bounded (aligned V.tail 0 1))
    (hWHead : W.tail.headD 0=16)
    (hPHead : P.tail.headD 0=11)
    (hVZero : exitCarry V.tail.reverse 1=0)
    (hMap32 : paddedScan (aligned W.tail 1 0) 0 0
      (3+exitCarry (aligned W.tail 1 0).reverse 0) 8=V.tail++[16])
    (hMap34 : paddedScan (aligned V.tail 0 1) 1 1
      (5+exitCarry V.tail.reverse 1+exitCarry (aligned V.tail 0 1).reverse 1) 4=
        P.tail++[10]) :
    exitCarry W.tail.tail.reverse 0=0 ∧
      exitCarry V.tail.tail.reverse 1=0 := by
  let W0 := W.tail
  let V0 := V.tail
  let P0 := P.tail
  let A := W.tail.tail
  let B := V.tail.tail
  let C := P.tail.tail
  have hWWord : W0=16::A := word_of_nonzero_head W.tail 16 (by decide) hWHead
  have hPWord : P0=11::C := word_of_nonzero_head P.tail 11 (by decide) hPHead
  have hA : bounded A := fun n hn =>
    hW n (List.mem_of_mem_tail hn)
  have hB : bounded B := fun n hn =>
    hV n (List.mem_of_mem_tail hn)
  let r := exitCarry A.reverse 0
  let s := exitCarry B.reverse 1
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hs : s≤1 := exit_bound B.reverse 1 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  let JA := aligned A 1 0
  have hMod16 : (16+r)%10=6+r := by omega
  have hSum16 : 7+(6+r)=13+r := by omega
  have hImageW : aligned W0 1 0=(13+r)::JA := by
    simpa only [r,JA,hMod16,hSum16,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 0) hWWord).trans
        (aligned_cons 16 A 1 0)
  have hJA : bounded JA := fun n hn =>
    hImage32 n
      (by change n∈aligned W0 1 0; rw [hImageW]; exact List.mem_cons_of_mem (13+r) hn)
  let qA := exitCarry JA.reverse 0
  have hqA : qA≤1 := exit_bound JA.reverse 0 (by decide)
    (fun n hn => hJA n (List.mem_reverse.mp hn))
  have hImageWReverse : exitCarry (aligned W0 1 0).reverse 0=1 := by
    have hh : (13+r+qA)/10=1 := by omega
    simpa only [hImageW,List.reverse_cons,exit_append,exitCarry,qA] using hh
  have hMod13 : (13+r)%10=3+r := by omega
  have hDiv13 : (13+r)/10=1 := by omega
  have hHead32 : (13+r)%10+4=7+r := by omega
  have hCons32 : (7+r)::paddedScan JA 1 0 ((13+r+qA)%10) 8=V0++[16] := by
    have hh := hMap32
    change paddedScan (aligned W0 1 0) 0 0
      (3+exitCarry (aligned W0 1 0).reverse 0) 8=V0++[16] at hh
    rw [hImageWReverse,hImageW,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceAdd,hHead32,hDiv13,qA] using hh
  have hVNe : V0≠[] := by
    intro hNil
    have hh := congrArg (fun X : List Nat => X.headD 0) hCons32
    have hBad : 7+r=16 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    omega
  have hVHead : V0.headD 0=7+r := by
    obtain ⟨v,F,hVF⟩ := List.exists_cons_of_ne_nil hVNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hCons32
    simpa only [hVF,List.cons_append,List.headD_cons] using hh.symm
  have hVWord : V0=(7+r)::B :=
    word_of_nonzero_head V0 (7+r) (by omega) hVHead
  let JB := aligned B 0 1
  have hVMod : (7+r)%10=7+r := by omega
  have hVBMod : (7+r+s)%10=7+r+s := by omega
  have hVDiv : (7+r)/10=0 := by omega
  have hVSum : (7+r)+(7+r+s)=14+2*r+s := by omega
  have hImageV : aligned V0 0 1=(14+2*r+s)::JB := by
    simpa only [Nat.add_zero,hVMod,hVBMod,hVDiv,hVSum,s,JB] using
      (congrArg (fun X : List Nat => aligned X 0 1) hVWord).trans
        (aligned_cons (7+r) B 0 1)
  have hJB : bounded JB := fun n hn =>
    hImage34 n
      (by change n∈aligned V0 0 1; rw [hImageV]; exact List.mem_cons_of_mem (14+2*r+s) hn)
  let qB := exitCarry JB.reverse 1
  have hqB : qB≤1 := exit_bound JB.reverse 1 (by decide)
    (fun n hn => hJB n (List.mem_reverse.mp hn))
  have hImageVReverse : exitCarry (aligned V0 0 1).reverse 1=1 := by
    have hh : (14+2*r+s+qB)/10=1 := by omega
    simpa only [hImageV,List.reverse_cons,exit_append,exitCarry,qB] using hh
  have hVZeroLocal : exitCarry V0.reverse 1=0 := hVZero
  have hHead34 : (14+2*r+s+1)%10+6=11+2*r+s := by omega
  have hPorts : r=0 ∧ s=0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap34
    change (paddedScan (aligned V0 0 1) 1 1
      (5+exitCarry V0.reverse 1+exitCarry (aligned V0 0 1).reverse 1) 4).headD 0=
        (P0++[10]).headD 0 at hh
    rw [hVZeroLocal,hImageVReverse,hImageV,padded_scan_cons,hPWord] at hh
    simp only [Nat.add_zero,Nat.reduceAdd,List.cons_append,List.headD_cons,hHead34] at hh
    constructor <;> omega
  exact hPorts

end B581DEarlySecondElevenPorts
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DEarlySecondElevenPorts.phase32_phase34_second_eleven_zero_ports
