import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoSevenOneFiniteBoundary

/-! Complete finite-boundary paths on the SAME actual P,H,T.
Each step is the existing exact right peel; induction uses only the source
length bound. No path enumeration or contradiction is claimed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyThreeFortyFiveSevenOneLength
open PhaseFortyOneFortyThreeSevenOneTerminalSources
open PhaseFortyTwoFortyNineSevenOneThreeCellRows
open PhaseFortyTwoFortyNineSevenOneThreeCellActual
open PhaseFortyThreeFortyFiveSevenOneTerminalSixteenLength
open PhaseFortyNineFiftyTwoHeadRows
open PhaseFortySixFiftyComplete
open PhaseFortyNineFiftySevenOneThreeCellActual
open PhaseFortyNineFiftySevenOneThreeCellExclusion
open PhaseFortyNineFiftySevenOneTerminalSources
open PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyNineFiftyTwoSevenOneResidual

open PhaseFortyNineFiftyTwoSevenOneTerminalRows


open PhaseFortyNineFiftyTwoSevenOnePrefixPeel


open PhaseFortyNineFiftyTwoSevenOneFiniteBoundary

namespace PhaseFortyNineFiftyTwoSevenOneFiniteRun

structure PeelCell where
  a : Nat
  d : Nat
  t : Nat
  next : Boundary

def BoundaryRun (s : Boundary) : List PeelCell → Boundary → Prop
  | [], e => BoundaryBounds s ∧ s=e
  | c::cs, e => BoundaryBounds s ∧
      BoundaryStep s c.next c.a c.d c.t ∧ BoundaryRun c.next cs e

def boundaryCodes (s : Boundary) : List PeelCell → List Nat
  | [] => [boundaryCode s]
  | c::cs => boundaryCode s::boundaryCodes c.next cs

structure EmptyBoundary (e : Boundary) : Prop where
  bounds : BoundaryBounds e
  sourceHigh : e.pHigh=0
  sourceLow : e.pLow=1
  middleLow : e.hLow=0
  targetLow : e.tLow=0
  reverseOutlet : e.hReverse=e.hHigh
  terminalBound : e.terminalDigit+(1+e.hHigh)+e.tHigh<10

abbrev CompletePeel (P H T : List Nat) (s : Boundary) : Prop :=
  ∃ cells : List PeelCell, ∃ e : Boundary,
    BoundaryRun s cells e ∧
    P=(cells.map PeelCell.a).reverse ∧
    H=(cells.map PeelCell.d).reverse ∧
    T=[e.terminalDigit+(1+e.hHigh)]++(cells.map PeelCell.t).reverse ∧
    cells.length=P.length ∧ e.hReverse=s.hReverse ∧ EmptyBoundary e ∧
    (∀ q : Nat, q∈boundaryCodes s cells → q<1280) ∧
    (boundaryCodes s cells).length=P.length+1

theorem boundary_run_code_bound
    (s e : Boundary) (cells : List PeelCell) (h : BoundaryRun s cells e) :
    ∀ q : Nat, q∈boundaryCodes s cells → q<1280 := by
  induction cells generalizing s with
  | nil =>
    intro q hq
    have heq : q=boundaryCode s := List.mem_singleton.mp hq
    rw [heq]
    exact boundary_code_lt s h.1
  | cons c cs ih =>
    intro q hq
    change q∈boundaryCode s::boundaryCodes c.next cs at hq
    rcases List.mem_cons.mp hq with heq | htail
    · rw [heq]
      exact boundary_code_lt s h.1
    · exact ih c.next h.2.2 q htail

theorem boundary_run_codes_length (s : Boundary) (cells : List PeelCell) :
    (boundaryCodes s cells).length=cells.length+1 := by
  induction cells generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change (boundaryCodes c.next cs).length+1=(cs.length+1)+1
    exact congrArg (fun n : Nat => n+1) (ih c.next)

private theorem prefix_state_empty_run
    (H T : List Nat) (s : Boundary) (h : PrefixState [] H T s) :
    CompletePeel [] H T s := by
  obtain ⟨hH,hT,hu,hr,hq,hv,hk,hSmall⟩ := prefix_state_empty H T s h
  have hRun : BoundaryRun s [] s := ⟨h.bounds,rfl⟩
  have hEnd : EmptyBoundary s := ⟨h.bounds,hu,hr,hq,hv,hk,hSmall⟩
  refine ⟨[],s,hRun,?_,?_,?_,rfl,rfl,hEnd,
    boundary_run_code_bound s s [] hRun,rfl⟩
  · rfl
  · simpa only [List.map_nil,List.reverse_nil] using hH
  · simpa only [List.map_nil,List.reverse_nil,List.append_nil] using hT

private theorem prefix_state_run_of_le (n : Nat) :
    ∀ (P H T : List Nat) (s : Boundary),
      PrefixState P H T s → P.length≤n → CompletePeel P H T s := by
  induction n with
  | zero =>
    intro P H T s h hlen
    have hz : P.length=0 := by omega
    have hP : P=[] := List.eq_nil_of_length_eq_zero hz
    subst P
    exact prefix_state_empty_run H T s h
  | succ n ih =>
    intro P H T s h hlen
    by_cases hPnil : P=[]
    · subst P
      exact prefix_state_empty_run H T s h
    · obtain ⟨R,K,V,a,d,t,s',hP,hH,hT,hNew,hStep,
        hRlen,hKlen,hVlen,hCode⟩ := prefix_state_right_peel P H T s h hPnil
      have hsmall : R.length≤n := by omega
      obtain ⟨cells,e,hRun,hPW,hHW,hTW,hLen,hReverse,hEnd,hCodes,hCodesLen⟩ :=
        ih R K V s' hNew hsmall
      let c : PeelCell := { a := a, d := d, t := t, next := s' }
      have hRun' : BoundaryRun s (c::cells) e :=
        ⟨h.bounds,hStep,hRun⟩
      have hLen' : (c::cells).length=P.length := by
        change cells.length+1=P.length
        exact (congrArg (fun k : Nat => k+1) hLen).trans hRlen
      have hP' : P=(cells.map PeelCell.a).reverse++[a] :=
        hP.trans (congrArg (fun X : List Nat => X++[a]) hPW)
      have hH' : H=(cells.map PeelCell.d).reverse++[d] :=
        hH.trans (congrArg (fun X : List Nat => X++[d]) hHW)
      have hT' : T=[e.terminalDigit+(1+e.hHigh)]++
          ((cells.map PeelCell.t).reverse++[t]) := by
        calc
          T=V++[t] := hT
          _=([e.terminalDigit+(1+e.hHigh)]++
              (cells.map PeelCell.t).reverse)++[t] :=
            congrArg (fun X : List Nat => X++[t]) hTW
          _=[e.terminalDigit+(1+e.hHigh)]++
              ((cells.map PeelCell.t).reverse++[t]) :=
            List.append_assoc _ _ _
      refine ⟨c::cells,e,hRun',?_,?_,?_,hLen',
        hReverse.trans hStep.reverseOutlet,hEnd,
        boundary_run_code_bound s e (c::cells) hRun',?_⟩
      · simpa only [List.map_cons,List.reverse_cons,c] using hP'
      · simpa only [List.map_cons,List.reverse_cons,c] using hH'
      · simpa only [List.map_cons,List.reverse_cons,c] using hT'
      · exact (boundary_run_codes_length s (c::cells)).trans
          (congrArg (fun k : Nat => k+1) hLen')

theorem prefix_state_complete_run
    (P H T : List Nat) (s : Boundary) (h : PrefixState P H T s) :
    CompletePeel P H T s := by
  exact prefix_state_run_of_le P.length P H T s h (Nat.le_refl _)

abbrev SamePrefixFiniteRunTrace (A D E F : List Nat) : Prop :=
  ∃ B C T P H : List Nat, ∃ b c : Nat,
    SamePrefixWitness A D E F B C T ∧
    bounded P ∧ bounded H ∧ B=P++[b] ∧ C=H++[c] ∧
    H=aligned P 1 (exitCarry B 1) ∧ b/10=exitCarry B 1 ∧
    FourTerminalRows b c (exitCarry P 1) (exitCarry B 1)
      (exitCarry C 0) (exitCarry T 0) ∧
    exitCarry P 1≤1 ∧ exitCarry B 1≤1 ∧ exitCarry T 0≤1 ∧
    b=2+4*exitCarry P 1+2*exitCarry T 0+10*exitCarry B 1 ∧
    c=4+9*exitCarry P 1+4*exitCarry T 0 ∧
    exitCarry C 0=exitCarry P 1 ∧
    exitCarry P.reverse (exitCarry B 1)=0 ∧
    exitCarry T.reverse 1=0 ∧
    T=paddedScan H 0 (exitCarry P 1)
      (1+exitCarry H.reverse (exitCarry P 1))
      (4-exitCarry P 1+4*exitCarry T 0) ∧
    P.length+1=B.length ∧ H.length+1=C.length ∧
    ∃ s : Boundary, PrefixState P H T s ∧
      s.pHigh=exitCarry B 1 ∧ s.hHigh=exitCarry P 1 ∧
      s.tHigh=1 ∧
      s.terminalDigit=4-exitCarry P 1+4*exitCarry T 0+exitCarry H 0 ∧
      s.pLow=exitCarry P 1 ∧ s.hLow=exitCarry H 0 ∧
      s.tLow=exitCarry T 0 ∧
      s.hReverse=exitCarry H.reverse (exitCarry P 1) ∧
      boundaryCode s<1280 ∧ CompletePeel P H T s

theorem same_prefix_complete_run
    (A D E F : List Nat) (hPrior : SamePrefixFiniteBoundaryTrace A D E F) :
    SamePrefixFiniteRunTrace A D E F := by
  obtain ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCword,hHword,hBdiv,hRows,
    hp,hu,hv,hb,hc,hCout,hPr,hTr,hTword,hPlen,hHlen,
    s,hState,hsU,hsP,hsL,hsZ,hsR,hsQ,hsV,hsK,hCode⟩ := hPrior
  exact ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCword,hHword,hBdiv,hRows,
    hp,hu,hv,hb,hc,hCout,hPr,hTr,hTword,hPlen,hHlen,
    s,hState,hsU,hsP,hsL,hsZ,hsR,hsQ,hsV,hsK,hCode,
    prefix_state_complete_run P H T s hState⟩

theorem returning_phase39_seven_one_finite_run
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    (((( (
  (
(
(
  (
  (
  (    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneEarlyTerminalTrace Q ∧
      (((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
       ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11)))
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49])
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 45).getLastD 0=16 → 10≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        FortyNineFiftyTwoTrace Q ∧ ThreeCellPhaseFiftyRows (Q 49) (Q 50))
  ) ∧ FortyNineFiftyTwoTrace Q ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      10≤(Q 43).length)
  ) ∧ Phase49FiftyTerminalTrace (Q 49) (Q 50)
  ) ∧ FiftyOneFiftyThreeTrace Q ∧
    SamePrefixFiftyTwoTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixTerminalRowsTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixPeelTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixFiniteBoundaryTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixFiniteRunTrace (Q 49) (Q 50) (Q 51) (Q 52) := by
  have hKeep := returning_phase39_seven_one_finite_boundary Q h W hPrefix
  exact ⟨hKeep,same_prefix_complete_run
    (Q 49) (Q 50) (Q 51) (Q 52) hKeep.2⟩

#print axioms boundary_run_code_bound
#print axioms boundary_run_codes_length
#print axioms prefix_state_complete_run
#print axioms same_prefix_complete_run
#print axioms returning_phase39_seven_one_finite_run

end PhaseFortyNineFiftyTwoSevenOneFiniteRun
end UniformCapLeftTailDynamics
