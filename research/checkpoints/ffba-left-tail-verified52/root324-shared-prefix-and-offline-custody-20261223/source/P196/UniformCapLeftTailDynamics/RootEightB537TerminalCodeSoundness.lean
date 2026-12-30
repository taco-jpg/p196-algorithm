import P196.UniformCapLeftTailDynamics.RootEightB537TerminalCodeLanguage
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Soundness of the finite terminal code language from the literal
terminal16 witness. Code0 retains p=i=0 with reflected source carry1;
it does not assert a natural balance for that residual.
The final [10,13,16] border remains fixed throughout the proof.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseTwentyTwentyFourSixTenSourcePeeling
open B537TerminalCodeLanguage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537TerminalCodeSoundness

abbrev TerminalCodeState (U : List Nat) (q : Nat) : Prop :=
  ∃ F i p, bounded F ∧ i≤1 ∧ p+i+1=q+exitCarry F.reverse 0 ∧
    U++[16]=phase38Scan F i p

theorem terminal_code_state_of_terminal16
    (U : List Nat) (b : Nat) (hState : Terminal16State U b) :
    TerminalCodeState U (b+1) := by
  obtain ⟨F,i,p,hF,hi,hBalance,hMap⟩ := hState
  exact ⟨F,i,p,hF,hi,by omega,hMap⟩

theorem terminal_code_state_step
    (x : Nat) (U : List Nat) (q : Nat)
    (hState : TerminalCodeState (x::U) q) :
    ∃ k, k≤11 ∧ TerminalCodeStep q x k ∧ TerminalCodeState U k := by
  obtain ⟨F,i,p,hF,hi,hBalance,hMap⟩ := hState
  have hNonempty : U++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hScan : phase38Scan F i p=x::(U++[16]) := by
    simpa only [List.cons_append] using hMap.symm
  obtain ⟨a,A,hShape,ha,hA,hNextInlet,hReverse,hHead,hCut⟩ :=
    zero_terminal_nonterminal_step F (U++[16]) i p x hF hi hNonempty hScan
  have hCellBalance : p+i+1=q+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hShape,List.reverse_cons,exit_append,exitCarry] using hBalance
  let k := (a+exitCarry A.reverse 0)%10+(a+i)/10+1-exitCarry A.reverse 0
  have hStep := terminal_code_cell_step a i (exitCarry A.reverse 0) p q x k
    ha hi hReverse hCellBalance hHead rfl
  refine ⟨k,hStep.1,hStep.2,A,(a+i)/10,
    (a+exitCarry A.reverse 0)%10,hA,hNextInlet,?_,hCut⟩
  dsimp only [k]
  omega

theorem terminal_code_state_nil
    (q : Nat) (hState : TerminalCodeState [] q) : q=9 := by
  obtain ⟨F,i,p,hF,hi,hBalance,hMap⟩ := hState
  have hLength : (phase38Scan F i p).length=F.length+1 := by
    simp [phase38Scan,digits_length,Nat.add_comm]
  have hl := congrArg (fun L : List Nat => L.length) hMap
  simp only [List.nil_append,List.length_cons,List.length_nil,hLength] at hl
  have hFLength : F.length=0 := by omega
  have hFNil : F=[] := List.length_eq_zero.mp hFLength
  have hBalance' : p+i+1=q := by
    simpa only [hFNil,List.reverse_nil,exitCarry,Nat.add_zero] using hBalance
  have hHead : 16=(8+i)+p := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    simpa only [hFNil,phase38Scan,digits,exitCarry,List.nil_append,
      List.reverse_nil,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.headD_cons] using hh
  omega

theorem terminal_code_state_run
    (U : List Nat) (q : Nat) (hState : TerminalCodeState U q) :
    TerminalCodeRun q U 9 := by
  induction U generalizing q with
  | nil => exact terminal_code_state_nil q hState
  | cons x U ih =>
    obtain ⟨k,hk,hStep,hNext⟩ := terminal_code_state_step x U q hState
    exact ⟨k,hk,hStep,ih k hNext⟩

theorem terminal16_ten_thirteen_code_language
    (R : List Nat) (b : Nat)
    (hState : Terminal16State (R++[10,13]) b) :
    TerminalCodeRun (b+1) R 6 := by
  exact terminal_code_drop_ten_thirteen R (b+1)
    (terminal_code_state_run (R++[10,13]) (b+1)
      (terminal_code_state_of_terminal16 (R++[10,13]) b hState))

#print axioms terminal_code_state_of_terminal16
#print axioms terminal_code_state_step
#print axioms terminal_code_state_nil
#print axioms terminal_code_state_run
#print axioms terminal16_ten_thirteen_code_language
end B537TerminalCodeSoundness
end UniformCapLeftTailDynamics
