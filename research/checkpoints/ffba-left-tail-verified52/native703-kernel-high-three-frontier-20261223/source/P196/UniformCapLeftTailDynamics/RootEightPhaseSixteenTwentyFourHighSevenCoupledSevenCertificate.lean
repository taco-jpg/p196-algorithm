import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! Four exact coupled seven-cell certificates.
The saved diagnostics supply the four selected S words only; every finite
claim below is checked from the imported prefixPreimages definition.
Each B remains a preimage of its own retained E. The unknown full-word
suffixes and their physical maps are supplied by a separate caller.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseFourteenThirtySmallOnePrefixInverse
open TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourHighSevenCoupledSevenCertificate

/-- The two reflected ports for each exact E seed. -/
def coupledEPreimages (S : List Nat) : List (List Nat) :=
  (prefixPreimages S [4] 1 0 0 0 3 ++
    prefixPreimages S [4] 1 0 0 1 4) ++
  (prefixPreimages S [9] 1 0 0 0 3 ++
    prefixPreimages S [9] 1 0 0 1 4)

/-- The seed choice depends on this same E. -/
def coupledBPreimages (E : List Nat) : List (List Nat) :=
  if E.headD 0=4 then
    prefixPreimages E [10] 1 0 1 0 3 ++
      prefixPreimages E [10] 1 0 1 1 4
  else
    prefixPreimages E [12] 1 0 1 0 3 ++
      prefixPreimages E [12] 1 0 1 1 4

def coupledSevenRejects (S : List Nat) : Bool :=
  ((coupledEPreimages S).filter
    (fun E => terminal16StrongPrefixPossible E 3)).all
      (fun E => (coupledBPreimages E).all
        (fun B => decide (terminal16StrongPrefixPossible B 4=false)))

theorem coupled_seven_three_one_kernel :
    coupledSevenRejects [13,5,13,15,11,3,1]=true := by
  decide +kernel

theorem coupled_seven_three_five_kernel :
    coupledSevenRejects [13,5,13,15,11,3,5]=true := by
  decide +kernel

theorem coupled_seven_seven_eleven_kernel :
    coupledSevenRejects [13,5,13,15,11,7,11]=true := by
  decide +kernel

theorem coupled_seven_extra_kernel :
    coupledSevenRejects [13,5,13,15,15,13,5]=true := by
  decide +kernel

/-- Membership retains both correlations S -> E -> B.
No independently chosen preimage witness is substituted. -/
theorem coupled_seven_membership_rejected
    (S E B : List Nat)
    (hS : S=[13,5,13,15,11,3,1] ∨
      S=[13,5,13,15,11,3,5] ∨ S=[13,5,13,15,11,7,11] ∨
      S=[13,5,13,15,15,13,5])
    (hE : E∈coupledEPreimages S)
    (hEkeep : terminal16StrongPrefixPossible E 3=true)
    (hB : B∈coupledBPreimages E) :
    terminal16StrongPrefixPossible B 4=false := by
  have hCheck : coupledSevenRejects S=true := by
    rcases hS with hOne | hFive | hEleven | hExtra
    · subst S
      exact coupled_seven_three_one_kernel
    · subst S
      exact coupled_seven_three_five_kernel
    · subst S
      exact coupled_seven_seven_eleven_kernel
    · subst S
      exact coupled_seven_extra_kernel
  have hFiltered :
      E∈(coupledEPreimages S).filter
        (fun E => terminal16StrongPrefixPossible E 3) :=
    List.mem_filter.mpr ⟨hE,hEkeep⟩
  have hEach :
      (coupledBPreimages E).all
        (fun B => decide (terminal16StrongPrefixPossible B 4=false))=true :=
    List.all_eq_true.mp hCheck E hFiltered
  have hFalse : decide (terminal16StrongPrefixPossible B 4=false)=true :=
    List.all_eq_true.mp hEach B hB
  exact of_decide_eq_true hFalse

#print axioms coupled_seven_three_one_kernel
#print axioms coupled_seven_three_five_kernel
#print axioms coupled_seven_seven_eleven_kernel
#print axioms coupled_seven_extra_kernel
#print axioms coupled_seven_membership_rejected
end PhaseSixteenTwentyFourHighSevenCoupledSevenCertificate
end UniformCapLeftTailDynamics
