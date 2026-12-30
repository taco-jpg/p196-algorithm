import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Direct196Overflow.SelectedThirteenSixthPortScalar

/-! SOURCE_ONLY_UNCOMPILED. The selected original F reflected-fourth port
is transported through the SAME D→E→F maps. No new orbit row is selected. -/
namespace Direct196Overflow.SelectedThirteenSixthPortPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Overflow.SelectedThirteenSixthPortScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "selectedThirteenPortGrowingEmission" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let name := `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier name)).raw⟩

theorem physical_selected_thirteen_sixth_port
    (K : Nat) (d e f : Nat → Nat) (room : 6≤K)
    (ad : Admissible K d) (ae : Admissible (K+1) e)
    (af : Admissible (K+1) f)
    (gd : carry d K=1) (ze : carry e (K+1)=0)
    (md : ∀ i,i<K+1 → nextColumns d K i=e i)
    (me : ∀ i,i<K+1 → nextColumns e (K+1) i=f i)
    (dFourth : d 3=0) (dFifth : d 4=13)
    (dLow4 : carry d 4=0) (eLow4 : carry e 4=0)
    (selected : carry f (K+1-4)=1) :
    (d 5=5 ∨ d 5=14) ∧ e 4=4 ∧ e 5=9 ∧
    carry e (K+1-5)=1 ∧ carry e (K+1-6)=1 ∧
    f 4=9 ∧ f 5=9 ∧
    carry f (K+1-5)=1 ∧ carry f (K+1-6)=1 := by
  have df5bit : carry d (K-5)≤1 :=
    carry_bounded d K ad.2.2.1 (K-5) (by omega)
  have df6bit : carry d (K-6)≤1 :=
    carry_bounded d K ad.2.2.1 (K-6) (by omega)
  have ef5bit : carry e (K+1-5)≤1 :=
    carry_bounded e (K+1) ae.2.2.1 (K+1-5) (by omega)
  have ef6bit : carry e (K+1-6)≤1 :=
    carry_bounded e (K+1) ae.2.2.1 (K+1-6) (by omega)
  have ff5bit : carry f (K+1-5)≤1 :=
    carry_bounded f (K+1) af.2.2.1 (K+1-5) (by omega)
  have ff6bit : carry f (K+1-6)≤1 :=
    carry_bounded f (K+1) af.2.2.1 (K+1-6) (by omega)
  have dFar4 := (folded_carry_transition d K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,dFifth] at dFar4
  have dFar4One : carry d (K-4)=1 := by omega
  have eFifth := selectedThirteenPortGrowingEmission d K 4 ad
    (by omega) (by omega) gd
  rw [md 4 (by omega),dFifth,dLow4,dFourth,dFar4One] at eFifth
  have eFifthFour : e 4=4 := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using eFifth
  have dLow5 : carry d 5=1 := by
    change (d 4+carry d 4)/10=1
    rw [dFifth,dLow4] <;> decide
  have eLow5 : carry e 5=0 := by
    change (e 4+carry e 4)/10=0
    rw [eFifthFour,eLow4] <;> decide
  have df := (folded_carry_transition d K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at df
  have de := selectedThirteenPortGrowingEmission d K 5 ad
    (by omega) (by omega) gd
  rw [md 5 (by omega),dLow5,dFifth] at de
  have ef := (folded_carry_transition e (K+1) 5 (by omega) ae.2.2.2.1).2
  rw [show K+1-1-5=K+1-6 by omega] at ef
  have fFifth := folded_emission_no_overflow e (K+1) 4
    (by omega) ae.2.2.2.1 ze
  rw [me 4 (by omega),eFifthFour,eLow4,
    show K+1-1-4=K+1-5 by omega] at fFifth
  have fFifthEq : f 4=4+(4+carry e (K+1-5))%10 := by
    simpa only [Nat.add_zero,Nat.reduceMod] using fFifth
  have fSixth := folded_emission_no_overflow e (K+1) 5
    (by omega) ae.2.2.2.1 ze
  rw [me 5 (by omega),eLow5,Nat.add_zero,
    show K+1-1-5=K+1-6 by omega] at fSixth
  have fReverse := (folded_carry_transition f (K+1) 5
    (by omega) af.2.2.2.1).2
  rw [show K+1-1-5=K+1-6 by omega] at fReverse
  have fSelected := (folded_carry_transition f (K+1) 4
    (by omega) af.2.2.2.1).2
  rw [show K+1-1-4=K+1-5 by omega,selected] at fSelected
  have scalar := selected_thirteen_scalar_port
    (d 5) (e 5) (f 4) (f 5)
    (carry d (K-5)) (carry d (K-6))
    (carry e (K+1-5)) (carry e (K+1-6))
    (carry f (K+1-5)) (carry f (K+1-6))
    (ad.2.2.1 5 (by omega))
    df5bit df6bit ef5bit ef6bit ff5bit ff6bit
    df de ef fFifthEq fSixth fReverse fSelected.symm
  exact ⟨scalar.1,eFifthFour,scalar.2⟩

#print axioms physical_selected_thirteen_sixth_port
end Direct196Overflow.SelectedThirteenSixthPortPhysical
