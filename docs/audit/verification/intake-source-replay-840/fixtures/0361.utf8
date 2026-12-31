import P196.W20ScalarT240.Terminal5TenSixFourFiveSeventhActual
import P196.W20ScalarT240.Terminal7FourHigh9DeadEndActual

namespace W20ScalarT240.Terminal5TenSixFourFiveSeventhMiddle
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

def MiddleFourSource (n a : Nat) : Prop :=
  (n=1 ∧ a=1) ∨ (n=6 ∧ a=0)

theorem middle_four_image (n : Nat) (a b : Fin 2)
    (gate : MiddleFourSource n a.val) :
    (2*n+a.val+1)%10+(2*n+a.val+b.val)/10=4 := by
  have bb : b.val=0 ∨ b.val=1 := by omega
  rcases gate with ⟨hn,ha⟩ | ⟨hn,ha⟩ <;>
    rcases bb with hb | hb <;> simp only [hn,ha,hb]

theorem profile_middle_four_forces_low7
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base n : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 : Fin 2)
    (p : Terminal5TenSixFourFiveSeventh.ActualProfile width rows base n
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10)
    (gate : MiddleFourSource n G5.val) : G7.val=0 := by
  have source7 : (Q rows base 7).take 7=[10,6,4,5,9,9,4] := by
    simpa only [middle_four_image n G5 G6 gate] using p.q7
  have high9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 5=1 :=
    p.prior.ecut.symm.trans p.prior.selected_cuts.2.1
  have low7 := Terminal7FourHigh9DeadEnd.caps_phase7_four_high9_forces_low7
    width rows hc base hb source7 high9
  exact p.G7cut.trans low7

/-- The existing complete profile and all34 actual carry witnesses are
retained. The extra implication uses its own phase7 row and phase9 cut5,
with no new width, carry or row assumption in the original caller. -/
theorem caps_phase5_four_five_seventh_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 6=[7,10,6,5,4,5])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ n : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 : Fin 2,
      Terminal5TenSixFourFiveSeventh.ActualProfile width rows base n
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
        l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 ∧
      (MiddleFourSource n G5.val → G7.val=0) := by
  obtain ⟨n,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,
      l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,G5,G6,G7,G8,G9,G10,p⟩ :=
    Terminal5TenSixFourFiveSeventh.caps_phase5_four_five_seventh_profile
      width rows hc base hb entry five
  exact ⟨n,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,
    l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,G5,G6,G7,G8,G9,G10,p,
    profile_middle_four_forces_low7 width rows hc base n hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
      l5 l6 l7 l8 l9 l10 a b c d e f G5 G6 G7 G8 G9 G10 p⟩

theorem caps_phase5_four_five_seventh_middle_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 6=[7,10,6,5,4,5])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    8≤width ∧ (Q rows base 5).getD 6 0≤8 ∧
    (MiddleFourSource ((Q rows base 5).getD 6 0)
      (highCarryAt (Q rows base 5) (scalarCarry (base+5)) 7) →
      highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=0) := by
  obtain ⟨n,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,
      l5,l6,l7,l8,l9,l10,a,b,c,d,e,f,G5,G6,G7,G8,G9,G10,p,gate⟩ :=
    caps_phase5_four_five_seventh_middle_profile width rows hc base hb entry five
  refine ⟨p.width_eight,?_,?_⟩
  · simpa only [p.value] using p.bound
  · intro source
    have chosen : MiddleFourSource n G5.val := by
      simpa only [p.value,p.G5cut] using source
    exact p.G7cut.symm.trans (gate chosen)

#print axioms middle_four_image
#print axioms profile_middle_four_forces_low7
#print axioms caps_phase5_four_five_seventh_middle_profile
#print axioms caps_phase5_four_five_seventh_middle_values
end W20ScalarT240.Terminal5TenSixFourFiveSeventhMiddle
