import Lean
import P196.W20ScalarT240.Terminal61EightTwelveElevenSmallActual
import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureActual

namespace W20ScalarT240.Terminal61EightTwelveElevenTenFuture
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196ElevenTenFutureValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196ElevenTenFutureValue

def Output (rows : List (List Nat)) (base : Nat) : Prop :=
  ((Q rows base 65).take 4=[5,17,17,2] ∧
    (Q rows base 69).take 4=[12,14,11,6] ∧
    (Q rows base 73).getD 2 0∈[13,14,15,16]) ∨
  ((Q rows base 65).take 4=[5,17,17,3] ∧
    (((Q rows base 69).take 4=[12,14,13,8] ∧ H rows base 69 4=1) ∨
     ((Q rows base 69).take 4=[12,14,13,9] ∧ H rows base 69 4=0)) ∧
    (Q rows base 73).getD 2 0∈[11,12,13,14])

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior61 : ∃ X : Fin 19, ∃ A B C D : Fin 2,
    Terminal61EightTwelveElevenSmall.ActualProfile width rows base X A B C D
  later65 : ∃ m : Fin 2, ∃ w : Fin 19, ∃ e : Fin 2, ∃ x : Fin 19,
    ∃ a b c d : Fin 2,
      Terminal65SeventeenTwoThreeFuture.LateProfile width rows base m w e x a b c d
  q61 : (Q rows base 61).take 5=[7,8,12,11,10]
  output : Output rows base

private theorem actual_ports
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (w : Fin 19) (e : Fin 2) (x : Fin 19) (a b c d : Fin 2)
    (p : Terminal65SeventeenTwoThreeFuture.LateProfile width rows base m w e x a b c d) :
    Output rows base := by
  rcases p.late69.selected with ⟨h0,hx,values⟩ | ⟨h1,ports,values⟩
  · have q65 : (Q rows base 65).take 4=[5,17,17,2] := by
      simpa only [h0] using p.prior.q65
    have q69 : (Q rows base 69).take 4=[12,14,11,6] := by
      simpa only [h0,hx] using p.prior.q69
    exact Or.inl ⟨q65,q69,values⟩
  · have q65 : (Q rows base 65).take 4=[5,17,17,3] := by
      simpa only [h1] using p.prior.q65
    have q69 :
        ((Q rows base 69).take 4=[12,14,13,8] ∧ H rows base 69 4=1) ∨
        ((Q rows base 69).take 4=[12,14,13,9] ∧ H rows base 69 4=0) := by
      rcases ports with ⟨h8,ha⟩ | ⟨h9,ha⟩
      · exact Or.inl ⟨by simpa only [h1,h8] using p.prior.q69,
          p.late69.acut.symm.trans ha⟩
      · exact Or.inr ⟨by simpa only [h1,h9] using p.prior.q69,
          p.late69.acut.symm.trans ha⟩
    exact Or.inr ⟨q65,q69,values⟩

theorem caps_phase61_eight_twelve_eleven_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 5=[7,8,12,11,10]) :
    ActualProfile width rows base := by
  have entry4 : (Q rows base 61).take 4=[7,8,12,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  have value10 : (Q rows base 61).getD 4 0=10 :=
    take_value _ _ 5 4 (by decide) entry
  have upper : (Q rows base 61).getD 4 0≤12 := by omega
  obtain ⟨X,A,B,C,D,prior⟩ :=
    Terminal61EightTwelveElevenSmall.caps_phase61_eight_twelve_eleven_profile
      width rows hc base hb entry4 upper
  have Xten : X.val=10 := prior.xval.trans value10
  have hne : X.val≠11 := by omega
  have good := prior.selected hne
  obtain ⟨m,w,e,x,a,b,c,d,later⟩ :
      ∃ m : Fin 2, ∃ w : Fin 19, ∃ e : Fin 2, ∃ x : Fin 19,
        ∃ a b c d : Fin 2,
          Terminal65SeventeenTwoThreeFuture.LateProfile
            width rows base m w e x a b c d := by
    rcases good with bad | good
    · have cases := bad.1
      have impossible : False := by omega
      exact False.elim impossible
    · rcases good.2 with two | three
      · have entry65 : (Q rows base 65).take 4=[5,17,17,2] :=
          prior.q65.trans two.2.2.2
        obtain ⟨w,e,x,a,b,c,d,p⟩ :=
          Terminal65SeventeenTwoThreeFuture.caps_phase65_seventeen_two_three_late_profile
            width rows hc base hb (0 : Fin 2) entry65
        exact ⟨0,w,e,x,a,b,c,d,p⟩
      · have entry65 : (Q rows base 65).take 4=[5,17,17,3] :=
          prior.q65.trans three.2.2.2
        obtain ⟨w,e,x,a,b,c,d,p⟩ :=
          Terminal65SeventeenTwoThreeFuture.caps_phase65_seventeen_two_three_late_profile
            width rows hc base hb (1 : Fin 2) entry65
        exact ⟨1,w,e,x,a,b,c,d,p⟩
  exact {
    prior61 := ⟨X,A,B,C,D,prior⟩
    later65 := ⟨m,w,e,x,a,b,c,d,later⟩
    q61 := entry
    output := actual_ports width rows base m w e x a b c d later }

theorem caps_phase57_five_thirteen_return_eleven_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 3 0=11)
    (hten : (Q rows base 61).getD 4 0=10) :
    Terminal61EightTwelveElevenSmall.OriginalProfile width rows base ∧
      ActualProfile width rows base := by
  obtain ⟨original,values⟩ :=
    Terminal61EightTwelveElevenSmall.caps_phase57_five_thirteen_return_eleven_small
      width rows hc base hb hfive hthirteen heleven
  obtain ⟨X,A,B,C,D,prior,oldValues⟩ := original.future61
  have Xten : X.val=10 := prior.xval.trans hten
  have entry : (Q rows base 61).take 5=[7,8,12,11,10] := by
    simpa only [Xten] using prior.q61
  exact ⟨original,
    caps_phase61_eight_twelve_eleven_ten_profile width rows hc base hb entry⟩

#print axioms caps_phase61_eight_twelve_eleven_ten_profile
#print axioms caps_phase57_five_thirteen_return_eleven_ten_profile
end W20ScalarT240.Terminal61EightTwelveElevenTenFuture
