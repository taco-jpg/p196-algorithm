import P196.NeutralNineCap.TransparentSecondCycle
import Lean.PrivateName

namespace NeutralNineCap.TransparentSecondNine
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "nineHighAppend" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFour
    `NeutralNineCap.TransparentFour.high_append_nine))
macro "nineLengths" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.all_lengths))

/-- A second-even 9 forces the third-even coefficient into residue 0,
then replaces it with 9. Every carry is from the actual word. -/
theorem third_of_second_nine (x b y d z : Nat) (A B D : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::9::x::A) (10::b::y::B))
    (h1 : TransparentStep 0 0 k (10::b::y::B) (0::d::z::D)) :
    x%10=0 ∧ z=9 := by
  have H := second_two_edges 9 b d (x::A) (y::B) (z::D) c k h0 h1
  dsimp at H
  rcases H with ⟨hb,hu,hv,hd⟩
  have hbb : b=9 := by omega
  have hvv : (hiDigits (y::B) (1-k)).2=0 := by omega
  have huu : (hiDigits (x::A) (1-c)).2=0 := by omega
  subst b
  have hs := h0.2.2.2.2
  have hs' := h1.2.2.2.2
  rw [nineHighAppend _ c h0.2.1] at hs
  rw [nineHighAppend _ k h1.2.1] at hs'
  have ht := congrArg (fun l : List Nat => (l.drop 2).headD 0) hs
  have ht' := congrArg (fun l : List Nat => (l.drop 2).headD 0) hs'
  simp [wireNextRow,loDigits,hiDigits] at ht ht'
  simp only [hiDigits] at hvv huu
  omega

#print axioms third_of_second_nine
end NeutralNineCap.TransparentSecondNine
