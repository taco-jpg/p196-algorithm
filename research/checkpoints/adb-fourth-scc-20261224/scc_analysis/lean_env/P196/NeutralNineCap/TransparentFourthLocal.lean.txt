import P196.NeutralNineCap.TransparentThirdCycle
import Lean.PrivateName
namespace NeutralNineCap.TransparentFourthLocal
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentThirdLocal NeutralNineCap.TransparentSecondNine
set_option Elab.async false
set_option maxHeartbeats 1000000

def fourthR (w R : Nat) := (w+R)/10
def fourthV (a x w R : Nat) := (w+(x+a/10)/10)%10+(x+fourthR w R)%10
def fourthS (a x w R T : Nat) := (fourthV a x w R+T)/10
def fourthU (a x w R T : Nat) :=
  let r := fourthR w R
  let b := pairB a x r
  let y := pairY a x r
  let v := fourthV a x w R
  (v+(y+(b+1)/10)/10)%10+(v+T)%10

theorem fourth_pair (a x w b y v d z u : Nat) (A B D : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::a::x::w::A) (10::b::y::v::B))
    (h1 : TransparentStep 0 0 k (10::b::y::v::B) (0::d::z::u::D)) :
    let R := (hiDigits A (1-c)).2
    let T := (hiDigits B (1-k)).2
    let r := fourthR w R
    let s := fourthS a x w R T
    b=pairB a x r ∧ y=pairY a x r ∧ v=fourthV a x w R ∧
      b+(y+s)/10≤9 ∧ d=pairD a x r s ∧ z=pairZ a x r s ∧ u=fourthU a x w R T := by
  have H := third_pair a x b y d z (w::A) (v::B) (u::D) c k h0 h1
  dsimp at H
  rcases H with ⟨hb,hy,hg,hd,hz⟩
  have hs := h0.2.2.2.2
  have hs' := h1.2.2.2.2
  rw [nineHighAppend _ c h0.2.1] at hs
  rw [nineHighAppend _ k h1.2.1] at hs'
  have hv := congrArg (fun l : List Nat => (l.drop 3).headD 0) hs
  have hu := congrArg (fun l : List Nat => (l.drop 3).headD 0) hs'
  simp [wireNextRow,loDigits,hiDigits] at hv hu
  simp only [hiDigits] at hb hy hg hd hz
  dsimp
  have HB : b=pairB a x (fourthR w (hiDigits A (1-c)).2) := hb
  have HY : y=pairY a x (fourthR w (hiDigits A (1-c)).2) := hy
  have HV : v=fourthV a x w (hiDigits A (1-c)).2 := hv.symm
  refine ⟨HB,HY,HV,?_,?_,?_,?_⟩
  · simpa [fourthS,← HV] using hg
  · simpa [fourthS,← HV,fourthR] using hd
  · simpa [fourthS,← HV,fourthR] using hz
  · unfold fourthU
    dsimp only
    rw [← HB,← HY,← HV]
    exact hu.symm
#print axioms fourth_pair
end NeutralNineCap.TransparentFourthLocal
