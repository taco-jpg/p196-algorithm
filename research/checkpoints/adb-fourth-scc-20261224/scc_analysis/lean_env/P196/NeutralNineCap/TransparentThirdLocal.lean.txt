import P196.NeutralNineCap.TransparentSecondSeventeenCycle

namespace NeutralNineCap.TransparentThirdLocal
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondNine
set_option Elab.async false
set_option maxHeartbeats 200000

def pairB (a x r : Nat) : Nat := a%10+(a+(x+r)/10)/10
def pairY (a x r : Nat) : Nat := (x+a/10)%10+(a+(x+r)/10)%10
def pairD (a x r s : Nat) : Nat :=
  let b := pairB a x r
  let y := pairY a x r
  (b+1)%10+(b+(y+s)/10)%10
def pairZ (a x r s : Nat) : Nat :=
  let b := pairB a x r
  let y := pairY a x r
  (y+(b+1)/10)%10+(y+s)%10

theorem third_pair (a x b y d z : Nat) (A B D : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::a::x::A) (10::b::y::B))
    (h1 : TransparentStep 0 0 k (10::b::y::B) (0::d::z::D)) :
    let r := (hiDigits A (1-c)).2
    let s := (hiDigits B (1-k)).2
    b=pairB a x r ∧ y=pairY a x r ∧
      b+(y+s)/10≤9 ∧ d=pairD a x r s ∧ z=pairZ a x r s := by
  have H := second_two_edges a b d (x::A) (y::B) (z::D) c k h0 h1
  dsimp at H
  rcases H with ⟨hb,hu,hv,hd⟩
  have hs := h0.2.2.2.2
  have hs' := h1.2.2.2.2
  rw [nineHighAppend _ c h0.2.1] at hs
  rw [nineHighAppend _ k h1.2.1] at hs'
  have ht := congrArg (fun l : List Nat => (l.drop 2).headD 0) hs
  have ht' := congrArg (fun l : List Nat => (l.drop 2).headD 0) hs'
  simp [wireNextRow,loDigits,hiDigits] at ht ht'
  simp only [hiDigits] at hb hu hv hd
  dsimp
  have HB : b = pairB a x (hiDigits A (1-c)).2 := hb
  have HY : y = pairY a x (hiDigits A (1-c)).2 := ht.symm
  refine ⟨HB,HY,hv,?_,?_⟩
  · unfold pairD
    rw [← HB,← HY]
    exact hd
  · unfold pairZ
    rw [← HB,← HY]
    exact ht'.symm

#print axioms third_pair
end NeutralNineCap.TransparentThirdLocal
