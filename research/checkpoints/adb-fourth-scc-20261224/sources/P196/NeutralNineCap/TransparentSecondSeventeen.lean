import P196.NeutralNineCap.TransparentSecondNineCycle

namespace NeutralNineCap.TransparentSecondSeventeen
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondNine
open NeutralNineCap.TransparentSecondNineCycle
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- A second-even 17 on both ends forces a small third residue at entry
and a large third value at exit. No independently chosen carry is used. -/
theorem third_of_second_seventeen (x b y z : Nat) (A B D : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::17::x::A) (10::b::y::B))
    (h1 : TransparentStep 0 0 k (10::b::y::B) (0::17::z::D)) :
    (x+1)%10≤2 ∧ 14≤z ∧ z≤18 := by
  have H := second_two_edges 17 b 17 (x::A) (y::B) (z::D) c k h0 h1
  dsimp at H
  rcases H with ⟨hb,hu,hv,hd⟩
  have hbb : b=8 := by omega
  have hvv : (hiDigits (y::B) (1-k)).2=0 := by omega
  have huu : (hiDigits (x::A) (1-c)).2≤2 := by omega
  rw [hbb] at h0 h1
  have hs := h0.2.2.2.2
  have hs' := h1.2.2.2.2
  rw [nineHighAppend _ c h0.2.1] at hs
  rw [nineHighAppend _ k h1.2.1] at hs'
  have ht := congrArg (fun l : List Nat => (l.drop 2).headD 0) hs
  have ht' := congrArg (fun l : List Nat => (l.drop 2).headD 0) hs'
  simp [wireNextRow,loDigits,hiDigits] at ht ht'
  simp only [hiDigits] at hvv huu
  omega

#print axioms third_of_second_seventeen
end NeutralNineCap.TransparentSecondSeventeen
