import P196.UniformCapGluing.RightPhaseEightySixPrefix881399SixthSmallCut
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual85[4,4,6,9,14] forces global width7.
The existing sixth lower bound leaves only14..18 at width6.
Each of these complete original85 rows has the wrong terminal output11,
where the actual frame9 target requires10. Thus the cap has a further
coefficient. Exact width conservation transports the lower bound.
No extra width premise or truncated-prefix transition is used.
-/
namespace N76RightPhaseEightyFivePrefix446914WidthSeven
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem snoc_last_eq (A B : List Nat) (a b : Nat)
    (h : A++[a]=B++[b]) : a=b := by
  have hr : a::A.reverse=b::B.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append] using congrArg List.reverse h
  exact (List.cons.inj hr).1

private theorem width6_terminal_impossible
    (s : Nat) (B : List Nat) (hslo : 14≤s) (hshi : s≤18)
    (he : Accept (rightFrame (tableFrame 9) 0 4 8)
      [4,4,4,4,6,9,14,s] ([8,8]++B)) : False := by
  have hsCases : s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  rcases hsCases with rfl|rfl|rfl|rfl|rfl
  all_goals
    have whole := he.2.2.1
    change ([8,8,8,8,13,9,9,_]++[11])=([8,8]++B)++[10] at whole
    have impossible : 11=10 := snoc_last_eq _ _ _ _ whole
    omega

theorem right228_phase85_prefix446914_width_seven
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=14) :
    ∀ t : Fin 228,7≤(R t).length := by
  have hw6 :=
    (N76RightPhaseEightySixPrefix88139FifthSmallCut.right228_phase85_prefix446914_necessary_shape
      R h a85 b85 c85 d85 f85).1
  have lower :=
    N76RightPhaseEightySixPrefix881399SixthSmallCut.right228_phase85_prefix446914_sixth_lower
      R h a85 b85 c85 d85 f85
  have row85 := split_six (R 85) (hw6 (85 : Fin 228))
  rw [a85,b85,c85,d85,f85] at row85
  have member85 : coeff (R 85) 5∈R 85 := by
    rw [row85]
    simp [coeff]
  have upper : coeff (R 85) 5≤18 :=
    (h 85 (by decide)).1 _ (by simp [member85])
  have local7 : 7≤(R 85).length := by
    apply Classical.byContradiction
    intro small
    have empty : (R 85).drop 6=[] := List.drop_eq_nil_of_le (by omega)
    have exactRow : R 85=[4,4,6,9,14,coeff (R 85) 5] := by
      simpa only [empty] using row85
    have edge85 := h 85 (by decide)
    change Accept (rightFrame (tableFrame 9) 0 4 8)
      ([4,4]++R 85) ([8,8]++R 86) at edge85
    rw [exactRow] at edge85
    exact width6_terminal_impossible (coeff (R 85) 5) (R 86) lower upper edge85
  exact N76RightWidthConservation.right228_width_lower_of_phase
    R 0 h (85 : Fin 228) 7 local7

#print axioms right228_phase85_prefix446914_width_seven
end N76RightPhaseEightyFivePrefix446914WidthSeven
