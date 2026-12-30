import P196.W20ScalarT240.Terminal69TenFourthActual
import P196.W20ScalarT240.Terminal73SixteenClosedActual

namespace W20ScalarT240.Terminal69TenFourthRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
def SixteenOnly (z w : Nat) : Prop :=
  (z=3 ∧ w=8) ∨ (z=5 ∧ w=15) ∨ (z=7 ∧ w=18)

theorem selected_only_sixteen (z w y : Nat)
    (selected : Terminal69TenFourth.Selected z w y)
    (badPair : SixteenOnly z w) : y=16 := by
  rcases badPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simpa [Terminal69TenFourth.Selected] using selected

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base z : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal69TenFourth.ActualProfile width rows base z w a b c d
  upper73 : (Q rows base 73).getD 2 0≤15
  not_sixteen_only : ¬SixteenOnly z w.val

theorem caps_phase69_ten_fourth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (source : z=3 ∨ z=5 ∨ z=7)
    (entry : (Q rows base 69).take 3=[12,10,z]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base z w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    Terminal69TenFourth.caps_phase69_ten_fourth_profile width rows hc base hb z source entry
  have upper := Terminal73SixteenClosed.caps_phase73_third_upper_fifteen
    width rows hc base hb
  have notOnly : ¬SixteenOnly z w.val := by
    intro bad
    have sixteen := selected_only_sixteen z w.val _ p.selected bad
    omega
  exact ⟨w,a,b,c,d,{prior:=p,upper73:=upper,not_sixteen_only:=notOnly}⟩

theorem caps_phase69_ten_sixteen_only_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z w : Nat) (badPair : SixteenOnly z w)
    (entry : (Q rows base 69).take 4=[12,10,z,w]) : False := by
  have source : z=3 ∨ z=5 ∨ z=7 := by
    rcases badPair with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have entry3 : (Q rows base 69).take 3=[12,10,z] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take] using cropped
  have fourth : (Q rows base 69).getD 3 0=w := by
    have value := congrArg (fun q : List Nat => q.getD 3 0) entry
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,show 3<4 by decide,
      ↓reduceIte] using value
  obtain ⟨v,a,b,c,d,p⟩ :=
    caps_phase69_ten_fourth_refined_profile width rows hc base hb z source entry3
  have vEq : v.val=w := p.prior.wval.trans fourth
  apply p.not_sixteen_only
  simpa only [vEq] using badPair

#print axioms selected_only_sixteen
#print axioms caps_phase69_ten_fourth_refined_profile
#print axioms caps_phase69_ten_sixteen_only_excluded
end W20ScalarT240.Terminal69TenFourthRefined
