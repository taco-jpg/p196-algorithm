import P196.W20ScalarT240.Terminal5ElevenSmallSixthActual
import P196.W20ScalarT240.Terminal5TwelveClosed
import P196.W20ScalarT240.Terminal5ThirteenSmallSixthActual

namespace W20ScalarT240.Terminal5ThreeNineClosedProfile
open ColumnNormalization Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def ClosedSixthProfile (n m : Nat) : Prop :=
  (n=9 ∧ 9≤m ∧ m≤14) ∨
  (n=11 ∧ (m=3 ∨ m=4 ∨ 7≤m) ∧ m≤18) ∨
  (n=12 ∧ (m=3 ∨ m=4 ∨ (7≤m ∧ m≤9))) ∨
  (n=13 ∧ 9≤m ∧ m≤18) ∨
  (n=14 ∧ (m=0 ∨ m=4 ∨ (9≤m ∧ m≤14)))

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

theorem caps_phase5_71039_closed_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (n m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,n,m]) :
    ClosedSixthProfile n m := by
  obtain ⟨allowed,old⟩ := Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw n m hentry
  have ports := edge_ports width (base+5) _ _ (actual_edge width rows hc (base+5) (by omega))
  have mb : m≤18 := ports.2.2.1 m (List.mem_of_mem_take (by rw [hentry]; simp))
  rcases allowed with h | h | h | h | h
  · subst n
    exact Or.inl ⟨rfl,old.1 rfl⟩
  · subst n
    exact Or.inr (Or.inl ⟨rfl,
      Terminal5ElevenSmallSixth.caps_phase5_7103911_sixth_profile width rows hc base hb hw m hentry,mb⟩)
  · subst n
    exact Or.inr (Or.inr (Or.inl ⟨rfl,
      Terminal5TwelveClosed.caps_phase5_7103912_sixth_profile width rows hc base hb hw m hentry⟩))
  · subst n
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Terminal5ThirteenSmallSixth.caps_phase5_7103913_sixth_lower width rows hc base hb hw m hentry,mb⟩)))
  · subst n
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
      Terminal5TwelveFourteenSmall.caps_phase5_7103914_sixth_profile width rows hc base hb hw m hentry⟩)))

#print axioms caps_phase5_71039_closed_sixth_profile
end W20ScalarT240.Terminal5ThreeNineClosedProfile
