import Std

/-! Finite cardinality without enumerating either the domain or codomain.
This lemma is used to bound the number of distinct canonical frame layers. -/
namespace P196.FiniteBoundedInjection
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem bounded_injective_card (N n : Nat) (f : Nat → Nat)
    (hb : ∀ i, i<n → f i<N)
    (hi : ∀ i j, i<n → j<n → f i=f j → i=j) : n≤N := by
  induction N generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h0 := hb 0 (by omega)
      omega
  | succ N ih =>
    cases n with
    | zero => omega
    | succ n =>
      let a := f n
      have ha : a<N+1 := hb n (by omega)
      have hne : ∀ i, i<n → f i≠a := by
        intro i hin he
        have heq := hi i n (by omega) (by omega) he
        omega
      let g : Nat → Nat := fun i =>
        if f i<a then f i else f i-1
      have hgBound : ∀ i, i<n → g i<N := by
        intro i hin
        have hf := hb i (by omega)
        have hx := hne i hin
        dsimp only [g]
        split <;> omega
      have hgInj : ∀ i j, i<n → j<n → g i=g j → i=j := by
        intro i j hin hjn he
        have hxi := hne i hin
        have hxj := hne j hjn
        have hf : f i=f j := by
          by_cases hia : f i<a <;> by_cases hja : f j<a
          all_goals simp only [g,hia,hja,if_pos,if_neg] at he
          all_goals omega
        exact hi i j (by omega) (by omega) hf
      have hn : n≤N := ih n g hgBound hgInj
      omega

#print axioms P196.FiniteBoundedInjection.bounded_injective_card
#eval IO.println "D64B_FINITE_BOUNDED_INJECTION01_COMPLETE"
end P196.FiniteBoundedInjection
