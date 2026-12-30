import P196.W20ScalarT240.Terminal20TwelveZeroEighthProfile
import P196.W20ScalarT240.Terminal45TwelveFourteenFifthProfile
import P196.W20ScalarT240.Terminal53ResidualTwoPairCut

namespace W20ScalarT240.Terminal20TwelveFivePairJunction
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem seven_without_two (p : Nat × Nat)
    (hp : p∈[(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)])
    (h4 : p≠(10,4)) (h11 : p≠(14,11)) :
    p∈[(10,2),(10,5),(10,7),(14,10),(14,12)] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
  rcases hp with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact False.elim (h4 h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact False.elim (h11 h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Same original N12 rows: combine the retained phase45 junction with the
generic fifth45 supplier and the two selected residual-pair exclusions.
No additional width, carry, periodicity or feasibility premise is introduced. -/
theorem caps_phase20_low_twelve_five_pair_junction
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15)
    (h21 : (rows.getD (b+21) []).getD 8 0=12)
    (h27 : (rows.getD (b+27) []).getD 6 0≠10)
    (h36 : (rows.getD (b+36) []).getD 4 0=15) :
    let U := (rows.getD (b+36) []).getD 7 0
    let X := (rows.getD (b+45) []).getD 4 0
    let Y := (rows.getD (b+53) []).getD 1 0
    let Z := (rows.getD (b+53) []).getD 2 0
    U∈[7,8,17] ∧ 9≤X ∧ X≤15 ∧
    (U=7 → X=14 ∨ X=15) ∧
    (Y=14 ↔ X=13) ∧
    (Y,Z)∈[(10,2),(10,5),(10,7),(14,10),(14,12)] ∧
    (X=9 → Z∈[2,5]) ∧
    (X=15 → Z∈[2,5,7]) := by
  dsimp only
  have u := Terminal20TwelveZeroEighthProfile.caps_phase20_low_twelve_zero_eighth_junction_profile
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  have f := Terminal45TwelveFourteenFifthProfile.caps_phase20_low_twelve_phase45_fifth_profile
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  have cuts := Outer53ResidualCover.caps_phase53_two_pairs_excluded_at_base
    width rows hc b hb (by omega)
  have pair5 := seven_without_two _ f.2.2.2.1 cuts.1 cuts.2
  have zne4 : (rows.getD (b+53) []).getD 2 0≠4 := by
    intro hz
    have h := pair5
    rw [hz] at h
    simp at h
  refine ⟨u.1.1,f.1,u.2.1,?_,?_,pair5,?_,f.2.2.2.2.2⟩
  · intro h7
    have hx := u.2.2 h7
    have lower := f.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · constructor
    · intro hy
      have hx := f.2.2.1.mp hy
      have upper := u.2.1
      omega
    · intro hx
      exact f.2.2.1.mpr (Or.inl hx)
  · intro hx
    have hz := f.2.2.2.2.1 hx
    simpa [zne4] using hz

#print axioms seven_without_two
#print axioms caps_phase20_low_twelve_five_pair_junction
end W20ScalarT240.Terminal20TwelveFivePairJunction
