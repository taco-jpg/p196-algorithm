import Std
namespace ChronologicalAncestorMass
set_option autoImplicit false
set_option warningAsError true

/-- Pointwise cohort dilution after accumulating root births across
    distinct crossed widths. a counts all ancestor mass, including old. -/
theorem pointwise (o a K B : Nat)
    (oldBound : o ≤ K) (crossingBound : o≠0 → B≤a) :
    o*B ≤ K*a := by
  by_cases h:o=0
  · simp [h]
  · exact Nat.mul_le_mul oldBound (crossingBound h)

def oldSum : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps => p.1 + oldSum ps
def allSum : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps => p.2 + allSum ps

/-- Summing over genuinely distinct endpoint states, including those
    with no old-cohort ancestry. No independence or injectivity assumed. -/
theorem aggregated (ps : List (Nat × Nat)) (K B : Nat)
    (h : ∀ p ∈ ps, p.1≤K ∧ (p.1≠0 → B≤p.2)) :
    oldSum ps * B ≤ K * allSum ps := by
  induction ps with
  | nil => simp [oldSum,allSum]
  | cons p ps ih =>
    have hp := h p (by simp)
    have head := pointwise p.1 p.2 K B hp.1 hp.2
    have ht : ∀ t ∈ ps, t.1≤K ∧ (t.1≠0 → B≤t.2) := by
      intro t ht
      exact h t (by simp [ht])
    have tail := ih ht
    simp only [oldSum,allSum,Nat.add_mul,Nat.mul_add]
    omega

/-- Selected root births carry at least one unit per crossed width. -/
theorem unit_birth_mass (ws : List Nat)
    (h : ∀ a ∈ ws, 1≤a) : ws.length ≤ ws.foldr (·+·) 0 := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ ws, 1≤b := by
      intro b hb
      exact h b (by simp [hb])
    have hi := ih ht
    simp only [List.length_cons,List.foldr_cons]
    omega

#print axioms pointwise
#print axioms aggregated
#print axioms unit_birth_mass
end ChronologicalAncestorMass
