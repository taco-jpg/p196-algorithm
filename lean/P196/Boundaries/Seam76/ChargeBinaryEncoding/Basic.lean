import P196.Boundaries.Seam76.ArbitraryWidthCharge.Rows

namespace N76LiteralBridge.AlternatingCharge
open Agent2Exterior
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem bounded_charge (Q : List Nat) (h : ∀ v ∈ Q, v≤18) :
    -18*(Q.length:Int) ≤ alternatingSum Q ∧
      alternatingSum Q ≤ 18*(Q.length:Int) := by
  induction Q with
  | nil => simp [alternatingSum]
  | cons a A ih =>
    have ha : a≤18 := h a (by simp)
    have hb : ∀ v ∈ A, v≤18 := by
      intro v hv
      exact h v (by simp only [List.mem_cons]; exact Or.inr hv)
    have hh := ih hb
    simp only [alternatingSum,List.length_cons]
    omega

/-- Exact bounded unsigned row for the retained width64 construction model.
The eight quotient bits cover every original accepted stream; the constant
1408 is 11*128. This is an encoding bound, not a seam existence theorem. -/
theorem width64_unsigned_affine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (hw : (Q 0).length=64)
    (t : Nat) (ht : t<228) :
    ∃ z : Fin 256, alternatingSum (Q t)+1408 =
      residue t 64+11*(z.val:Int) := by
  have hb := bounded_charge (Q t)
    (N228Construction.first228_seams_bounded Q h t ht)
  have hl := first228_width Q h t ht
  rw [hl,hw] at hb
  have ha := first228_charge_affine Q h t ht
  rw [hw] at ha
  let z : Int := alternatingSum (Q t)/11+128
  have hz : 0≤z ∧ z<256 := by
    dsimp [z]
    omega
  refine ⟨⟨z.toNat, ?_⟩, ?_⟩
  · have hc := Int.toNat_of_nonneg hz.1
    omega
  · have hc := Int.toNat_of_nonneg hz.1
    change alternatingSum (Q t)+1408 = residue t 64+11*(z.toNat:Int)
    rw [hc]
    dsimp [z]
    omega

#print axioms width64_unsigned_affine
end N76LiteralBridge.AlternatingCharge
