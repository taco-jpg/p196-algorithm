import P196.N228CycleLift.Target

/-! The unchanged whole-lap acceptance core, extracted from LapRotation.
The namespace and both original declaration bodies are preserved.
This new module requires native verification. -/
namespace N228Construction.Rotation
open MovingWall N76CycleLift

set_option Elab.async false

def rotateLaps (Q : Nat → List Nat) (j : Fin 3) (t : Nat) : List Nat :=
  Q ((t + 76 * j.val) % 228)

/-- Actual acceptance is preserved by a whole-lap rotation. The absolute
pieces remain those of phase t; the existing76 transport supplies the bridge. -/
theorem rotated_first228 (Q : Nat → List Nat) (hE : First228 Q) (j : Fin 3) :
    First228 (rotateLaps Q j) := by
  intro t ht
  let u := t + 76 * j.val
  have hj := j.isLt
  have hu : u < 456 := by dsimp [u]; omega
  have hq := first228_seams_bounded Q hE (u % 228) (Nat.mod_lt _ (by decide))
  have he := all456_from_first228 Q hE u hu
  change mwedgeOK 10 (localEdge u (Q (u % 228)) (Q ((u + 1) % 228))) = true at he
  have hc := (N76Fixture.localEdge_mod76 _ _ hq u hu).mp he
  have hm : u % 76 = t % 76 := by dsimp [u]; omega
  rw [hm] at hc
  have hr := (N76Fixture.localEdge_mod76 _ _ hq t (by omega)).mpr hc
  have ht0 : t % 228 = t := Nat.mod_eq_of_lt ht
  have ht1 : ((t + 1) % 228 + 76 * j.val) % 228 = (u + 1) % 228 := by
    dsimp [u]
    omega
  change mwedgeOK 10 (localEdge t
    (Q ((t % 228 + 76 * j.val) % 228))
    (Q (((t + 1) % 228 + 76 * j.val) % 228))) = true
  rw [ht0, ht1]
  exact hr

#print axioms N228Construction.Rotation.rotateLaps
#print axioms N228Construction.Rotation.rotated_first228
end N228Construction.Rotation
