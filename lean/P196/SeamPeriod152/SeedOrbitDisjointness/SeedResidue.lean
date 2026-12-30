import P196.SeamPeriod76.CycleLift.Assembly
import P196.PeriodicCarryStructure.LengthAndCutShifts.ReturnGates
import P196.Orbit196ModularResidues.Orbit196Mod3

/-! Exact seed arithmetic for the currently searched rec0/U20/V3 family.
The actual mass-zero premise will be supplied separately by the physical
N152 LapCharge bridge. Existing decimal and 196 congruence laws are reused.
-/
namespace N152SeedReachability

open Agent120.Neutral Agent2Exterior LatticeBand MovingWall N76AssemblyMod11

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem seed_word_mass (Q : Nat → List Nat) (a k : Nat) :
    (word (pieces 0) (Q 0) a k).sum =
      792 + 360 * a + 2 * (Q 0).sum + 48 * k := by
  have hword : word (pieces 0) (Q 0) a k =
      PaperMod11.rooted (pieces 0).B (pieces 0).U
        (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C a k := by
    simp only [word, mwtm, PaperMod11.rooted, PaperMod11.folded,
      PaperMod11.copies, List.reverse_append, reverse_rp, List.append_assoc]
  have hB : (pieces 0).B.sum = 386 := by decide +kernel
  have hU : (pieces 0).U.sum = 180 := by decide +kernel
  have hV : (pieces 0).V.sum = 24 := by decide +kernel
  have hC : (pieces 0).C.sum = 20 := by decide +kernel
  have hJ : junction (pieces 0) (Q 0) = Q 0 := by
    simp only [junction, show (pieces 0).left = [] from rfl,
      show (pieces 0).right = [] from rfl, List.nil_append, List.append_nil]
  rw [hword, PaperLength.rooted_mass, hB, hU, hV, hC, hJ]
  omega

theorem seed_mod9 (Q : Nat → List Nat) (a k : Nat) :
    N76CycleLift.seed Q a k % 9 = (2 * (Q 0).sum + 3 * k) % 9 := by
  unfold N76CycleLift.seed
  rw [PaperLength.val_mod9, seed_word_mass]
  omega

theorem seed_mod3 (Q : Nat → List Nat) (a k : Nat) :
    N76CycleLift.seed Q a k % 3 = (2 * (Q 0).sum) % 3 := by
  have h := seed_mod9 Q a k
  omega

theorem seed_ne_orbit196_of_mass (Q : Nat → List Nat) (a k t : Nat)
    (hQ : (Q 0).sum % 3 = 0) :
    N76CycleLift.seed Q a k ≠ Lychrel196.orbit 196 t := by
  have hz : N76CycleLift.seed Q a k % 3 = 0 := by
    rw [seed_mod3]
    omega
  intro he
  rw [he] at hz
  exact Agent315.TemporalColumn99.orbit196_mod3_ne_zero t hz

#print axioms seed_word_mass
#print axioms seed_mod9
#print axioms seed_mod3
#print axioms seed_ne_orbit196_of_mass
end N152SeedReachability
