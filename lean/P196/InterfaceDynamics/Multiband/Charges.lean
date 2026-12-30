import P196.InterfaceDynamics.Multiband.Sums

/-! REPORT_215 equations(12),(13),(16): exact integer charges of actual
raw blocks and of arbitrary literal, possibly nonmaximal, trims. -/

namespace PaperMultiBand

open Agent109

def interfaceCharge (a b : Nat) (A : Word) : Int :=
  2 * (A.sum : Int) - ((a : Int) + b) * (A.length : Int)

def exteriorCharge (s : Nat) (B : Word) : Int :=
  (B.sum : Int) - (s : Int) * (B.length : Int)

theorem phase_int (s : Nat) : (phase s : Int) = 2 * (s : Int) - 18 * (kOf s : Int) := by
  have h := phase_balance s
  omega

theorem rawExterior_length (s : Nat) (B : Word) (g : Nat) :
    (rawExterior s B g).length = B.length + 1 := by
  unfold rawExterior
  split <;> rw [zipAdd_length _ _ (by simp [norm_length])] <;> simp [norm_length]

theorem interface_charge_raw (a b : Nat) (A : Word) (g : Nat) (hg : g ≤ 1) :
    interfaceCharge (phase a) (phase b) (rawInterior a b A g) =
      2 * interfaceCharge a b A +
        18 * (((kOf a : Int) + kOf b) * (A.length : Int) -
          (carryMass A (kOf a) : Int) - carryMass A.reverse (kOf b)) := by
  have hs := rawInterior_sum a b A g hg
  have hl := rawInterior_length a b A g hg
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  all_goals simp only [interfaceCharge, hl, phase_int, Int.natCast_add,
    Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  all_goals omega

theorem center_charge_raw (a : Nat) (C : Word) (g : Nat) (hg : g ≤ 1) :
    exteriorCharge (phase a) (rawCenter a C g) = 2 * exteriorCharge a C +
      18 * ((kOf a : Int) * (C.length : Int) - carryMass C (kOf a)) := by
  have hs := rawCenter_sum a C g hg
  have hl := rawCenter_length a C g hg
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  all_goals simp only [exteriorCharge, hl, phase_int, Int.natCast_add,
    Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  all_goals omega

theorem exterior_charge_raw (s : Nat) (B : Word) (g : Nat)
    (hg : g ≤ 1) (hcarry : (norm B.reverse (kOf s)).2 = g) :
    exteriorCharge (phase s) (rawExterior s B g) =
      2 * exteriorCharge s B - (g : Int) * s +
        9 * ((2 * (B.length : Int) + g) * (kOf s : Int) -
          carryMass B 0 - carryMass B.reverse (kOf s)) := by
  have hs := rawExterior_sum s B g hg hcarry
  have ht := stable_balance s
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  all_goals simp only [exteriorCharge, rawExterior_length, phase_int, Int.natCast_add,
    Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *
  all_goals simp only [show (2 * 9 : Int) = 18 by decide] at *
  all_goals omega

theorem interface_charge_trim (a b α β : Nat) (A B : Word)
    (htrim : A = List.replicate α a ++ B ++ List.replicate β b) :
    interfaceCharge a b A = interfaceCharge a b B +
      ((a : Int) - b) * ((α : Int) - β) := by
  rw [htrim]
  simp only [interfaceCharge, Agent2Exterior.sum_append, List.sum_replicate_nat,
    List.length_append, List.length_replicate, Int.natCast_add, Int.natCast_mul,
    Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have twice (x y : Int) : x * (y * 2) = 2 * (x * y) := by ac_rfl
  simp only [twice]
  omega

theorem exterior_charge_trim (s j : Nat) (A B : Word)
    (htrim : A = B ++ List.replicate j s) : exteriorCharge s A = exteriorCharge s B := by
  rw [htrim]
  simp only [exteriorCharge, Agent2Exterior.sum_append, List.sum_replicate_nat,
    List.length_append, List.length_replicate, Int.natCast_add, Int.natCast_mul,
    Int.mul_add, Int.mul_comm]
  omega

theorem center_charge_trim (s k : Nat) (A B : Word)
    (htrim : A = List.replicate k s ++ B ++ List.replicate k s) :
    exteriorCharge s A = exteriorCharge s B := by
  rw [htrim]
  simp only [exteriorCharge, Agent2Exterior.sum_append, List.sum_replicate_nat,
    List.length_append, List.length_replicate, Int.natCast_add, Int.natCast_mul,
    Int.mul_add, Int.mul_comm]
  omega

end PaperMultiBand

#print axioms PaperMultiBand.interface_charge_raw
#print axioms PaperMultiBand.center_charge_raw
#print axioms PaperMultiBand.exterior_charge_raw
#print axioms PaperMultiBand.interface_charge_trim
#print axioms PaperMultiBand.exterior_charge_trim
