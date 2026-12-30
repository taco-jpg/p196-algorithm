import P196.Periodic.Bulk.ScalarCarryModuli.Data

/-! The source's three exact gcd witnesses and explicit Bezout identities.
Every number is evaluated from the imported rec2 rows and actual carries. -/

namespace PaperScalarCarryModuli

def minor (i j : Nat) : Int := Q i * D j - Q j * D i

def minorCoefficient0 : Int :=
  -429075132017155321426890443252798603093725736901748250452978352157050878686512661548712516790

def minorCoefficient1 : Int :=
  13365796166016347373059161789566574316159166444649221460239699204995802488014743584748885707

def carryCoefficient0 : Int := 23235323538376848830269830910777298872996203851
def carryCoefficient2 : Int := -25790669356398376669199948546252521405063419

theorem minor_bezout :
    minorCoefficient0 * minor 0 1 + minorCoefficient1 * minor 1 2 = 99 := by
  decide +kernel

theorem carry_bezout : carryCoefficient0 * D 0 + carryCoefficient2 * D 2 = 1 := by
  decide +kernel

theorem minor_gcd : Int.gcd (minor 0 1) (minor 1 2) = 99 := by
  decide +kernel

theorem carry_gcd : Int.gcd (D 0) (D 2) = 1 := by
  decide +kernel

theorem charges_gcd : (List.range 8).foldl (fun z t => Nat.gcd z (Q t).natAbs) 0 = 99 := by
  decide +kernel

theorem charge_divisible (t : Nat) (ht : t < 8) : (99 : Int) ∣ Q t := by
  apply Int.dvd_of_emod_eq_zero
  apply K1Charges.rec2_row_charges_zero.2.2
  have hi : t < K1Charges.W2.length := by
    rw [K1Charges.rec2_row_charges_zero.1]
    exact ht
  simp only [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

#print axioms minor_bezout
#print axioms carry_bezout
#print axioms minor_gcd
#print axioms carry_gcd
#print axioms charges_gcd
#print axioms charge_divisible

end PaperScalarCarryModuli
