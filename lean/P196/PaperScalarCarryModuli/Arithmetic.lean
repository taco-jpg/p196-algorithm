import Std

/-! Unbounded-modulus elimination from literal integer equations. The
finite source witnesses enter only as independently checked identities. -/

namespace PaperScalarCarryModuli.Arithmetic

theorem dvd_linear_combination (M x y a b : Int) (hx : M ∣ x) (hy : M ∣ y) :
    M ∣ a * x + b * y :=
  Int.dvd_add (Int.dvd_trans hx (Int.dvd_mul_left a x))
    (Int.dvd_trans hy (Int.dvd_mul_left b y))

theorem scalar_minor (M α qi qj di dj : Int)
    (hi : M ∣ qi + α * di) (hj : M ∣ qj + α * dj) :
    M ∣ qi * dj - qj * di := by
  have hd := Int.dvd_sub
    (Int.dvd_trans hi (Int.dvd_mul_right (qi + α * di) dj))
    (Int.dvd_trans hj (Int.dvd_mul_right (qj + α * dj) di))
  have he : (qi + α * di) * dj - (qj + α * dj) * di = qi * dj - qj * di := by
    simp only [Int.add_mul, Int.mul_assoc]
    rw [Int.mul_comm dj di]
    omega
  rwa [he] at hd

theorem scalar_from_bezout (M α x y a b : Int)
    (hx : M ∣ α * x) (hy : M ∣ α * y) (hbez : a * x + b * y = 1) : M ∣ α := by
  have hd := dvd_linear_combination M (α * x) (α * y) a b hx hy
  have he : a * (α * x) + b * (α * y) = α * (a * x + b * y) := by
    simp only [Int.mul_add]
    ac_rfl
  rwa [he, hbez, Int.mul_one] at hd

#print axioms scalar_minor
#print axioms scalar_from_bezout

end PaperScalarCarryModuli.Arithmetic
