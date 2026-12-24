import P196.Agent119EightFamilies.TemporalResidues
import P196.PaperRegularNoReturn.Values

/-! Direct ordinary seed separation from the regular W-family.
This reuses the established actual 196 residue invariant and exact W_value.
It does not exclude indirect reductions or establish palindrome avoidance. -/
namespace X07AdaptiveZeros.SeedRegularSeparation

open Agent120.Neutral PaperRegularFamily

set_option autoImplicit false
set_option Elab.async false

theorem regular_seed_mod9 (r : Nat) :
    val 10 (W 10 r) % 9 = 0 := by
  have hp : 10^(r+2) % 9 = 1 := by
    have hm := congrArg (fun x : Nat => x % 9)
      (AstraModular.ten_pow_mod99 (r+2))
    simp only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at hm
    split at hm <;> omega
  have hz : (10^(r+2)-1) % 9 = 0 := by omega
  rw [PaperRegularNoReturn.W_value]
  simp only [Nat.mul_mod,hz,Nat.mul_zero,Nat.zero_mod]

theorem orbit196_ne_regular_seed (t r : Nat) :
    Lychrel196.orbit 196 t ≠ val 10 (W 10 r) := by
  intro he
  have hz : val 10 (W 10 r) % 3 = 0 := by
    have hm := congrArg (fun x : Nat => x % 3) (regular_seed_mod9 r)
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),Nat.zero_mod] using hm
  have hn := Agent423.TemporalResidues.orbit196_mod3_nonzero t
  rw [he] at hn
  exact hn hz

theorem orbit196_ne_regular_integer (t r : Nat) :
    Lychrel196.orbit 196 t ≠ 11*10^r*(10^(r+2)-1) := by
  rw [←PaperRegularNoReturn.W_value r]
  exact orbit196_ne_regular_seed t r

#print axioms regular_seed_mod9
#print axioms orbit196_ne_regular_seed
#print axioms orbit196_ne_regular_integer

end X07AdaptiveZeros.SeedRegularSeparation
