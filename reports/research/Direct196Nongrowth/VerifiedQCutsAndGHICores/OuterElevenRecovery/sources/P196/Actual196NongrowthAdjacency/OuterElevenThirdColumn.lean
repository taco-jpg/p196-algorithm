import Std

/-!
Third-column arithmetic for the conditional outer-eleven history.
This source is excluded until strict compilation, official replay and imported audit.
The physical binding is supplied separately by the literal same-word carries.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ThirdData (a b c h k j x y v w hn kn jn : Nat) : Prop :=
  x ≤ 18 ∧ y ≤ 18 ∧ v ≤ 18 ∧ hn ≤ 1 ∧ kn ≤ 1 ∧ jn ≤ 1 ∧
  h = (x + hn) / 10 ∧
  y = (x + a / 10) % 10 + (x + hn) % 10 ∧
  k = (y + kn) / 10 ∧
  v = (y + b / 10) % 10 + (y + kn) % 10 ∧
  j = (v + jn) / 10 ∧
  w = (v + c / 10) % 10 + (v + jn) % 10

/-- Two actual zero high carries would force the original third coefficient
at most four, contradicting the incoming bound when the second is at least seven. -/
theorem two_zero_high_excludes
    (a b c j x y v w hn kn jn : Nat)
    (hd : ThirdData a b c 0 0 j x y v w hn kn jn)
    (ha : 7 ≤ a) (ha9 : a ≤ 9) (hincoming : a ≤ x + 2) : False := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  omega

/-- The retained second-column tuple for Q1=14 determines all third
coefficients 和 next reflected carries, under the original incoming bound. -/
theorem fourteen_third_forced
    (x y v w hn kn jn : Nat)
    (hd : ThirdData 9 18 17 0 1 0 x y v w hn kn jn)
    (hincoming : 9 ≤ x + 2) :
    x = 7 ∧ y = 14 ∧ v = 9 ∧ w = 9 ∧ hn = 0 ∧ kn = 0 ∧ jn = 0 := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  have hy14 : y = 14 := by omega
  have hxm : x % 10 = x := Nat.mod_eq_of_lt (by omega)
  have hxnm : (x + hn) % 10 = x + hn := Nat.mod_eq_of_lt (by omega)
  change y = x % 10 + (x + hn) % 10 at hey
  rw [hxm, hxnm] at hey
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms two_zero_high_excludes
#print axioms fourteen_third_forced
end P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
