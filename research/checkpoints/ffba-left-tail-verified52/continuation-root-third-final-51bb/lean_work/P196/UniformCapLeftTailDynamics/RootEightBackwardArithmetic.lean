import Init

/-! Arithmetic for the actual predecessor of the checked root-eight
closing suffix. Physical applications supply all inputs from one row. -/
namespace UniformCapLeftTailDynamics.RootEightBackwardArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem digit_preimage_pair (x k d : Nat)
    (hx : x≤18) (hk : k≤1) (hd : d≤8)
    (h : (x+k)/10+x%10=d ∨ (x+k)/10+(x+1)%10=d+1) :
    x=d ∨ x=d+9 := by
  rcases h with h0|h1
  · by_cases hs : x<10
    · have hm : x%10=x := Nat.mod_eq_of_lt hs
      rw [hm] at h0
      have hx8 : x≤8 := by omega
      have hq : (x+k)/10=0 := by omega
      rw [hq] at h0
      left
      omega
    · have hq : (x+k)/10=1 := by omega
      have hm : x%10=x-10 := by omega
      rw [hq,hm] at h0
      right
      omega
  · by_cases hs : x<9
    · have hq : (x+k)/10=0 := by omega
      have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      rw [hq,hm] at h1
      left
      omega
    · by_cases h9 : x=9
      · subst x
        have hq : (9+k)/10≤1 := by omega
        change (9+k)/10+0=d+1 at h1
        right
        omega
      · have hq : (x+k)/10=1 := by omega
        have hm : (x+1)%10=x-9 := by omega
        rw [hq,hm] at h1
        right
        omega

private theorem third_candidates (w k z x : Nat)
    (hw : w≤18) (hk : k≤1) (hx : x≤18)
    (hz : z=7 ∨ z=16)
    (hp : 13=(z+(w+k)/10)%10+(w+(z+(x+1)/10)/10)%10) :
    w=6 ∨ w=15 := by
  have ha : (w+k)/10≤1 := by omega
  have hc : (x+1)/10≤1 := by omega
  apply digit_preimage_pair w k 6 hw hk (by decide)
  rcases hz with rfl|rfl
  · have hh : (7+(x+1)/10)/10=0 := by omega
    have hm : (7+(w+k)/10)%10=7+(w+k)/10 := by omega
    rw [hh,Nat.add_zero,hm] at hp
    left
    omega
  · have hh : (16+(x+1)/10)/10=1 := by omega
    have hm : (16+(w+k)/10)%10=6+(w+k)/10 := by omega
    rw [hh,hm] at hp
    right
    omega

private theorem fourth_candidates (v beta w z x : Nat)
    (hv : v≤18) (hb : beta≤1) (hx : x≤18)
    (hw : w=6 ∨ w=15) (hz : z=7 ∨ z=16)
    (ht : 9=(w+(v+beta)/10)%10+
      (v+(w+(z+(x+1)/10)/10)/10)%10) :
    v=3 ∨ v=12 := by
  have hk : (v+beta)/10≤1 := by omega
  have hc : (x+1)/10≤1 := by omega
  have hh : (z+(x+1)/10)/10≤1 := by
    rcases hz with rfl|rfl <;> omega
  apply digit_preimage_pair v beta 3 hv hb (by decide)
  rcases hw with rfl|rfl
  · have hhigh : (6+(z+(x+1)/10)/10)/10=0 := by omega
    have hlow : (6+(v+beta)/10)%10=6+(v+beta)/10 := by omega
    rw [hhigh,Nat.add_zero,hlow] at ht
    left
    omega
  · have hhigh : (15+(z+(x+1)/10)/10)/10=1 := by omega
    have hlow : (15+(v+beta)/10)%10=5+(v+beta)/10 := by omega
    rw [hhigh,hlow] at ht
    right
    omega

/-- The same k occurs in both outputs and is the true outlet after v. -/
theorem predecessor_inward_columns (v w z x beta k : Nat)
    (hv : v≤18) (hw : w≤18) (hx : x≤18)
    (hb : beta≤1) (hk : k≤1) (hz : z=7 ∨ z=16)
    (hport : k=(v+beta)/10)
    (hp : 13=(z+(w+k)/10)%10+(w+(z+(x+1)/10)/10)%10)
    (ht : 9=(w+k)%10+(v+(w+(z+(x+1)/10)/10)/10)%10) :
    (w=6 ∨ w=15) ∧ (v=3 ∨ v=12) ∧ k=v/10 := by
  have hwcase := third_candidates w k z x hw hk hx hz hp
  rw [hport] at ht
  have hvcase := fourth_candidates v beta w z x hv hb hx hwcase hz ht
  refine ⟨hwcase,hvcase,?_⟩
  rw [hport]
  rcases hvcase with rfl|rfl <;> omega

#print axioms predecessor_inward_columns
end UniformCapLeftTailDynamics.RootEightBackwardArithmetic
