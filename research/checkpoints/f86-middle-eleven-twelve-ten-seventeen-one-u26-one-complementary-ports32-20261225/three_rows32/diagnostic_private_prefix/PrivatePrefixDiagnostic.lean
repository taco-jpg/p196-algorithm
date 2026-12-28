import SeventeenOneU26OneComplementarySixteen32
import ComplementaryFutureNineSixteenBound

namespace P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementarySixteen32
open P196.Research.ComplementaryFutureNineSixteenBound
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

def ThreeRows32 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [(9,6,14,8,18,1,0,1),(9,6,14,9,9,1,1,0),(11,9,9,9,9,0,1,0)]

private theorem selected_sixteen (p u t r a b c : Nat)
    (h : (p,u,t,r,16,a,b,c) ∈ SixteenRows4) :
    p=9 ∧ u=6 ∧ t=13 ∧ r=7 ∧ a=0 ∧ b=1 ∧ c=1 := by
  simpa [SixteenRows4,Prod.mk.injEq] using h

private theorem remove_sixteen (p u t r q a b c : Nat)
    (h : (p,u,t,r,q,a,b,c) ∈ SixteenRows4) (h16 : q≠16) :
    (p,u,t,r,q,a,b,c) ∈ ThreeRows32 := by
  simp [SixteenRows4,Prod.mk.injEq] at h
  rcases h with h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [ThreeRows32,Prod.mk.injEq]

private theorem scalar_next_lower (u t r q a b c : Nat)
    (hu : 9≤u) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (huHigh : (u+a)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : 14≤q := by
  have un : u=9 := by omega
  have an : a=0 := by omega
  rw [un,an] at et
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> omega

private theorem sixteen_high (a : Nat) (ha : a≤1) : (16+a)/10=1 := by omega


#print axioms selected_sixteen
#print axioms remove_sixteen
#print axioms scalar_next_lower
#print axioms sixteen_high
end P196.Research.SeventeenOneU26OneComplementaryThreeRows32
