import Lean

/-! Scalar depth-eleven lifts for the already classified high C0 branches.
The two quotient hypotheses correspond to the explicit extra low10 laws.
These are necessary implications, not existence or physical-entry claims. -/
namespace UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem zero_lift (a l m : Nat) (hl : l≤1)
    (low : 0=(a+l)/10) (odd : m=(a+l)%10+a%10) :
    a+l≤9 ∧ m=2*a+l := by
  have bound : a+l≤9 := by omega
  have rs : (a+l)%10=a+l := Nat.mod_eq_of_lt (by omega)
  have ra : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [rs,ra] at odd
  exact ⟨bound,by omega⟩

private theorem one_lift (a l m : Nat) (ha : a≤18) (hl : l≤1)
    (low : 1=(a+l)/10) (odd : m=(a+l)%10+a%10) :
    (a=9 ∧ l=1 ∧ m=9) ∨ (10≤a ∧ m+20=2*a+l) := by
  have band : 10≤a+l ∧ a+l≤19 := by omega
  by_cases edge : a=9
  · have lone : l=1 := by omega
    have mnine : m=9 := by rw [edge,lone] at odd; omega
    exact Or.inl ⟨edge,lone,mnine⟩
  · have large : 10≤a := by omega
    have rs : (a+l)%10+10=a+l := by omega
    have ra : a%10+10=a := by omega
    exact Or.inr ⟨large,by omega⟩

private theorem next_lift (offset m t g x : Nat)
    (ho : offset≤8) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low : g=(m+t)/10)
    (step : x=(10+offset+g)%10+(m+1)%10) :
    (g=0 ∧ m≤8 ∧ x=offset+m+1) ∨
    (g=0 ∧ m=9 ∧ t=0 ∧ x=offset) ∨
    (g=1 ∧ m=9 ∧ t=1 ∧ x=offset+1) ∨
    (g=1 ∧ 10≤m ∧ x+8=offset+m) := by
  have first : (10+offset+g)%10=offset+g := by omega
  rw [first] at step
  have band : 10*g≤m+t ∧ m+t≤10*g+9 := by omega
  by_cases zero : g=0
  · by_cases edge : m=9
    · have rem : (m+1)%10=0 := by omega
      rw [rem] at step
      exact Or.inr (Or.inl ⟨zero,edge,by omega,by omega⟩)
    · have small : m≤8 := by omega
      have rem : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
      rw [rem] at step
      exact Or.inl ⟨zero,small,by omega⟩
  · have one : g=1 := by omega
    by_cases edge : m=9
    · have rem : (m+1)%10=0 := by omega
      rw [rem] at step
      exact Or.inr (Or.inr (Or.inl ⟨one,edge,by omega,by omega⟩))
    · have large : 10≤m := by omega
      have rem : (m+1)%10+10=m+1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨one,large,by omega⟩))

/-- Pair (5,0) forces its unique earlier depth-eleven lift. -/
theorem high_five_lift (a l m t g : Nat)
    (hl : l≤1) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low9 : 0=(a+l)/10) (odd9 : m=(a+l)%10+a%10)
    (low10 : g=(m+t)/10) (even10 : 10=(10+g)%10+(m+1)%10) :
    a=9 ∧ l=0 ∧ m=18 ∧ g=1 := by
  obtain ⟨small,linear⟩ := zero_lift a l m hl low9 odd9
  have next := next_lift 0 m t g 10 (by decide) hm ht hg low10
    (by simpa only [Nat.add_zero] using even10)
  rcases next with h | h | h | h <;> omega

/-- Pair (6,1) retains two earlier depth-eleven lifts. -/
theorem high_six_lifts (a l m t g : Nat)
    (ha : a≤18) (hl : l≤1) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low9 : 1=(a+l)/10) (odd9 : m=(a+l)%10+a%10)
    (low10 : g=(m+t)/10) (even10 : 5=(13+g)%10+(m+1)%10) :
    (a=10 ∧ l=1 ∧ m=1 ∧ g=0) ∨ (a=15 ∧ l=0 ∧ m=10 ∧ g=1) := by
  have first := one_lift a l m ha hl low9 odd9
  have next := next_lift 3 m t g 5 (by decide) hm ht hg low10 even10
  rcases first with h | h <;> rcases next with k | k | k | k <;> omega

/-- The x=5 arm of pair (7,1) forces t=0 and keeps two a values. -/
theorem high_seven_low_lifts (a l m t g : Nat)
    (ha : a≤18) (hl : l≤1) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low9 : 1=(a+l)/10) (odd9 : m=(a+l)%10+a%10)
    (low10 : g=(m+t)/10) (even10 : 5=(15+g)%10+(m+1)%10) :
    (a=9 ∨ a=14) ∧ l=1 ∧ m=9 ∧ t=0 ∧ g=0 := by
  have first := one_lift a l m ha hl low9 odd9
  have next := next_lift 5 m t g 5 (by decide) hm ht hg low10 even10
  rcases first with h | h <;> rcases next with k | k | k | k <;> omega

/-- The x=6 arm of pair (7,1) retains the exceptional m=9 carry. -/
theorem high_seven_high_lifts (a l m t g : Nat)
    (ha : a≤18) (hl : l≤1) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low9 : 1=(a+l)/10) (odd9 : m=(a+l)%10+a%10)
    (low10 : g=(m+t)/10) (even10 : 6=(15+g)%10+(m+1)%10) :
    (a=10 ∧ l=0 ∧ m=0 ∧ g=0) ∨
    ((a=9 ∨ a=14) ∧ l=1 ∧ m=9 ∧ t=1 ∧ g=1) := by
  have first := one_lift a l m ha hl low9 odd9
  have next := next_lift 5 m t g 6 (by decide) hm ht hg low10 even10
  rcases first with h | h <;> rcases next with k | k | k | k <;> omega

/-- The x=10 arm of pair (8,1) retains two earlier depth-eleven lifts. -/
theorem high_eight_low_lifts (a l m t g : Nat)
    (ha : a≤18) (hl : l≤1) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low9 : 1=(a+l)/10) (odd9 : m=(a+l)%10+a%10)
    (low10 : g=(m+t)/10) (even10 : 10=(17+g)%10+(m+1)%10) :
    (a=11 ∧ l=0 ∧ m=2 ∧ g=0) ∨ (a=15 ∧ l=1 ∧ m=11 ∧ g=1) := by
  have first := one_lift a l m ha hl low9 odd9
  have next := next_lift 7 m t g 10 (by decide) hm ht hg low10 even10
  rcases first with h | h <;> rcases next with k | k | k | k <;> omega

/-- The x=15 arm of pair (8,1) retains two earlier depth-eleven lifts. -/
theorem high_eight_high_lifts (a l m t g : Nat)
    (ha : a≤18) (hl : l≤1) (hm : m≤18) (ht : t≤1) (hg : g≤1)
    (low9 : 1=(a+l)/10) (odd9 : m=(a+l)%10+a%10)
    (low10 : g=(m+t)/10) (even10 : 15=(17+g)%10+(m+1)%10) :
    (a=13 ∧ l=1 ∧ m=7 ∧ g=0) ∨ (a=18 ∧ l=0 ∧ m=16 ∧ g=1) := by
  have first := one_lift a l m ha hl low9 odd9
  have next := next_lift 7 m t g 15 (by decide) hm ht hg low10 even10
  rcases first with h | h <;> rcases next with k | k | k | k <;> omega

/-- The high-five shared later modes retain their exact depth-twelve residues. -/
theorem high_five_next_modes (q t u : Nat) (hq : q≤18) (ht : t≤1)
    (later : u=13 ∨ u=18) (step : u=(18+t)%10+(q+1)%10) :
    (u=13 ∧ ((t=0 ∧ (q=4 ∨ q=14)) ∨ (t=1 ∧ (q=3 ∨ q=13)))) ∨
    (u=18 ∧ t=1 ∧ (q=8 ∨ q=18)) := by
  rcases later with h | h <;> omega

#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_five_lift
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_six_lifts
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_seven_low_lifts
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_seven_high_lifts
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_eight_low_lifts
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_eight_high_lifts
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar.high_five_next_modes
end UniformSixRelaxationProbe.Query22C0HighPairEleventhScalar
