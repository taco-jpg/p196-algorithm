import P196.UniformSixRelaxationProbe.Query22TenthCarryCompatibility
import P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile

/-! A necessary depth-ten condition for every SAME36 observed model.
The two zero ninth-depth tail carries are incompatible with the new low9
and odd10 laws. The observed adapter uses the actual shifted old24 window,
not a selected strip or hidden time period. Profile suppliers remain
native-qualified until their exact source chain is accepted. -/
namespace UniformSixRelaxationProbe.Query22TenthObservedTailBoundary
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem scalar_high_ten (p q : Nat) (hp : p≤1)
    (high : q=(10+p)/10) : q=1 := by
  omega

private theorem scalar_high_zero (p q : Nat) (hp : p≤1)
    (high : q=p/10) : q=0 := by
  omega

private theorem scalar_even_zero (a e b : Nat) (hb : b≤1)
    (low : b=(a+e)/10)
    (step : 0=b%10+a%10) : a=0 := by
  have bmod : b%10=b := Nat.mod_eq_of_lt (by omega)
  rw [bmod] at step
  have bzero : b=0 := by omega
  rw [bzero] at low
  have ha : a<10 := by omega
  have amod : a%10=a := Nat.mod_eq_of_lt ha
  rw [amod] at step
  omega

private theorem scalar_odd_zero_impossible (a e : Nat)
    (low : 0=(a+e)/10)
    (step : 0=(a+e)%10+(a+1)%10) : False := by
  have hsum : a+e<10 := by omega
  rw [Nat.mod_eq_of_lt hsum] at step
  have azero : a=0 := by omega
  rw [azero] at step
  omega

private theorem scalar_positive_bit_pair (b c : Nat)
    (hb : b≤1) (hc : c≤1)
    (nozero : b=0 → c=0 → False) :
    1≤b+c ∧ (b=1 ∨ c=1) := by
  by_cases bzero : b=0
  · have cnonzero : c≠0 := fun czero => nozero bzero czero
    have cone : c=1 := by omega
    exact ⟨by omega,Or.inr cone⟩
  · have bone : b=1 := by omega
    exact ⟨by omega,Or.inl bone⟩

private theorem scalar_coefficient_sum (a b : Nat)
    (h : 9≤a ∨ 9≤b) : 9≤a+b := by
  rcases h with ha | hb <;> omega

def Boundary (A L : Nat → Nat → Nat) : Prop :=
  1≤L 7 9+L 9 9 ∧
  (9≤A 7 10 ∨ 9≤A 9 10) ∧
  9≤A 7 10+A 9 10

/-- The all-zero tail-carry arm is excluded by the new spatial layer.
The existing Ninth tail alternatives are retained as explicit premises. -/
theorem ninth_tail_zero_zero_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L)
    (l79zero : L 7 9=0) (l99zero : L 9 9=0) : False := by
  rcases tail with ⟨seven,nine⟩
  have left : A 7 9=10 ∧ A 8 9=0 := by
    rcases seven with ⟨a79,_,a89,_⟩ | ⟨_,l79,_,_,_⟩ | ⟨_,l79,_,_,_⟩
    · exact ⟨a79,a89⟩
    · exact False.elim (Nat.zero_ne_one (l79zero.symm.trans l79))
    · exact False.elim (Nat.zero_ne_one (l79zero.symm.trans l79))
  have right : A 9 9=0 := by
    rcases nine with ⟨a99,_,_,_⟩ | ⟨_,l99,_,_,_⟩
    · exact a99
    · exact False.elim (Nat.zero_ne_one (l99zero.symm.trans l99))
  obtain ⟨a79,a89⟩ := left
  have hh79 : H 7 9=(A 7 9+H 7 8)/10 :=
    r.high 7 (by decide) 9 (by decide) (by decide)
  have h79 : H 7 9=1 :=
    scalar_high_ten (H 7 8) (H 7 9)
      (r.bounds 7 (by decide) 8).2.2
      (by simpa only [a79] using hh79)
  have hh89 : H 8 9=(A 8 9+H 8 8)/10 :=
    r.high 8 (by decide) 9 (by decide) (by decide)
  have h89 : H 8 9=0 :=
    scalar_high_zero (H 8 8) (H 8 9)
      (r.bounds 8 (by decide) 8).2.2
      (by simpa only [a89,Nat.zero_add] using hh89)
  have low89 : L 8 9=(A 8 10+L 8 10)/10 :=
    r.low 8 (by decide) 9 (by decide) (by decide)
  have even89 : A 9 9=(A 8 9+L 8 9)%10+(A 8 10+H 8 9)%10 :=
    r.even 8 (by decide) (by decide) 9 (by decide) (by decide)
  have a810zero : A 8 10=0 :=
    scalar_even_zero (A 8 10) (L 8 10) (L 8 9)
      (r.bounds 8 (by decide) 9).2.1 low89
      (by simpa only [right,a89,h89,Nat.zero_add,Nat.add_zero] using even89)
  have low79 : L 7 9=(A 7 10+L 7 10)/10 :=
    r.low 7 (by decide) 9 (by decide) (by decide)
  have odd710 : A 8 10=(A 7 10+L 7 10)%10+(A 7 10+H 7 9)%10 :=
    r.odd 7 (by decide) (by decide) 10 (by decide) (by decide)
  exact scalar_odd_zero_impossible (A 7 10) (L 7 10)
    (by simpa only [l79zero] using low79)
    (by simpa only [a810zero,h79] using odd710)

theorem tenth_tail_boundary_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L) :
    Boundary A L := by
  obtain ⟨carry,one⟩ :=
    scalar_positive_bit_pair (L 7 9) (L 9 9)
      (r.bounds 7 (by decide) 9).2.1
      (r.bounds 9 (by decide) 9).2.1
      (fun h7 h9 => ninth_tail_zero_zero_excluded r tail h7 h9)
  have coefficient : 9≤A 7 10 ∨ 9≤A 9 10 := by
    rcases one with h7 | h9
    · exact Or.inl
        (Query22TenthCarryCompatibility.low_nine_one_forces_tenth_at_least_nine
          r 7 (by decide) h7)
    · exact Or.inr
        (Query22TenthCarryCompatibility.low_nine_one_forces_tenth_at_least_nine
          r 9 (by decide) h9)
  exact ⟨carry,coefficient,scalar_coefficient_sum _ _ coefficient⟩

/-- Every same-array three-lap observed Tenth model obeys this boundary.
The later old24 rules and observations are projections of the actual
ThirdNinth base, with shift twelve and no hidden coordinate identifications. -/
theorem observed_tenth_tail_boundary {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) :
    Boundary A L := by
  have tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L :=
    Query22NinthOverlapTailProfile.ninth_overlap_tail_profile A L H
      r.base.current values.1 inlets.1
      r.base.shifted.base values.2 inlets.2
  exact tenth_tail_boundary_core r tail

#print axioms UniformSixRelaxationProbe.Query22TenthObservedTailBoundary.ninth_tail_zero_zero_excluded
#print axioms UniformSixRelaxationProbe.Query22TenthObservedTailBoundary.tenth_tail_boundary_core
#print axioms UniformSixRelaxationProbe.Query22TenthObservedTailBoundary.observed_tenth_tail_boundary
end UniformSixRelaxationProbe.Query22TenthObservedTailBoundary
