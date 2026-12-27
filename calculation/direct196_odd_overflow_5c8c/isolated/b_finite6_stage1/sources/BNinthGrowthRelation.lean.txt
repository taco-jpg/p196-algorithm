import P196.Direct196Overflow.BFiveMinimalGapParity

/-!
SOURCE_ONLY_UNCOMPILED.
For the literal nine-row growth pattern00011,w,0,y,x, the first three
output columns11,11,0 force x=1 exactly when w=y=0.
This uses complete SAME-path product memberships, not independent heads.
A separate original-orbit consumer supplies the selected rows and y<=w.
No centre, minimum gap, global guard, or orbit clock is assumed here.
-/
namespace Direct196Overflow.BNinthGrowthRelation
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def ninthInitial (w y x : Nat) : List State :=
  [initial 0,initial 0,initial 0,initial 1,initial 1,
   initial w,initial 0,initial y,initial x]

def firstThree (w y x : Nat) : List (List State) :=
  advance 0 (advance 11 (advance 11 [ninthInitial w y x]))

/-- Exactly the four forbidden binary growth choices are checked. -/
theorem finite_forbidden_ninth_prefixes :
    firstThree 0 0 0=[] ∧ firstThree 0 1 1=[] ∧
    firstThree 1 0 1=[] ∧ firstThree 1 1 1=[] := by
  decide

private theorem three_prefix_member
    (w y x : Nat) (a b c : List Nat × List State)
    (h0 : a∈productStep (ninthInitial w y x) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0) :
    c.2∈firstThree w y x := by
  have ha : a.2∈advance 11 [ninthInitial w y x] := by
    apply List.mem_flatMap.mpr
    refine ⟨ninthInitial w y x,by simp,?_⟩
    exact List.mem_map.mpr ⟨a,h0,rfl⟩
  have hb : b.2∈advance 11 (advance 11 [ninthInitial w y x]) := by
    apply List.mem_flatMap.mpr
    refine ⟨a.2,ha,?_⟩
    exact List.mem_map.mpr ⟨b,h1,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨b.2,hb,?_⟩
  exact List.mem_map.mpr ⟨c,h2,rfl⟩

/-- A necessary growth relation on the SAME three full original columns. -/
theorem literal_ninth_growth_rule
    (w y x : Nat) (hw : w≤1) (hy : y≤1) (hx : x≤1)
    (a b c : List Nat × List State)
    (h0 : a∈productStep (ninthInitial w y x) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0) :
    (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0) := by
  have hp := three_prefix_member w y x a b c h0 h1 h2
  have bw : w=0 ∨ w=1 := by omega
  have byy : y=0 ∨ y=1 := by omega
  have bx : x=0 ∨ x=1 := by omega
  rcases bw with rfl | rfl <;>
    rcases byy with rfl | rfl <;>
    rcases bx with rfl | rfl
  · rw [finite_forbidden_ninth_prefixes.1] at hp
    simp at hp
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · exact Or.inr ⟨Or.inr rfl,rfl⟩
  · rw [finite_forbidden_ninth_prefixes.2.1] at hp
    simp at hp
  · exact Or.inr ⟨Or.inl rfl,rfl⟩
  · rw [finite_forbidden_ninth_prefixes.2.2.1] at hp
    simp at hp
  · exact Or.inr ⟨Or.inl rfl,rfl⟩
  · rw [finite_forbidden_ninth_prefixes.2.2.2] at hp
    simp at hp

/-- The separately supplied guarded-Y conclusion turns the rule into an
exact complementary carry relation between the sixth and ninth rows. -/
theorem ninth_growth_complement
    (w y x : Nat) (hw : w≤1) (hy : y≤1) (hx : x≤1)
    (hy_le : y≤w) (a b c : List Nat × List State)
    (h0 : a∈productStep (ninthInitial w y x) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0) :
    w+x=1 := by
  rcases literal_ninth_growth_rule w y x hw hy hx a b c h0 h1 h2 with
    hcase | hcase
  · omega
  · rcases hcase.1 with hwone | hyone
    · omega
    · omega

#print axioms finite_forbidden_ninth_prefixes
#print axioms literal_ninth_growth_rule
#print axioms ninth_growth_complement
end Direct196Overflow.BNinthGrowthRelation
