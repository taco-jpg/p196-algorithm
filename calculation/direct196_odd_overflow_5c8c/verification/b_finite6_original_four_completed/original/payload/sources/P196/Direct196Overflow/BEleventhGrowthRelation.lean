import P196.Direct196Overflow.BNinthGrowthRelation

/-!
SOURCE_ONLY_UNCOMPILED.
The existing ninth relation and tenth nongrowth leave the literal growth
pattern00011,w,0,y,x,0,u. The SAME four D columns11,11,0,0 force u=w-y.
With the separately supplied guarded-Y conclusion y<=w, this is y+u=w.
No centre, minimum gap, additional guard or stronger orbit clock is used.
-/ 
namespace Direct196Overflow.BEleventhGrowthRelation
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BNinthGrowthRelation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def eleventhInitial (w y x u : Nat) : List State :=
  ninthInitial w y x ++ [initial 0,initial u]

def firstFour (w y x u : Nat) : List (List State) :=
  advance 0 (advance 0 (advance 11 (advance 11 [eleventhInitial w y x u])))

/-- Only the four additional forbidden eleventh choices are evaluated. -/
theorem finite_forbidden_eleventh_prefixes :
    firstFour 0 0 1 1=[] ∧ firstFour 0 1 0 1=[] ∧
    firstFour 1 0 0 0=[] ∧ firstFour 1 1 0 1=[] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide

private theorem four_prefix_member
    (w y x u : Nat) (a b c d : List Nat × List State)
    (h0 : a∈productStep (eleventhInitial w y x u) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0) :
    d.2∈firstFour w y x u := by
  have ha : a.2∈advance 11 [eleventhInitial w y x u] := by
    apply List.mem_flatMap.mpr
    refine ⟨eleventhInitial w y x u,by simp,?_⟩
    exact List.mem_map.mpr ⟨a,h0,rfl⟩
  have hb : b.2∈advance 11 (advance 11 [eleventhInitial w y x u]) := by
    apply List.mem_flatMap.mpr
    refine ⟨a.2,ha,?_⟩
    exact List.mem_map.mpr ⟨b,h1,rfl⟩
  have hc : c.2∈advance 0 (advance 11 (advance 11 [eleventhInitial w y x u])) := by
    apply List.mem_flatMap.mpr
    refine ⟨b.2,hb,?_⟩
    exact List.mem_map.mpr ⟨c,h2,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨c.2,hc,?_⟩
  exact List.mem_map.mpr ⟨d,h3,rfl⟩

/-- A necessary eleventh-row relation retaining the complete existing
ninth relation and all four SAME-path product memberships. -/
theorem literal_eleventh_growth_rule
    (w y x u : Nat) (hw : w≤1) (hy : y≤1) (hu : u≤1)
    (hrelation : (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
    (a b c d : List Nat × List State)
    (h0 : a∈productStep (eleventhInitial w y x u) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0) :
    u=w-y := by
  have hp := four_prefix_member w y x u a b c d h0 h1 h2 h3
  have bw : w=0 ∨ w=1 := by omega
  have byy : y=0 ∨ y=1 := by omega
  have bu : u=0 ∨ u=1 := by omega
  rcases bw with rfl | rfl <;> rcases byy with rfl | rfl
  · have hx : x=1 := by omega
    subst x
    rcases bu with rfl | rfl
    · rfl
    · rw [finite_forbidden_eleventh_prefixes.1] at hp
      simp at hp
  · have hx : x=0 := by omega
    subst x
    rcases bu with rfl | rfl
    · rfl
    · rw [finite_forbidden_eleventh_prefixes.2.1] at hp
      simp at hp
  · have hx : x=0 := by omega
    subst x
    rcases bu with rfl | rfl
    · rw [finite_forbidden_eleventh_prefixes.2.2.1] at hp
      simp at hp
    · rfl
  · have hx : x=0 := by omega
    subst x
    rcases bu with rfl | rfl
    · rfl
    · rw [finite_forbidden_eleventh_prefixes.2.2.2] at hp
      simp at hp

/-- The actual guarded-Y inequality converts truncated subtraction into
the exact balance between the sixth, eighth and eleventh carry bits. -/
theorem eleventh_growth_balance
    (w y x u : Nat) (hw : w≤1) (hy : y≤1) (hu : u≤1)
    (hy_le : y≤w)
    (hrelation : (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
    (a b c d : List Nat × List State)
    (h0 : a∈productStep (eleventhInitial w y x u) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0) :
    y+u=w := by
  have hu_eq := literal_eleventh_growth_rule w y x u hw hy hu
    hrelation a b c d h0 h1 h2 h3
  omega

#print axioms finite_forbidden_eleventh_prefixes
#print axioms literal_eleventh_growth_rule
#print axioms eleventh_growth_balance
end Direct196Overflow.BEleventhGrowthRelation
