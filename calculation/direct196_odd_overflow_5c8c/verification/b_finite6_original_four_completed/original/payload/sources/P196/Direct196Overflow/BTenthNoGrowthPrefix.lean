import P196.Direct196Overflow.BNinthGrowthRelation

/-!
SOURCE_ONLY_UNCOMPILED.
The existing ninth-row growth rule leaves four binary choices for w,y,x.
For every one of those choices, a growing tenth row cannot emit the
SAME four D columns11,11,0,0. No guard, centre or further zero run is used.
The other four ninth-row alternatives are already excluded upstream.
-/
namespace Direct196Overflow.BTenthNoGrowthPrefix
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BNinthGrowthRelation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def tenthInitial (w y x : Nat) : List State :=
  ninthInitial w y x ++ [initial 1]

def firstFour (w y x : Nat) : List (List State) :=
  advance 0 (advance 0 (advance 11 (advance 11 [tenthInitial w y x])))

/-- Only the four alternatives retained by the existing ninth rule are new. -/
theorem finite_allowed_ninth_tenth_prefix_empty :
    firstFour 0 0 1=[] ∧ firstFour 0 1 0=[] ∧
    firstFour 1 0 0=[] ∧ firstFour 1 1 0=[] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide

private theorem four_prefix_member
    (w y x : Nat) (a b c d : List Nat × List State)
    (h0 : a∈productStep (tenthInitial w y x) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0) :
    d.2∈firstFour w y x := by
  have ha : a.2∈advance 11 [tenthInitial w y x] := by
    apply List.mem_flatMap.mpr
    refine ⟨tenthInitial w y x,by simp,?_⟩
    exact List.mem_map.mpr ⟨a,h0,rfl⟩
  have hb : b.2∈advance 11 (advance 11 [tenthInitial w y x]) := by
    apply List.mem_flatMap.mpr
    refine ⟨a.2,ha,?_⟩
    exact List.mem_map.mpr ⟨b,h1,rfl⟩
  have hc : c.2∈advance 0 (advance 11 (advance 11 [tenthInitial w y x])) := by
    apply List.mem_flatMap.mpr
    refine ⟨b.2,hb,?_⟩
    exact List.mem_map.mpr ⟨c,h2,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨c.2,hc,?_⟩
  exact List.mem_map.mpr ⟨d,h3,rfl⟩

/-- The complete existing ninth relation and all four SAME-path memberships
are retained; this contradiction excludes tenth-row growth. -/
theorem growing_tenth_four_columns_impossible
    (w y x : Nat) (hw : w≤1) (hy : y≤1)
    (hrelation : (w=0 ∧ y=0 ∧ x=1) ∨ ((w=1 ∨ y=1) ∧ x=0))
    (a b c d : List Nat × List State)
    (h0 : a∈productStep (tenthInitial w y x) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0) : False := by
  have hp := four_prefix_member w y x a b c d h0 h1 h2 h3
  have empty : firstFour w y x=[] := by
    rcases hrelation with hcase | hcase
    · simpa only [hcase.1,hcase.2.1,hcase.2.2] using
        finite_allowed_ninth_tenth_prefix_empty.1
    · rcases hcase.1 with hwone | hyone
      · have ybits : y=0 ∨ y=1 := by omega
        rcases ybits with hyzero | hyone
        · simpa only [hwone,hyzero,hcase.2] using
            finite_allowed_ninth_tenth_prefix_empty.2.2.1
        · simpa only [hwone,hyone,hcase.2] using
            finite_allowed_ninth_tenth_prefix_empty.2.2.2
      · have wbits : w=0 ∨ w=1 := by omega
        rcases wbits with hwzero | hwone
        · simpa only [hwzero,hyone,hcase.2] using
            finite_allowed_ninth_tenth_prefix_empty.2.1
        · simpa only [hwone,hyone,hcase.2] using
            finite_allowed_ninth_tenth_prefix_empty.2.2.2
  rw [empty] at hp
  simp at hp

#print axioms finite_allowed_ninth_tenth_prefix_empty
#print axioms growing_tenth_four_columns_impossible
end Direct196Overflow.BTenthNoGrowthPrefix
