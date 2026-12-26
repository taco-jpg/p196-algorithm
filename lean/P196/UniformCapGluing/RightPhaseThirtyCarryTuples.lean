import P196.UniformCapGluing.RightPhaseThirtySecondSelection

/-!
SOURCE ONLY, UNCOMPILED.
Couple the accepted phase25-to30 identity with the phase31 selector.
The five alternatives below use the actual drop3 exits at phases25,27,29,30.
The inlet at phase30 is its original frame inlet1; no independent carry is
substituted. This is a necessary case table for the remaining shared-suffix
analysis. It is not a cap construction or an exclusion of all five cases.
The underlying selector and trace receive no additional discovery credit.
-/
namespace N76RightPhaseThirtyCarryTuples
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact private support copy from the accepted SmallToThirty source. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem select_five_actual_tuples
    (c25 c30 k25 k27 k29 k30 : Nat)
    (_h25 : c25=8 ∨ c25=9)
    (h30 : c30=5 ∨ c30=6 ∨ c30=8 ∨ c30=9 ∨ c30=14)
    (b25 : k25≤1) (b27 : k27≤1) (b29 : k29≤1)
    (relation : c30+61=8*c25+4*k25+2*k27+k29)
    (nine : c30=9 → k30=1) :
    (c25=8 ∧ c30=5 ∧ k25=0 ∧ k27=1 ∧ k29=0) ∨
    (c25=8 ∧ c30=6 ∧ k25=0 ∧ k27=1 ∧ k29=1) ∨
    (c25=8 ∧ c30=8 ∧ k25=1 ∧ k27=0 ∧ k29=1) ∨
    (c25=8 ∧ c30=9 ∧ k25=1 ∧ k27=1 ∧ k29=0 ∧ k30=1) ∨
    (c25=9 ∧ c30=14 ∧ k25=0 ∧ k27=1 ∧ k29=1) := by
  rcases h30 with h5|h6|h8|h9|h14
  · exact Or.inl ⟨by omega,h5,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,h6,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨by omega,h8,by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega,h9,by omega,by omega,by omega,nine h9⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by omega,h14,by omega,by omega,by omega⟩)))

/-- The small actual phase23 prefix reaches one of these five phase30
carry cases. Every K value is the exit of that same physical row. -/
theorem right228_phase23_small_phase30_actual_carry_cases
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (coeff (R 25) 2=8 ∧ coeff (R 30) 2=5 ∧ K 25=0 ∧ K 27=1 ∧ K 29=0) ∨
    (coeff (R 25) 2=8 ∧ coeff (R 30) 2=6 ∧ K 25=0 ∧ K 27=1 ∧ K 29=1) ∨
    (coeff (R 25) 2=8 ∧ coeff (R 30) 2=8 ∧ K 25=1 ∧ K 27=0 ∧ K 29=1) ∨
    (coeff (R 25) 2=8 ∧ coeff (R 30) 2=9 ∧ K 25=1 ∧ K 27=1 ∧ K 29=0 ∧ K 30=1) ∨
    (coeff (R 25) 2=9 ∧ coeff (R 30) 2=14 ∧ K 25=0 ∧ K 27=1 ∧ K 29=1) := by
  dsimp only
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  have trace :=
    N76RightPhaseTwentyThreeSmallToThirty.right228_phase23_prefix1013_small_to_phase30_prefix26
      R h hw a23 b23 c23
  dsimp only at trace
  obtain ⟨h25,_a26,_b26,_a27,_b27,_a28,_b28,_a29,_b29,a30,b30,
    relation,lo30,hi30⟩ := trace
  have selected :=
    N76RightPhaseThirtySecondSelection.right228_phase30_prefix26_third_options
      R h hw a30 b30 lo30 hi30
  have bound25 : K 25≤1 := actual_suffix_bound R h (25 : Fin 228) 3
  have bound27 : K 27≤1 := actual_suffix_bound R h (27 : Fin 228) 3
  have bound29 : K 29≤1 := actual_suffix_bound R h (29 : Fin 228) 3
  have same_relation :
      coeff (R 30) 2+61=8*coeff (R 25) 2+4*K 25+2*K 27+K 29 := relation
  have same_nine : coeff (R 30) 2=9 → K 30=1 := selected.2
  exact select_five_actual_tuples (coeff (R 25) 2) (coeff (R 30) 2)
    (K 25) (K 27) (K 29) (K 30) h25 selected.1
    bound25 bound27 bound29 same_relation same_nine

end N76RightPhaseThirtyCarryTuples
#print axioms N76RightPhaseThirtyCarryTuples.right228_phase23_small_phase30_actual_carry_cases
