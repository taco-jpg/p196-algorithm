import H3AltPathFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

/-- The actual group ignores each letter other than 3; hence a
    literal unit repeat of any other symbol preserves its action. -/
theorem h3a_group_insert (q : Nat) (hq : q≠3) (xs ys : List Nat) (n : Nat) :
    h3Group.run h3Group.start ((xs++List.replicate n q)++ys)=h3Group.run h3Group.start (xs++ys) := by
  simp only [DFA.run_append]
  rw [h3_group_unmarked (List.replicate n q) _ (by simp [hq,Ne.symm hq])]

theorem h3a_group_uGZero (n : Nat) : h3Group.run h3Group.start (h3aUGZero n).pairs=0 := by
  unfold h3aUGZero h3aInGZero
  rw [h3a_group_insert 0 (by decide)]; decide
theorem h3a_group_vGZero (n : Nat) : h3Group.run h3Group.start (h3aVGZero n).pairs=0 := by
  unfold h3aVGZero h3aOutGZero
  rw [h3a_group_insert 0 (by decide)]; decide
theorem h3a_lenGZero (n : Nat) : (h3aUGZero n).pairs.length=3+n := by
  simp [h3aUGZero,h3aInGZero] <;> omega
theorem h3a_edgeGZero (r : Fin 2) : H3RFullEdge h3iAlt h3aDeniedZero r 0 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3a_familyGZero h3a_group_uGZero h3a_group_vGZero h3a_lenGZero
theorem h3a_group_uGOne (n : Nat) : h3Group.run h3Group.start (h3aUGOne n).pairs=1 := by
  unfold h3aUGOne h3aInGOne
  rw [h3a_group_insert 4 (by decide)]; decide
theorem h3a_group_vGOne (n : Nat) : h3Group.run h3Group.start (h3aVGOne n).pairs=1 := by
  unfold h3aVGOne h3aOutGOne
  rw [h3a_group_insert 8 (by decide)]; decide
theorem h3a_lenGOne (n : Nat) : (h3aUGOne n).pairs.length=3+n := by
  simp [h3aUGOne,h3aInGOne] <;> omega
theorem h3a_edgeGOne (r : Fin 2) : H3RFullEdge h3iAlt h3aCell1 r 1 1 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 3 h3a_familyGOne h3a_group_uGOne h3a_group_vGOne h3a_lenGOne
theorem h3a_group_uNext (n : Nat) : h3Group.run h3Group.start (h3aUNext n).pairs=1 := by
  unfold h3aUNext h3aInNext
  rw [h3a_group_insert 8 (by decide)]; decide
theorem h3a_group_vNext (n : Nat) : h3Group.run h3Group.start (h3aVNext n).pairs=0 := by
  unfold h3aVNext h3aOutNext
  rw [h3a_group_insert 16 (by decide)]; decide
theorem h3a_lenNext (n : Nat) : (h3aUNext n).pairs.length=5+n := by
  simp [h3aUNext,h3aInNext] <;> omega
theorem h3a_edgeNext (r : Fin 2) : H3RFullEdge h3aCell1 h3aCell2 r 1 0 :=
  h3r_unit_cofinal _ _ _ _ r _ _ 5 h3a_familyNext h3a_group_uNext h3a_group_vNext h3a_lenNext
theorem h3a_group_uEven (n : Nat) : h3Group.run h3Group.start (h3aUEven n).pairs=0 := by
  apply h3r_group_zero
  simp [h3aUEven,h3aInEven,h3r_repeatPair_no3 5 4 n (by decide) (by decide)]
theorem h3a_group_vEven (n : Nat) : h3Group.run h3Group.start (h3aVEven n).pairs=0 := by
  apply h3r_group_zero
  simp [h3aVEven,h3aOutEven,h3r_repeatPair_no3 10 8 n (by decide) (by decide)]
theorem h3a_lenEven (n : Nat) : (h3aUEven n).pairs.length=6+2*n := by
  simp [h3aUEven,h3aInEven,repeat_pair_length] <;> omega
theorem h3a_group_uOdd (n : Nat) : h3Group.run h3Group.start (h3aUOdd n).pairs=0 := by
  apply h3r_group_zero
  simp [h3aUOdd,h3aInOdd,h3r_repeatPair_no3 4 5 n (by decide) (by decide)]
theorem h3a_group_vOdd (n : Nat) : h3Group.run h3Group.start (h3aVOdd n).pairs=0 := by
  apply h3r_group_zero
  simp [h3aVOdd,h3aOutOdd,h3r_repeatPair_no3 8 10 n (by decide) (by decide)]
theorem h3a_lenOdd (n : Nat) : (h3aUOdd n).pairs.length=5+2*n := by
  simp [h3aUOdd,h3aInOdd,repeat_pair_length] <;> omega

theorem h3a_edgeDenied (r : Fin 2) : H3RFullEdge h3aCell2 h3aDeniedOne r 0 0 := by
  have hr : r=0 ∨ r=1 := by have := r.isLt; omega
  rcases hr with rfl|rfl
  · apply h3r_family_cofinal _ _ _ _ _ _ _ h3a_familyEven h3a_group_uEven h3a_group_vEven
    intro B
    refine ⟨B,?_,?_⟩ <;> rw [h3a_lenEven] <;> omega
  · apply h3r_family_cofinal _ _ _ _ _ _ _ h3a_familyOdd h3a_group_uOdd h3a_group_vOdd
    intro B
    refine ⟨B,?_,?_⟩ <;> rw [h3a_lenOdd] <;> omega

#print axioms h3a_group_insert
#print axioms h3a_group_uGZero
#print axioms h3a_group_vGZero
#print axioms h3a_lenGZero
#print axioms h3a_edgeGZero
#print axioms h3a_group_uGOne
#print axioms h3a_group_vGOne
#print axioms h3a_lenGOne
#print axioms h3a_edgeGOne
#print axioms h3a_group_uNext
#print axioms h3a_group_vNext
#print axioms h3a_lenNext
#print axioms h3a_edgeNext
#print axioms h3a_group_uEven
#print axioms h3a_group_vEven
#print axioms h3a_lenEven
#print axioms h3a_group_uOdd
#print axioms h3a_group_vOdd
#print axioms h3a_lenOdd
#print axioms h3a_edgeDenied
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
