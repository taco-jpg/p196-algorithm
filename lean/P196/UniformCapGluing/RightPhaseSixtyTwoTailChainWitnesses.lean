import P196.UniformCapGluing.RightPhaseSixtyTwoTailNineDescent

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The five-row residual TailChain is satisfiable for every binary border pair.
These finite witnesses are not full physical cap witnesses or actual196 entries.
Their purpose is to retain the exact boundary of the residual-word abstraction.
-/
namespace N76RightPhaseSixtyTwoTailChainWitnesses
open N76RightPhaseSixtyTwoTailNineDescent N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false

private theorem witness00 :
    TailChain [14,5,14] [4,10,10] [10,1,1] [0,2,2] [1,4,4] 0 0 := by
  exact {
    boundedB := by simp [BoundedWord]
    boundedC := by simp [BoundedWord]
    boundedD := by simp [BoundedWord]
    boundedE := by simp [BoundedWord]
    boundedF := by simp [BoundedWord]
    borderL := by decide
    borderM := by decide
    step62 := by decide
    step63 := by decide
    step64 := by decide
    step65 := by decide
    exitB := by decide
    exitC := by decide
    exitD := by decide
    exitE := by decide
    exitF := by decide }

private theorem witness01 :
    TailChain [14,1,10,4] [4,6,2,5] [9,12,4,10] [9,2,7,5] [9,5,14,10] 0 1 := by
  exact {
    boundedB := by simp [BoundedWord]
    boundedC := by simp [BoundedWord]
    boundedD := by simp [BoundedWord]
    boundedE := by simp [BoundedWord]
    boundedF := by simp [BoundedWord]
    borderL := by decide
    borderM := by decide
    step62 := by decide
    step63 := by decide
    step64 := by decide
    step65 := by decide
    exitB := by decide
    exitC := by decide
    exitD := by decide
    exitE := by decide
    exitF := by decide }

private theorem witness10 :
    TailChain [14,6,13] [4,11,10] [10,3,1] [0,4,4] [1,8,8] 1 0 := by
  exact {
    boundedB := by simp [BoundedWord]
    boundedC := by simp [BoundedWord]
    boundedD := by simp [BoundedWord]
    boundedE := by simp [BoundedWord]
    boundedF := by simp [BoundedWord]
    borderL := by decide
    borderM := by decide
    step62 := by decide
    step63 := by decide
    step64 := by decide
    step65 := by decide
    exitB := by decide
    exitC := by decide
    exitD := by decide
    exitE := by decide
    exitF := by decide }

private theorem witness11 :
    TailChain [14,10,10,13] [4,6,2,5] [9,12,4,10] [9,2,7,5] [9,5,14,10] 1 1 := by
  exact {
    boundedB := by simp [BoundedWord]
    boundedC := by simp [BoundedWord]
    boundedD := by simp [BoundedWord]
    boundedE := by simp [BoundedWord]
    boundedF := by simp [BoundedWord]
    borderL := by decide
    borderM := by decide
    step62 := by decide
    step63 := by decide
    step64 := by decide
    step65 := by decide
    exitB := by decide
    exitC := by decide
    exitD := by decide
    exitE := by decide
    exitF := by decide }

theorem tail_chain_each_binary_border
    (L M : Nat) (hL : L≤1) (hM : M≤1) :
    ∃ B C D E F : List Nat,TailChain B C D E F L M := by
  have lc : L=0 ∨ L=1 := by omega
  have mc : M=0 ∨ M=1 := by omega
  rcases lc with rfl | rfl <;> rcases mc with rfl | rfl
  · exact ⟨[14,5,14],[4,10,10],[10,1,1],[0,2,2],[1,4,4],witness00⟩
  · exact ⟨[14,1,10,4],[4,6,2,5],[9,12,4,10],[9,2,7,5],[9,5,14,10],witness01⟩
  · exact ⟨[14,6,13],[4,11,10],[10,3,1],[0,4,4],[1,8,8],witness10⟩
  · exact ⟨[14,10,10,13],[4,6,2,5],[9,12,4,10],[9,2,7,5],[9,5,14,10],witness11⟩

/-- The four additional complete-boundary correlations also admit finite witnesses. -/
theorem correlated_tail_chain_each_first_border
    (L : Nat) (hL : L≤1) :
    ∃ B C D E F : List Nat,
      TailChain B C D E F L 1 ∧
      L=(if exitCarry B 0=0 then 0 else 1) ∧
      1=(if exitCarry D 0=0 then 0 else 1) ∧
      exitCarry C 1=0 ∧ exitCarry E 1=0 := by
  have lc : L=0 ∨ L=1 := by omega
  rcases lc with rfl | rfl
  · exact ⟨[14,1,10,4],[4,6,2,5],[9,12,4,10],[9,2,7,5],[9,5,14,10],
      witness01,by decide,by decide,by decide,by decide⟩
  · exact ⟨[14,10,10,13],[4,6,2,5],[9,12,4,10],[9,2,7,5],[9,5,14,10],
      witness11,by decide,by decide,by decide,by decide⟩

/-- Further complete predecessor and successor residual equations still admit finite words. -/
theorem extended_residual_each_first_border
    (L : Nat) (hL : L≤1) :
    ∃ A B C D E F G H : List Nat,
      BoundedWord A ∧ BoundedWord G ∧ BoundedWord H ∧
      TailChain B C D E F L 1 ∧
      L=(if exitCarry B 0=0 then 0 else 1) ∧
      1=(if exitCarry D 0=0 then 0 else 1) ∧
      exitCarry C 1=0 ∧ exitCarry E 1=0 ∧
      aligned A 0 0=B ∧ exitCarry A.reverse 0=1 ∧ exitCarry A 0=0 ∧
      window F 0 0 [if exitCarry F 0=0 then 4 else 5] [9] []=G++[5] ∧
      exitCarry G.reverse 0=1 ∧ exitCarry G 0=0 ∧
      aligned G 0 0=H ∧ exitCarry H.reverse 1=1 := by
  have lc : L=0 ∨ L=1 := by omega
  rcases lc with rfl | rfl
  · exact ⟨[17,0,5,2],[14,1,10,4],[4,6,2,5],[9,12,4,10],
      [9,2,7,5],[9,5,14,10],[18,14,10,6],[17,10,1,13],
      by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],
      witness01,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide⟩
  · exact ⟨[17,4,15,6],[14,10,10,13],[4,6,2,5],[9,12,4,10],
      [9,2,7,5],[9,5,14,10],[18,14,10,6],[17,10,1,13],
      by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],
      witness11,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide⟩

#print axioms tail_chain_each_binary_border
#print axioms correlated_tail_chain_each_first_border
#print axioms extended_residual_each_first_border
end N76RightPhaseSixtyTwoTailChainWitnesses
