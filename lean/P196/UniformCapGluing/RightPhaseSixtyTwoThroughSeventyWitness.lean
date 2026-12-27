import P196.UniformCapGluing.RightPhaseSixtyTwoTailNineDescent

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
This joint finite residual model also satisfies the complete68--70
continuation and the earlier terminal9 / later terminal1 alternative.
Its next reverse exit is0, so it does not satisfy the required physical
phase71 exit1. No complete cap or actual196 entry is asserted.
-/
namespace N76RightPhaseSixtyTwoThroughSeventyWitness
open N76RightPhaseSixtyTwoTailNineDescent N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false

private theorem through_seventy_chain :
    TailChain [15,9,3,10,4] [5,5,13,4,5] [11,11,6,9,10]
      [1,4,8,16,0] [3,8,17,12,1] 0 1 := by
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

/-- A complete finite continuation through70 still fails the next required reverse exit. -/
theorem residual_through_seventy_with_zero_next_exit :
    ∃ A B C D E F G H Z U V W T HP Q : List Nat,
      BoundedWord A ∧ BoundedWord G ∧ BoundedWord H ∧
      BoundedWord Z ∧ BoundedWord U ∧ BoundedWord V ∧ BoundedWord W ∧
      TailChain B C D E F 0 1 ∧
      0=(if exitCarry B 0=0 then 0 else 1) ∧
      1=(if exitCarry D 0=0 then 0 else 1) ∧
      exitCarry C 1=0 ∧ exitCarry E 1=0 ∧
      aligned A 0 0=B ∧ exitCarry A.reverse 0=1 ∧ exitCarry A 0=0 ∧
      window F 0 0 [if exitCarry F 0=0 then 4 else 5] [9] []=G++[5] ∧
      exitCarry G.reverse 0=1 ∧ exitCarry G 0=0 ∧
      aligned G 0 0=H ∧ exitCarry H.reverse 1=0 ∧
      F=T++[1] ∧ H=HP++[9] ∧
      window H 0 1 [if exitCarry H 0=0 then 0 else 1]
        [(9+exitCarry H.reverse 1)%10] []=Z ∧
      U=(14+exitCarry H.reverse 1)::Z ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 1=0 ∧
      aligned U 1 0=V ∧ V=Q++[1] ∧
      window V 0 0 [if exitCarry V 0=0 then 4 else 5]
        [(8+exitCarry V.reverse 0)%10] []=W++[5] ∧
      exitCarry W.reverse 0=0 := by
  refine ⟨[17,14,1,5,2],[15,9,3,10,4],[5,5,13,4,5],
    [11,11,6,9,10],[1,4,8,16,0],[3,8,17,12,1],
    [12,11,16,11,4],[5,4,14,3,9],[14,9,9,8,13,0],
    [14,14,9,9,8,13,0],[10,9,9,9,18,6,1],[9,1,0,0,9,15,7],
    [3,8,17,12],[5,4,14,3],[10,9,9,9,18,6],?_⟩
  exact ⟨by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],
    by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],
    by simp [BoundedWord],through_seventy_chain,by decide⟩

private theorem through_seventy_one_chain :
    TailChain [9,15,9,3,10,4] [9,5,5,13,4,5] [9,11,11,6,9,10]
      [9,1,4,8,16,0] [9,3,8,17,12,1] 0 1 := by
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

/-- A complete finite continuation satisfies the required phase71 exits,
but its next shifted window has terminal seven instead of five. -/
theorem residual_through_seventy_one_with_terminal_seven :
    ∃ A B C D E F G H Z U V W X Y T HP Q : List Nat,
      BoundedWord A ∧ BoundedWord G ∧ BoundedWord H ∧
      BoundedWord Z ∧ BoundedWord U ∧ BoundedWord V ∧ BoundedWord W ∧
      BoundedWord X ∧ BoundedWord Y ∧
      TailChain B C D E F 0 1 ∧
      0=(if exitCarry B 0=0 then 0 else 1) ∧
      1=(if exitCarry D 0=0 then 0 else 1) ∧
      exitCarry C 1=0 ∧ exitCarry E 1=0 ∧
      aligned A 0 0=B ∧ exitCarry A.reverse 0=1 ∧ exitCarry A 0=0 ∧
      window F 0 0 [if exitCarry F 0=0 then 4 else 5] [9] []=G++[5] ∧
      exitCarry G.reverse 0=1 ∧ exitCarry G 0=0 ∧
      aligned G 0 0=H ∧ exitCarry H.reverse 1=1 ∧
      F=T++[1] ∧ H=HP++[9] ∧
      window H 0 1 [if exitCarry H 0=0 then 0 else 1]
        [(9+exitCarry H.reverse 1)%10] []=Z ∧
      U=(14+exitCarry H.reverse 1)::Z ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 1=0 ∧
      aligned U 1 0=V ∧ V=Q++[1] ∧
      window V 0 0 [if exitCarry V 0=0 then 4 else 5]
        [(8+exitCarry V.reverse 0)%10] []=W++[5] ∧
      exitCarry W.reverse 0=1 ∧ exitCarry W 1=0 ∧
      aligned W 1 0=X ∧
      window X 1 1 [if exitCarry X 1=0 then 0 else 1]
        [exitCarry X.reverse 1] []=Y++[7] := by
  refine ⟨[9,17,14,1,5,2],
    [9,15,9,3,10,4],
    [9,5,5,13,4,5],
    [9,11,11,6,9,10],
    [9,1,4,8,16,0],
    [9,3,8,17,12,1],
    [18,12,11,16,11,4],
    [17,6,4,14,3,9],
    [7,14,10,9,8,13,0],
    [15,7,14,10,9,8,13,0],
    [11,16,9,1,9,18,6,1],
    [10,9,6,11,11,8,15,7],
    [1,9,14,3,3,18,10,15],
    [2,11,4,8,6,12,10,7],
    [9,3,8,17,12],
    [17,6,4,14,3],
    [11,16,9,1,9,18,6],?_⟩
  exact ⟨by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],
    through_seventy_one_chain,by decide⟩

private theorem through_seventy_five_chain :
    TailChain [16,1,18,12,10,4] [6,8,10,12,4,5] [13,17,1,5,9,10]
      [3,12,9,6,15,0] [8,4,9,14,10,1] 0 1 := by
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

/-- A finite residual model retains final one at phase66 and satisfies every
stated whole-word relation through phase75. This is not a complete Right228 cap. -/
theorem residual_through_seventy_five_with_tail_one :
    ∃ A B C D E F G H Z U V W X Y Q T FP HP VP QP : List Nat,
      BoundedWord A ∧ BoundedWord G ∧ BoundedWord H ∧
      BoundedWord Z ∧ BoundedWord U ∧ BoundedWord V ∧ BoundedWord W ∧
      BoundedWord X ∧ BoundedWord Y ∧ BoundedWord Q ∧ BoundedWord T ∧
      TailChain B C D E F 0 1 ∧
      0=(if exitCarry B 0=0 then 0 else 1) ∧
      1=(if exitCarry D 0=0 then 0 else 1) ∧
      exitCarry C 1=0 ∧ exitCarry E 1=0 ∧
      aligned A 0 0=B ∧ exitCarry A.reverse 0=1 ∧ exitCarry A 0=0 ∧
      window F 0 0 [if exitCarry F 0=0 then 4 else 5] [9] []=G++[5] ∧
      exitCarry G.reverse 0=1 ∧ exitCarry G 0=0 ∧
      aligned G 0 0=H ∧ exitCarry H.reverse 1=1 ∧
      F=FP++[1] ∧ H=HP++[4] ∧
      window H 0 1 [if exitCarry H 0=0 then 0 else 1]
        [(9+exitCarry H.reverse 1)%10] []=Z ∧
      U=(14+exitCarry H.reverse 1)::Z ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 1=0 ∧
      aligned U 1 0=V ∧ V=VP++[10] ∧
      window V 0 0 [if exitCarry V 0=0 then 4 else 5]
        [(8+exitCarry V.reverse 0)%10] []=W++[5] ∧
      exitCarry W.reverse 0=1 ∧ exitCarry W 1=0 ∧
      aligned W 1 0=X ∧
      window X 1 1 [if exitCarry X 1=0 then 0 else 1]
        [exitCarry X.reverse 1] []=Y++[5] ∧
      exitCarry Y 0=0 ∧ aligned Y 0 0=Q ∧ Q=QP++[10] ∧
      window Q 1 1 [if exitCarry Q 1=0 then 0 else 1]
        [5+exitCarry Y.reverse 0+exitCarry Q.reverse 1] []=T++[2] ∧
      exitCarry T 0=0 := by
  refine ⟨[18,0,9,6,5,2],
    [16,1,18,12,10,4],
    [6,8,10,12,4,5],
    [13,17,1,5,9,10],
    [3,12,9,6,15,0],
    [8,4,9,14,10,1],
    [17,12,14,4,6,2],
    [15,6,9,9,12,4],
    [5,12,16,9,2,7,5],
    [15,5,12,16,9,2,7,5],
    [11,12,5,13,9,5,14,10],
    [10,5,8,9,3,15,10,6],
    [1,11,16,18,7,11,1,13],
    [2,3,9,16,16,9,3,5],
    [4,7,9,13,13,9,7,10],
    [10,11,17,3,8,3,17,8],
    [8,4,9,14,10],
    [15,6,9,9,12],
    [11,12,5,13,9,5,14],
    [4,7,9,13,13,9,7],?_⟩
  exact ⟨by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],by simp [BoundedWord],
    through_seventy_five_chain,by decide⟩

#print axioms residual_through_seventy_with_zero_next_exit
#print axioms residual_through_seventy_one_with_terminal_seven
#print axioms residual_through_seventy_five_with_tail_one
end N76RightPhaseSixtyTwoThroughSeventyWitness
