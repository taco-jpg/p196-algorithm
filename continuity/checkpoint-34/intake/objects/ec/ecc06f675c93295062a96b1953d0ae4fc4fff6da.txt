import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact late-word examples for the two remaining D source heads.
Complete maps38 through52 and six terminal-state witnesses are supplied.
Earlier phase30/32/34/36 maps and ReturningLeftCap are not supplied.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DRemainingLateWitnesses

structure CompleteSegment (Z U T S P L H N V : List Nat) : Prop where
  bounded37 : bounded Z
  bounded39 : bounded U
  bounded41 : bounded T
  bounded43 : bounded S
  bounded45 : bounded P
  bounded47 : bounded L
  bounded49 : bounded H
  bounded51 : bounded N
  bounded53 : bounded V
  image38 : bounded (aligned Z 1 0)
  image40 : bounded (aligned U 1 1)
  image42 : bounded (aligned T 0 1)
  image44 : bounded (aligned S 1 0)
  image46 : bounded (aligned P 1 1)
  image48 : bounded (aligned L 0 1)
  image50 : bounded (aligned H 1 0)
  image52 : bounded (aligned N 1 1)
  nonempty37 : Z≠[]
  nonempty39 : U≠[]
  nonempty41 : T≠[]
  nonempty43 : S≠[]
  nonempty45 : P≠[]
  nonempty47 : L≠[]
  nonempty49 : H≠[]
  nonempty51 : N≠[]
  nonempty53 : V≠[]
  head37_lower : 9≤Z.headD 0
  head37_upper : Z.headD 0≤11
  reverse37 : exitCarry Z.reverse 0=1
  reverse39 : exitCarry U.reverse 1=0
  reverse43 : exitCarry S.reverse 0=1
  reverse45 : exitCarry P.reverse 1=0
  reverse47 : exitCarry L.reverse 1=1
  forward49 : exitCarry H 1=0
  reverse51 : exitCarry N.reverse 1=1
  image52_reverse : exitCarry (aligned N 1 1).reverse 1=0
  reverse53 : exitCarry V.reverse 1=1
  forward53 : exitCarry V 0=1
  phase38 : phase38Scan (aligned Z 1 0) 0 (3+exitCarry (aligned Z 1 0).reverse 0)=U
  phase40 : paddedScan (aligned U 1 1) 0 1 (3+exitCarry (aligned U 1 1).reverse 1) 4=T++[10]
  phase42 : paddedScan ((12+exitCarry T.reverse 1)::aligned T 0 1) 0 0 (8+exitCarry ((12+exitCarry T.reverse 1)::aligned T 0 1).reverse 0) 2=S++[4]
  phase44 : paddedScan (aligned S 1 0) 0 0 (3+exitCarry (aligned S 1 0).reverse 0) 8=P++[16]
  phase46 : paddedScan (aligned P 1 1) 0 1 (6+exitCarry (aligned P 1 1).reverse 1) 4=L
  phase48 : paddedScan (aligned L 0 1) 1 0 (8+exitCarry (aligned L 0 1).reverse 0) 2=H++[4]
  phase50 : paddedScan ((4+exitCarry H.reverse 0)::aligned H 1 0) 1 0 (7+exitCarry ((4+exitCarry H.reverse 0)::aligned H 1 0).reverse 0) 8=N++[16]
  phase52 : paddedScan (aligned N 1 1) 1 1 9 4=V++[10]
  state37 : Terminal16State (Z++[4,10]) 6
  state41 : Terminal16State (T++[10,13]) 3
  state43 : Terminal16State (S++[4,10]) 8
  state45 : Terminal16State (P++[16,16]) 3
  state47 : Terminal16State (L++[13]) 6
  state49 : Terminal16State (H++[4,10]) 9

def Z11 : List Nat := [10,12,16,10,6,7,3,6,9,8,9,6,6,9,8,4,4,9,6,8,14,8]
def U11 : List Nat := [5,8,11,6,5,9,11,9,12,16,16,12,6,12,16,15,16,17,12,11,16,16,16]
def T11 : List Nat := [5,10,10,6,6,1,13,3,6,11,10,10,10,10,10,8,8,12,13,10,9,10,10]
def S11 : List Nat := [11,5,3,2,5,7,6,9,13,11,7,5,4,4,4,3,9,16,13,13,10,2,2,4]
def P11 : List Nat := [6,5,8,10,5,6,9,3,17,10,9,7,9,16,16,15,17,3,12,16,9,6,9,12]
def L11 : List Nat := [10,5,9,8,2,5,12,16,13,7,11,6,7,4,9,8,9,14,13,9,4,5,4,15,10]
def H11 : List Nat := [9,2,11,16,11,6,7,10,12,14,9,6,9,13,17,17,7,9,17,17,9,0,1,2,4]
def N11 : List Nat := [12,13,15,9,8,8,7,10,7,7,16,9,4,4,17,14,13,13,7,6,12,5,11,3,6,12]
def V11 : List Nat := [16,14,10,2,8,15,13,6,6,12,9,3,0,0,6,7,9,15,13,10,8,7,5,9,11,9]

theorem source_eleven_complete_segment :
    CompleteSegment Z11 U11 T11 S11 P11 L11 H11 N11 V11 ∧ S11.headD 0=11 := by
  refine ⟨?_,by decide⟩
  exact
    { bounded37 := by change bounded [10,12,16,10,6,7,3,6,9,8,9,6,6,9,8,4,4,9,6,8,14,8]; simp [bounded]
      bounded39 := by change bounded [5,8,11,6,5,9,11,9,12,16,16,12,6,12,16,15,16,17,12,11,16,16,16]; simp [bounded]
      bounded41 := by change bounded [5,10,10,6,6,1,13,3,6,11,10,10,10,10,10,8,8,12,13,10,9,10,10]; simp [bounded]
      bounded43 := by change bounded [11,5,3,2,5,7,6,9,13,11,7,5,4,4,4,3,9,16,13,13,10,2,2,4]; simp [bounded]
      bounded45 := by change bounded [6,5,8,10,5,6,9,3,17,10,9,7,9,16,16,15,17,3,12,16,9,6,9,12]; simp [bounded]
      bounded47 := by change bounded [10,5,9,8,2,5,12,16,13,7,11,6,7,4,9,8,9,14,13,9,4,5,4,15,10]; simp [bounded]
      bounded49 := by change bounded [9,2,11,16,11,6,7,10,12,14,9,6,9,13,17,17,7,9,17,17,9,0,1,2,4]; simp [bounded]
      bounded51 := by change bounded [12,13,15,9,8,8,7,10,7,7,16,9,4,4,17,14,13,13,7,6,12,5,11,3,6,12]; simp [bounded]
      bounded53 := by change bounded [16,14,10,2,8,15,13,6,6,12,9,3,0,0,6,7,9,15,13,10,8,7,5,9,11,9]; simp [bounded]
      image38 := by change bounded [2,6,14,1,13,14,6,12,18,16,18,12,12,18,16,8,8,18,12,17,8,17]; simp [bounded]
      image40 := by change bounded [11,17,2,13,11,9,3,0,6,14,14,5,14,5,14,12,14,16,6,4,14,14,14]; simp [bounded]
      image42 := by change bounded [11,1,1,13,12,3,6,7,13,3,2,2,2,2,1,17,17,5,8,2,0,2,2]; simp [bounded]
      image44 := by change bounded [3,11,6,4,10,14,13,9,7,3,15,10,8,8,8,7,9,13,8,8,1,5,4,8]; simp [bounded]
      image46 := by change bounded [13,10,17,0,11,12,18,7,15,1,9,16,9,13,14,12,15,8,5,13,9,14,9,5]; simp [bounded]
      image48 := by change bounded [0,11,18,16,4,11,5,14,7,16,2,13,14,8,18,17,9,9,7,9,9,10,9,11,2]; simp [bounded]
      image50 := by change bounded [9,6,3,14,3,13,15,1,6,9,9,14,9,7,16,15,16,9,15,15,9,1,2,4,8]; simp [bounded]
      image52 := by change bounded [6,8,11,9,17,16,15,0,15,15,12,9,9,9,15,10,8,7,15,13,4,12,2,7,13,5]; simp [bounded]
      nonempty37 := by decide
      nonempty39 := by decide
      nonempty41 := by decide
      nonempty43 := by decide
      nonempty45 := by decide
      nonempty47 := by decide
      nonempty49 := by decide
      nonempty51 := by decide
      nonempty53 := by decide
      head37_lower := by decide
      head37_upper := by decide
      reverse37 := by decide
      reverse39 := by decide
      reverse43 := by decide
      reverse45 := by decide
      reverse47 := by decide
      forward49 := by decide
      reverse51 := by decide
      image52_reverse := by decide
      reverse53 := by decide
      forward53 := by decide
      phase38 := by decide
      phase40 := by decide
      phase42 := by decide
      phase44 := by decide
      phase46 := by decide
      phase48 := by decide
      phase50 := by decide
      phase52 := by decide
      state37 := ⟨[13,8,8,11,4,12,0,15,12,5,4,11,13,5,12,1,12,15,9,17,6,11,2,8],0,7,by simp [bounded],by decide,by decide,by decide⟩
      state41 := ⟨[2,8,2,4,11,9,3,0,6,5,5,5,5,5,5,3,5,7,6,4,5,5,5,5,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state43 := ⟨[3,2,1,1,4,3,3,6,7,4,3,2,2,2,2,1,8,8,5,8,2,0,2,2,2,8],0,8,by simp [bounded],by decide,by decide,by decide⟩
      state45 := ⟨[3,2,6,4,1,5,13,9,7,3,6,1,8,8,8,7,9,13,8,8,1,5,4,8,8,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state47 := ⟨[4,1,8,0,2,3,9,7,6,1,9,16,0,4,5,3,6,8,5,4,0,14,9,5,5,8],0,6,by simp [bounded],by decide,by decide,by decide⟩
      state49 := ⟨[0,2,9,7,4,2,5,5,7,7,2,4,5,8,18,17,9,9,7,9,9,10,0,2,2,2,8],0,9,by simp [bounded],by decide,by decide,by decide⟩ }

def Z12 : List Nat := [9,9,13,15,16,13,13,16,14,14,8,8,14,8,4]
def U12 : List Nat := [3,0,8,11,8,13,16,13,6,1,8,16,16,16,16,16]
def T12 : List Nat := [10,7,8,10,11,16,12,12,11,6,10,12,9,10,10,10]
def S12 : List Nat := [12,4,6,14,9,5,9,11,12,9,8,6,7,6,2,4,4]
def P12 : List Nat := [8,15,3,12,18,2,2,13,8,15,7,11,8,8,7,12,16]
def L12 : List Nat := [15,10,9,13,13,13,10,11,15,10,8,9,10,15,13,11,10,10]
def H12 : List Nat := [11,4,2,8,16,16,10,6,7,4,10,8,11,4,11,12,6,4]
def N12 : List Nat := [13,8,12,13,12,12,9,6,5,9,4,10,9,11,3,4,8,9,12]
def V12 : List Nat := [17,16,14,13,14,11,15,3,5,10,8,11,1,3,10,15,16,7,15]

theorem source_twelve_complete_segment :
    CompleteSegment Z12 U12 T12 S12 P12 L12 H12 N12 V12 ∧ S12.headD 0=12 := by
  refine ⟨?_,by decide⟩
  exact
    { bounded37 := by change bounded [9,9,13,15,16,13,13,16,14,14,8,8,14,8,4]; simp [bounded]
      bounded39 := by change bounded [3,0,8,11,8,13,16,13,6,1,8,16,16,16,16,16]; simp [bounded]
      bounded41 := by change bounded [10,7,8,10,11,16,12,12,11,6,10,12,9,10,10,10]; simp [bounded]
      bounded43 := by change bounded [12,4,6,14,9,5,9,11,12,9,8,6,7,6,2,4,4]; simp [bounded]
      bounded45 := by change bounded [8,15,3,12,18,2,2,13,8,15,7,11,8,8,7,12,16]; simp [bounded]
      bounded47 := by change bounded [15,10,9,13,13,13,10,11,15,10,8,9,10,15,13,11,10,10]; simp [bounded]
      bounded49 := by change bounded [11,4,2,8,16,16,10,6,7,4,10,8,11,4,11,12,6,4]; simp [bounded]
      bounded51 := by change bounded [13,8,12,13,12,12,9,6,5,9,4,10,9,11,3,4,8,9,12]; simp [bounded]
      bounded53 := by change bounded [17,16,14,13,14,11,15,3,5,10,8,11,1,3,10,15,16,7,15]; simp [bounded]
      image38 := by change bounded [0,0,8,12,14,8,8,14,10,9,17,17,8,17,8]; simp [bounded]
      image40 := by change bounded [7,0,17,2,18,7,14,7,13,2,17,13,14,14,14,14]; simp [bounded]
      image42 := by change bounded [0,15,17,1,4,14,6,6,3,14,1,6,0,2,2,2]; simp [bounded]
      image44 := by change bounded [5,9,13,8,9,12,9,3,5,9,17,12,14,12,4,8,8]; simp [bounded]
      image46 := by change bounded [18,10,8,5,17,5,5,6,18,10,16,2,17,16,15,5,14]; simp [bounded]
      image48 := by change bounded [11,2,0,8,8,8,2,4,12,1,18,9,1,12,8,4,2,2]; simp [bounded]
      image50 := by change bounded [3,9,4,17,13,14,1,13,14,9,0,18,2,10,3,5,13,8]; simp [bounded]
      image52 := by change bounded [7,18,5,8,6,5,9,13,10,18,9,1,0,3,7,8,17,9,5]; simp [bounded]
      nonempty37 := by decide
      nonempty39 := by decide
      nonempty41 := by decide
      nonempty43 := by decide
      nonempty45 := by decide
      nonempty47 := by decide
      nonempty49 := by decide
      nonempty51 := by decide
      nonempty53 := by decide
      head37_lower := by decide
      head37_upper := by decide
      reverse37 := by decide
      reverse39 := by decide
      reverse43 := by decide
      reverse45 := by decide
      reverse47 := by decide
      forward49 := by decide
      reverse51 := by decide
      image52_reverse := by decide
      reverse53 := by decide
      forward53 := by decide
      phase38 := by decide
      phase40 := by decide
      phase42 := by decide
      phase44 := by decide
      phase46 := by decide
      phase48 := by decide
      phase50 := by decide
      phase52 := by decide
      state37 := ⟨[12,15,16,8,17,14,8,17,6,8,0,17,15,11,11,2,17],0,7,by simp [bounded],by decide,by decide,by decide⟩
      state41 := ⟨[7,0,8,2,9,7,5,7,4,2,8,4,5,5,5,5,5,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state43 := ⟨[4,0,6,8,1,4,5,6,6,3,5,1,6,0,2,2,2,2,8],0,8,by simp [bounded],by decide,by decide,by decide⟩
      state45 := ⟨[5,9,13,8,9,12,9,3,5,9,17,3,5,3,4,8,8,8,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state47 := ⟨[9,1,8,5,8,5,5,6,9,1,7,2,8,7,6,5,5,5,8],0,6,by simp [bounded],by decide,by decide,by decide⟩
      state49 := ⟨[2,2,0,8,8,8,2,4,3,1,18,9,1,3,8,4,2,2,2,8],0,9,by simp [bounded],by decide,by decide,by decide⟩ }

end B581DRemainingLateWitnesses
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DRemainingLateWitnesses.source_eleven_complete_segment
#print axioms UniformCapLeftTailDynamics.B581DRemainingLateWitnesses.source_twelve_complete_segment
