import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyThreeSevenOneTerminalSources

/-! A finite necessary boundary for the minimal three-cell next1 suffix.
Every scan is kept complete before taking its prescribed three/five-cell
part, and all terminal equations are checked explicitly.
SOURCE_ONLY_UNCOMPILED. No physical realization is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyOneFortyThreeSevenOneTerminalSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyTwoFortyNineSevenOneThreeCellRows

structure ThreeCellState where
  H : List Nat
  R : List Nat
  T : List Nat
  S : List Nat
  J : List Nat
  P : List Nat
  B : List Nat
  D : List Nat
  F : List Nat
  scan42 : List Nat
  scan44 : List Nat
  scan48 : List Nat
  r : Nat
  q : Nat
  z : Nat
  w : Nat
  p : Nat
  k : Nat
  s : Nat
  f : Nat
  d : Nat
  t : Nat
  e : Nat

def threeCellState (C : List Nat) : ThreeCellState :=
  let r := exitCarry C.reverse 1
  let H := aligned C 0 1
  let scan42 := sevenOnePhase42Residual H r
  let R := scan42.take 3
  let q := exitCarry R.reverse 0
  let T := aligned R 1 0
  let z := exitCarry T.reverse 0
  let w := (9+2*r+q+1)%10+(9+2*r+q+z)/10
  let scan44 := paddedScan T 1 0 ((9+2*r+q+z)%10) 8
  let S := scan44.take 3
  let p := exitCarry S.reverse 1
  let J := aligned S 0 1
  let k := 2*w+p
  let s := exitCarry J.reverse 1
  let f := (k+s)/10
  let P := sevenOnePhase46Inner J k s
  let B := (k+(9+f)%10)::P
  let d := exitCarry B.reverse 1
  let D := aligned B 1 1
  let t := 10+2*f+d
  let e := exitCarry D.reverse 0
  let scan48 := sevenOnePhase48Inner D t e
  let F := scan48.take 5
  { H:=H, R:=R, T:=T, S:=S, J:=J, P:=P, B:=B, D:=D, F:=F,
    scan42:=scan42, scan44:=scan44, scan48:=scan48,
    r:=r, q:=q, z:=z, w:=w, p:=p, k:=k, s:=s, f:=f, d:=d, t:=t, e:=e }

abbrev ThreeCellConditions (C : List Nat) : Prop :=
  let V := threeCellState C
  exitCarry C 0=1 ∧
    V.scan42=V.R++[4] ∧ exitCarry V.R 1=0 ∧ V.w≤4 ∧
    V.scan44=V.S++[16] ∧
    SevenOneTailPairRows (V.R.tail.headD 0) (V.R.tail.tail.headD 0)
      (exitCarry [V.R.headD 0] 1) (V.S.getLastD 0) ∧
    exitCarry V.S 0=1 ∧ V.scan48=V.F++[4] ∧ exitCarry V.F 1=0

abbrev ThreeCellSourceRows (C : List Nat) : Prop :=
  C=[2,5,15] ∨
  C=[6,15,10] ∨
  C=[12,2,15] ∨
  C=[16,12,10] ∨
  C=[12,10,10] ∨
  C=[17,0,15]

def threeCellLateWords (C : List Nat) : List (List Nat) :=
  let V := threeCellState C
  [ [6,7,9,11,14,14+V.r]++V.R,
    [12,15,9,3,10,9+2*V.r+V.q]++V.T,
    [8,9,5,13,4,V.w]++V.S,
    ([18,11,6,9,V.k]++V.J)++[14],
    [16,11,8,15+V.f,V.k+(9+V.f)%10]++V.P,
    [14,3,18,V.t]++V.D,
    [7,8,12,V.t]++V.F ]

abbrev ThreeCellLateRows (words : List (List Nat)) : Prop :=
  words=[[6,7,9,11,14,14,12,6,4],
    [12,15,9,3,10,10,5,13,8],
    [8,9,5,13,4,2,6,9,12],
    [18,11,6,9,4,13,9,5,14],
    [16,11,8,15,13,8,3,15,10],
    [14,3,18,11,7,17,7,11,2],
    [7,8,12,11,9,15,15,9,4]] ∨
  words=[[6,7,9,11,14,15,13,10,8],
    [12,15,9,3,10,12,8,1,17],
    [8,9,5,13,4,4,11,9,9],
    [18,11,6,9,9,3,0,0,14],
    [16,11,8,15,18,12,3,0,5],
    [14,3,18,11,18,5,7,0,11],
    [7,8,12,11,11,14,12,7,2]] ∨
  words=[[6,7,9,11,14,15,14,7,4],
    [12,15,9,3,10,12,9,15,8],
    [8,9,5,13,4,4,3,6,14],
    [18,11,6,9,8,6,13,9,14],
    [16,11,8,15,17,14,10,4,5],
    [14,3,18,11,16,10,1,9,11],
    [7,8,12,11,9,8,2,11,1]]

/-- The nineteen small kernels keep every bound fixed. Their native
decide evaluation remains pending; no external diagnostic is invoked. -/
private theorem three_cell_row_0
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [0,b,10] → ThreeCellSourceRows [0,b,10]) ∧
    (ThreeCellConditions [0,b,15] → ThreeCellSourceRows [0,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_1
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [1,b,10] → ThreeCellSourceRows [1,b,10]) ∧
    (ThreeCellConditions [1,b,15] → ThreeCellSourceRows [1,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_2
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [2,b,10] → ThreeCellSourceRows [2,b,10]) ∧
    (ThreeCellConditions [2,b,15] → ThreeCellSourceRows [2,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_3
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [3,b,10] → ThreeCellSourceRows [3,b,10]) ∧
    (ThreeCellConditions [3,b,15] → ThreeCellSourceRows [3,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_4
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [4,b,10] → ThreeCellSourceRows [4,b,10]) ∧
    (ThreeCellConditions [4,b,15] → ThreeCellSourceRows [4,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_5
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [5,b,10] → ThreeCellSourceRows [5,b,10]) ∧
    (ThreeCellConditions [5,b,15] → ThreeCellSourceRows [5,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_6
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [6,b,10] → ThreeCellSourceRows [6,b,10]) ∧
    (ThreeCellConditions [6,b,15] → ThreeCellSourceRows [6,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_7
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [7,b,10] → ThreeCellSourceRows [7,b,10]) ∧
    (ThreeCellConditions [7,b,15] → ThreeCellSourceRows [7,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_8
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [8,b,10] → ThreeCellSourceRows [8,b,10]) ∧
    (ThreeCellConditions [8,b,15] → ThreeCellSourceRows [8,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_9
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [9,b,10] → ThreeCellSourceRows [9,b,10]) ∧
    (ThreeCellConditions [9,b,15] → ThreeCellSourceRows [9,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_10
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [10,b,10] → ThreeCellSourceRows [10,b,10]) ∧
    (ThreeCellConditions [10,b,15] → ThreeCellSourceRows [10,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_11
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [11,b,10] → ThreeCellSourceRows [11,b,10]) ∧
    (ThreeCellConditions [11,b,15] → ThreeCellSourceRows [11,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_12
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [12,b,10] → ThreeCellSourceRows [12,b,10]) ∧
    (ThreeCellConditions [12,b,15] → ThreeCellSourceRows [12,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_13
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [13,b,10] → ThreeCellSourceRows [13,b,10]) ∧
    (ThreeCellConditions [13,b,15] → ThreeCellSourceRows [13,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_14
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [14,b,10] → ThreeCellSourceRows [14,b,10]) ∧
    (ThreeCellConditions [14,b,15] → ThreeCellSourceRows [14,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_15
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [15,b,10] → ThreeCellSourceRows [15,b,10]) ∧
    (ThreeCellConditions [15,b,15] → ThreeCellSourceRows [15,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_16
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [16,b,10] → ThreeCellSourceRows [16,b,10]) ∧
    (ThreeCellConditions [16,b,15] → ThreeCellSourceRows [16,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_17
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [17,b,10] → ThreeCellSourceRows [17,b,10]) ∧
    (ThreeCellConditions [17,b,15] → ThreeCellSourceRows [17,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_row_18
    (b : Nat) (hb : b≤18) :
    (ThreeCellConditions [18,b,10] → ThreeCellSourceRows [18,b,10]) ∧
    (ThreeCellConditions [18,b,15] → ThreeCellSourceRows [18,b,15]) := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem three_cell_bounded_rows
    (a b : Nat) (ha : a≤18) (hb : b≤18) :
    (ThreeCellConditions [a,b,10] → ThreeCellSourceRows [a,b,10]) ∧
    (ThreeCellConditions [a,b,15] → ThreeCellSourceRows [a,b,15]) := by
  have haCases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases haCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact three_cell_row_0 b hb
  · exact three_cell_row_1 b hb
  · exact three_cell_row_2 b hb
  · exact three_cell_row_3 b hb
  · exact three_cell_row_4 b hb
  · exact three_cell_row_5 b hb
  · exact three_cell_row_6 b hb
  · exact three_cell_row_7 b hb
  · exact three_cell_row_8 b hb
  · exact three_cell_row_9 b hb
  · exact three_cell_row_10 b hb
  · exact three_cell_row_11 b hb
  · exact three_cell_row_12 b hb
  · exact three_cell_row_13 b hb
  · exact three_cell_row_14 b hb
  · exact three_cell_row_15 b hb
  · exact three_cell_row_16 b hb
  · exact three_cell_row_17 b hb
  · exact three_cell_row_18 b hb

/-- The terminal cut belongs to the same C and H. No C of another
aligned preimage is substituted. The complete scan conditions stay in
the antecedent; no independent realization of a table row is asserted. -/
theorem three_cell_source_rows
    (C H : List Nat) (hC : bounded C) (hLen : C.length=3)
    (hCut : JTerminalSources C H) (hConditions : ThreeCellConditions C) :
    ThreeCellSourceRows C := by
  cases C with
  | nil =>
    clear hC hCut hConditions
    simp only [List.length_nil] at hLen
    omega
  | cons a A =>
    cases A with
    | nil =>
      clear hC hCut hConditions
      simp only [List.length_cons,List.length_nil] at hLen
      omega
    | cons b B =>
      cases B with
      | nil =>
        clear hC hCut hConditions
        simp only [List.length_cons,List.length_nil] at hLen
        omega
      | cons c D =>
        cases D with
        | cons d E =>
          clear hC hCut hConditions
          simp only [List.length_cons] at hLen
          omega
        | nil =>
          have ha : a≤18 := hC a (by simp)
          have hb : b≤18 := hC b (by simp)
          have hc : c=10 ∨ c=15 := by
            rcases hCut with ⟨U,hU,hC10,hUf,hH2⟩ | ⟨U,hU,hC15,hUf,hH11⟩
            · have he := congrArg (fun L : List Nat => L.getLastD 0) hC10
              exact Or.inl (by
                simpa only [List.getLastD_cons,List.getLastD_nil,List.getLastD_concat] using he)
            · have he := congrArg (fun L : List Nat => L.getLastD 0) hC15
              exact Or.inr (by
                simpa only [List.getLastD_cons,List.getLastD_nil,List.getLastD_concat] using he)
          rcases hc with rfl | rfl
          · exact (three_cell_bounded_rows a b ha hb).1 hConditions
          · exact (three_cell_bounded_rows a b ha hb).2 hConditions

/-- The six retained source words yield exactly three whole late-word
alternatives. These are complete phase43..49 words, not separate cells. -/
theorem three_cell_late_rows
    (C : List Nat) (hRows : ThreeCellSourceRows C) :
    ThreeCellLateRows (threeCellLateWords C) := by
  rcases hRows with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

#print axioms three_cell_source_rows
#print axioms three_cell_late_rows

end PhaseFortyTwoFortyNineSevenOneThreeCellRows
end UniformCapLeftTailDynamics
