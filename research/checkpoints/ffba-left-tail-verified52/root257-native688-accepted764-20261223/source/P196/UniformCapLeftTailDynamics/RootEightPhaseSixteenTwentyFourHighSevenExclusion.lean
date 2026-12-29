import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Complete-map exclusion for phase25 prefix7,12,12,9,7,7,7,11.
Both the eight-cell cut and the seven-cell source boundary are included.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourHighSevenExclusion

def inv (ys seed : List Nat) (l r p : Nat) : List (List Nat) :=
  prefixPreimages ys seed l 0 r 0 p ++ prefixPreimages ys seed l 0 r 1 (p+1)
def before16 (ys : List Nat) : List (List Nat) :=
  (inv ys [10] 1 1 3 ++ inv ys [12] 1 1 3) ++ inv ys [14] 1 1 3
def before18 (ys : List Nat) : List (List Nat) :=
  inv ys [4] 1 0 3 ++ inv ys [9] 1 0 3
def bad25 : List Nat := [7,12,12,9,7,7,7,11]
def bad21 (a : Nat) : List Nat := [7,10,10,12,7,7,7,a]

private def lateChunk00 : List (List Nat) := [
  [7,3,3,1,12,1,2,3],
  [7,3,3,1,12,1,2,3],
  [7,3,3,1,12,1,2,8],
  [7,3,3,1,12,1,2,8],
  [7,3,3,1,12,1,6,13],
  [7,3,3,1,12,1,6,13],
  [7,3,3,1,12,1,6,18],
  [7,3,3,1,12,1,6,18]]

private def lateChunk01 : List (List Nat) := [
  [7,3,3,1,12,5,12,3],
  [7,3,3,1,12,5,12,3],
  [7,3,3,1,12,5,12,7],
  [7,3,3,1,12,5,12,7],
  [7,3,3,1,12,5,16,13],
  [7,3,3,1,12,5,16,13],
  [7,3,3,1,12,5,16,17],
  [7,3,3,1,12,5,16,17]]

private def lateChunk02 : List (List Nat) := [
  [7,3,3,1,16,11,1,13],
  [7,3,3,1,16,11,1,13],
  [7,3,3,1,16,11,1,18],
  [7,3,3,1,16,11,1,18],
  [7,3,3,1,16,11,6,3],
  [7,3,3,1,16,11,6,3],
  [7,3,3,1,16,11,6,8],
  [7,3,3,1,16,11,6,8]]

private def lateChunk03 : List (List Nat) := [
  [7,3,3,1,16,15,11,13],
  [7,3,3,1,16,15,11,13],
  [7,3,3,1,16,15,11,17],
  [7,3,3,1,16,15,11,17],
  [7,3,3,1,16,15,16,3],
  [7,3,3,1,16,15,16,3],
  [7,3,3,1,16,15,16,7],
  [7,3,3,1,16,15,16,7]]

private def lateChunk04 : List (List Nat) := [
  [7,3,3,6,2,1,12,3],
  [7,3,3,6,2,1,12,3],
  [7,3,3,6,2,1,12,7],
  [7,3,3,6,2,1,12,7],
  [7,3,3,6,2,1,16,13],
  [7,3,3,6,2,1,16,13],
  [7,3,3,6,2,1,16,17],
  [7,3,3,6,2,1,16,17]]

private def lateChunk05 : List (List Nat) := [
  [7,3,3,6,2,6,2,3],
  [7,3,3,6,2,6,2,3],
  [7,3,3,6,2,6,2,8],
  [7,3,3,6,2,6,2,8],
  [7,3,3,6,2,6,6,13],
  [7,3,3,6,2,6,6,13],
  [7,3,3,6,2,6,6,18],
  [7,3,3,6,2,6,6,18]]

private def lateChunk06 : List (List Nat) := [
  [7,3,3,6,6,11,11,13],
  [7,3,3,6,6,11,11,13],
  [7,3,3,6,6,11,11,17],
  [7,3,3,6,6,11,11,17],
  [7,3,3,6,6,11,16,3],
  [7,3,3,6,6,11,16,3],
  [7,3,3,6,6,11,16,7],
  [7,3,3,6,6,11,16,7]]

private def lateChunk07 : List (List Nat) := [
  [7,3,3,6,6,16,1,13],
  [7,3,3,6,6,16,1,13],
  [7,3,3,6,6,16,1,18],
  [7,3,3,6,6,16,1,18],
  [7,3,3,6,6,16,6,3],
  [7,3,3,6,6,16,6,3],
  [7,3,3,6,6,16,6,8],
  [7,3,3,6,6,16,6,8]]

private def lateChunk08 : List (List Nat) := [
  [7,3,7,11,11,11,1,13],
  [7,3,7,11,11,11,1,13],
  [7,3,7,11,11,11,1,18],
  [7,3,7,11,11,11,1,18],
  [7,3,7,11,11,11,6,3],
  [7,3,7,11,11,11,6,3],
  [7,3,7,11,11,11,6,8],
  [7,3,7,11,11,11,6,8]]

private def lateChunk09 : List (List Nat) := [
  [7,3,7,11,11,15,11,13],
  [7,3,7,11,11,15,11,13],
  [7,3,7,11,11,15,11,17],
  [7,3,7,11,11,15,11,17],
  [7,3,7,11,11,15,16,3],
  [7,3,7,11,11,15,16,3],
  [7,3,7,11,11,15,16,7],
  [7,3,7,11,11,15,16,7]]

private def lateChunk10 : List (List Nat) := [
  [7,3,7,11,16,1,2,3],
  [7,3,7,11,16,1,2,3],
  [7,3,7,11,16,1,2,8],
  [7,3,7,11,16,1,2,8],
  [7,3,7,11,16,1,6,13],
  [7,3,7,11,16,1,6,13],
  [7,3,7,11,16,1,6,18],
  [7,3,7,11,16,1,6,18]]

private def lateChunk11 : List (List Nat) := [
  [7,3,7,11,16,5,12,3],
  [7,3,7,11,16,5,12,3],
  [7,3,7,11,16,5,12,7],
  [7,3,7,11,16,5,12,7],
  [7,3,7,11,16,5,16,13],
  [7,3,7,11,16,5,16,13],
  [7,3,7,11,16,5,16,17],
  [7,3,7,11,16,5,16,17]]

private def lateChunk12 : List (List Nat) := [
  [7,3,7,16,1,11,11,13],
  [7,3,7,16,1,11,11,13],
  [7,3,7,16,1,11,11,17],
  [7,3,7,16,1,11,11,17],
  [7,3,7,16,1,11,16,3],
  [7,3,7,16,1,11,16,3],
  [7,3,7,16,1,11,16,7],
  [7,3,7,16,1,11,16,7]]

private def lateChunk13 : List (List Nat) := [
  [7,3,7,16,1,16,1,13],
  [7,3,7,16,1,16,1,13],
  [7,3,7,16,1,16,1,18],
  [7,3,7,16,1,16,1,18],
  [7,3,7,16,1,16,6,3],
  [7,3,7,16,1,16,6,3],
  [7,3,7,16,1,16,6,8],
  [7,3,7,16,1,16,6,8]]

private def lateChunk14 : List (List Nat) := [
  [7,3,7,16,6,1,12,3],
  [7,3,7,16,6,1,12,3],
  [7,3,7,16,6,1,12,7],
  [7,3,7,16,6,1,12,7],
  [7,3,7,16,6,1,16,13],
  [7,3,7,16,6,1,16,13],
  [7,3,7,16,6,1,16,17],
  [7,3,7,16,6,1,16,17]]

private def lateChunk15 : List (List Nat) := [
  [7,3,7,16,6,6,2,3],
  [7,3,7,16,6,6,2,3],
  [7,3,7,16,6,6,2,8],
  [7,3,7,16,6,6,2,8],
  [7,3,7,16,6,6,6,13],
  [7,3,7,16,6,6,6,13],
  [7,3,7,16,6,6,6,18],
  [7,3,7,16,6,6,6,18]]

private def lateChunk16 : List (List Nat) := [
  [7,7,13,1,2,1,12,3],
  [7,7,13,1,2,1,12,3],
  [7,7,13,1,2,1,12,7],
  [7,7,13,1,2,1,12,7],
  [7,7,13,1,2,1,16,13],
  [7,7,13,1,2,1,16,13],
  [7,7,13,1,2,1,16,17],
  [7,7,13,1,2,1,16,17]]

private def lateChunk17 : List (List Nat) := [
  [7,7,13,1,2,6,2,3],
  [7,7,13,1,2,6,2,3],
  [7,7,13,1,2,6,2,8],
  [7,7,13,1,2,6,2,8],
  [7,7,13,1,2,6,6,13],
  [7,7,13,1,2,6,6,13],
  [7,7,13,1,2,6,6,18],
  [7,7,13,1,2,6,6,18]]

private def lateChunk18 : List (List Nat) := [
  [7,7,13,1,6,11,11,13],
  [7,7,13,1,6,11,11,13],
  [7,7,13,1,6,11,11,17],
  [7,7,13,1,6,11,11,17],
  [7,7,13,1,6,11,16,3],
  [7,7,13,1,6,11,16,3],
  [7,7,13,1,6,11,16,7],
  [7,7,13,1,6,11,16,7]]

private def lateChunk19 : List (List Nat) := [
  [7,7,13,1,6,16,1,13],
  [7,7,13,1,6,16,1,13],
  [7,7,13,1,6,16,1,18],
  [7,7,13,1,6,16,1,18],
  [7,7,13,1,6,16,6,3],
  [7,7,13,1,6,16,6,3],
  [7,7,13,1,6,16,6,8],
  [7,7,13,1,6,16,6,8]]

private def lateChunk20 : List (List Nat) := [
  [7,7,13,5,12,1,2,3],
  [7,7,13,5,12,1,2,3],
  [7,7,13,5,12,1,2,8],
  [7,7,13,5,12,1,2,8],
  [7,7,13,5,12,1,6,13],
  [7,7,13,5,12,1,6,13],
  [7,7,13,5,12,1,6,18],
  [7,7,13,5,12,1,6,18]]

private def lateChunk21 : List (List Nat) := [
  [7,7,13,5,12,5,12,3],
  [7,7,13,5,12,5,12,3],
  [7,7,13,5,12,5,12,7],
  [7,7,13,5,12,5,12,7],
  [7,7,13,5,12,5,16,13],
  [7,7,13,5,12,5,16,13],
  [7,7,13,5,12,5,16,17],
  [7,7,13,5,12,5,16,17]]

private def lateChunk22 : List (List Nat) := [
  [7,7,13,5,16,11,1,13],
  [7,7,13,5,16,11,1,13],
  [7,7,13,5,16,11,1,18],
  [7,7,13,5,16,11,1,18],
  [7,7,13,5,16,11,6,3],
  [7,7,13,5,16,11,6,3],
  [7,7,13,5,16,11,6,8],
  [7,7,13,5,16,11,6,8]]

private def lateChunk23 : List (List Nat) := [
  [7,7,13,5,16,15,11,13],
  [7,7,13,5,16,15,11,13],
  [7,7,13,5,16,15,11,17],
  [7,7,13,5,16,15,11,17],
  [7,7,13,5,16,15,16,3],
  [7,7,13,5,16,15,16,3],
  [7,7,13,5,16,15,16,7],
  [7,7,13,5,16,15,16,7]]

private def lateChunk24 : List (List Nat) := [
  [7,7,17,11,1,11,11,13],
  [7,7,17,11,1,11,11,13],
  [7,7,17,11,1,11,11,17],
  [7,7,17,11,1,11,11,17],
  [7,7,17,11,1,11,16,3],
  [7,7,17,11,1,11,16,3],
  [7,7,17,11,1,11,16,7],
  [7,7,17,11,1,11,16,7]]

private def lateChunk25 : List (List Nat) := [
  [7,7,17,11,1,16,1,13],
  [7,7,17,11,1,16,1,13],
  [7,7,17,11,1,16,1,18],
  [7,7,17,11,1,16,1,18],
  [7,7,17,11,1,16,6,3],
  [7,7,17,11,1,16,6,3],
  [7,7,17,11,1,16,6,8],
  [7,7,17,11,1,16,6,8]]

private def lateChunk26 : List (List Nat) := [
  [7,7,17,11,6,1,12,3],
  [7,7,17,11,6,1,12,3],
  [7,7,17,11,6,1,12,7],
  [7,7,17,11,6,1,12,7],
  [7,7,17,11,6,1,16,13],
  [7,7,17,11,6,1,16,13],
  [7,7,17,11,6,1,16,17],
  [7,7,17,11,6,1,16,17]]

private def lateChunk27 : List (List Nat) := [
  [7,7,17,11,6,6,2,3],
  [7,7,17,11,6,6,2,3],
  [7,7,17,11,6,6,2,8],
  [7,7,17,11,6,6,2,8],
  [7,7,17,11,6,6,6,13],
  [7,7,17,11,6,6,6,13],
  [7,7,17,11,6,6,6,18],
  [7,7,17,11,6,6,6,18]]

private def lateChunk28 : List (List Nat) := [
  [7,7,17,15,11,11,1,13],
  [7,7,17,15,11,11,1,13],
  [7,7,17,15,11,11,1,18],
  [7,7,17,15,11,11,1,18],
  [7,7,17,15,11,11,6,3],
  [7,7,17,15,11,11,6,3],
  [7,7,17,15,11,11,6,8],
  [7,7,17,15,11,11,6,8]]

private def lateChunk29 : List (List Nat) := [
  [7,7,17,15,11,15,11,13],
  [7,7,17,15,11,15,11,13],
  [7,7,17,15,11,15,11,17],
  [7,7,17,15,11,15,11,17],
  [7,7,17,15,11,15,16,3],
  [7,7,17,15,11,15,16,3],
  [7,7,17,15,11,15,16,7],
  [7,7,17,15,11,15,16,7]]

private def lateChunk30 : List (List Nat) := [
  [7,7,17,15,16,1,2,3],
  [7,7,17,15,16,1,2,3],
  [7,7,17,15,16,1,2,8],
  [7,7,17,15,16,1,2,8],
  [7,7,17,15,16,1,6,13],
  [7,7,17,15,16,1,6,13],
  [7,7,17,15,16,1,6,18],
  [7,7,17,15,16,1,6,18]]

private def lateChunk31 : List (List Nat) := [
  [7,7,17,15,16,5,12,3],
  [7,7,17,15,16,5,12,3],
  [7,7,17,15,16,5,12,7],
  [7,7,17,15,16,5,12,7],
  [7,7,17,15,16,5,16,13],
  [7,7,17,15,16,5,16,13],
  [7,7,17,15,16,5,16,17],
  [7,7,17,15,16,5,16,17]]

private def lateRows : List (List Nat) :=
  lateChunk00 ++ lateChunk01 ++ lateChunk02 ++ lateChunk03 ++ lateChunk04 ++ lateChunk05 ++ lateChunk06 ++ lateChunk07 ++ lateChunk08 ++ lateChunk09 ++ lateChunk10 ++ lateChunk11 ++ lateChunk12 ++ lateChunk13 ++ lateChunk14 ++ lateChunk15 ++ lateChunk16 ++ lateChunk17 ++ lateChunk18 ++ lateChunk19 ++ lateChunk20 ++ lateChunk21 ++ lateChunk22 ++ lateChunk23 ++ lateChunk24 ++ lateChunk25 ++ lateChunk26 ++ lateChunk27 ++ lateChunk28 ++ lateChunk29 ++ lateChunk30 ++ lateChunk31

private theorem lateRows_exact :
    inv bad25 [7] 1 0 1=lateRows := by
  decide +kernel

private theorem lateChunk00_check :
    lateChunk00.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk01_check :
    lateChunk01.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk02_check :
    lateChunk02.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk03_check :
    lateChunk03.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk04_check :
    lateChunk04.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk05_check :
    lateChunk05.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk06_check :
    lateChunk06.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk07_check :
    lateChunk07.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk08_check :
    lateChunk08.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk09_check :
    lateChunk09.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk10_check :
    lateChunk10.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk11_check :
    lateChunk11.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk12_check :
    lateChunk12.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk13_check :
    lateChunk13.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk14_check :
    lateChunk14.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk15_check :
    lateChunk15.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk16_check :
    lateChunk16.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk17_check :
    lateChunk17.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk18_check :
    lateChunk18.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk19_check :
    lateChunk19.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk20_check :
    lateChunk20.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk21_check :
    lateChunk21.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk22_check :
    lateChunk22.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk23_check :
    lateChunk23.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk24_check :
    lateChunk24.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk25_check :
    lateChunk25.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk26_check :
    lateChunk26.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk27_check :
    lateChunk27.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk28_check :
    lateChunk28.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk29_check :
    lateChunk29.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk30_check :
    lateChunk30.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private theorem lateChunk31_check :
    lateChunk31.all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

private def earlyNineChunk00 : List (List Nat) := [
  [13,1,3,12,10,12,0,13],
  [13,1,3,12,10,12,0,13],
  [13,1,3,12,10,12,0,18],
  [13,1,3,12,10,12,0,18],
  [13,1,3,12,10,12,5,3],
  [13,1,3,12,10,12,5,3],
  [13,1,3,12,10,12,5,8],
  [13,1,3,12,10,12,5,8]]

private def earlyNineChunk01 : List (List Nat) := [
  [13,1,3,12,10,16,10,13],
  [13,1,3,12,10,16,10,13],
  [13,1,3,12,10,16,10,17],
  [13,1,3,12,10,16,10,17],
  [13,1,3,12,10,16,15,3],
  [13,1,3,12,10,16,15,3],
  [13,1,3,12,10,16,15,7],
  [13,1,3,12,10,16,15,7]]

private def earlyNineChunk02 : List (List Nat) := [
  [13,1,3,12,15,2,1,3],
  [13,1,3,12,15,2,1,3],
  [13,1,3,12,15,2,1,8],
  [13,1,3,12,15,2,1,8],
  [13,1,3,12,15,2,5,13],
  [13,1,3,12,15,2,5,13],
  [13,1,3,12,15,2,5,18],
  [13,1,3,12,15,2,5,18]]

private def earlyNineChunk03 : List (List Nat) := [
  [13,1,3,12,15,6,11,3],
  [13,1,3,12,15,6,11,3],
  [13,1,3,12,15,6,11,7],
  [13,1,3,12,15,6,11,7],
  [13,1,3,12,15,6,15,13],
  [13,1,3,12,15,6,15,13],
  [13,1,3,12,15,6,15,17],
  [13,1,3,12,15,6,15,17]]

private def earlyNineChunk04 : List (List Nat) := [
  [13,1,3,17,0,12,10,13],
  [13,1,3,17,0,12,10,13],
  [13,1,3,17,0,12,10,17],
  [13,1,3,17,0,12,10,17],
  [13,1,3,17,0,12,15,3],
  [13,1,3,17,0,12,15,3],
  [13,1,3,17,0,12,15,7],
  [13,1,3,17,0,12,15,7]]

private def earlyNineChunk05 : List (List Nat) := [
  [13,1,3,17,0,17,0,13],
  [13,1,3,17,0,17,0,13],
  [13,1,3,17,0,17,0,18],
  [13,1,3,17,0,17,0,18],
  [13,1,3,17,0,17,5,3],
  [13,1,3,17,0,17,5,3],
  [13,1,3,17,0,17,5,8],
  [13,1,3,17,0,17,5,8]]

private def earlyNineChunk06 : List (List Nat) := [
  [13,1,3,17,5,2,11,3],
  [13,1,3,17,5,2,11,3],
  [13,1,3,17,5,2,11,7],
  [13,1,3,17,5,2,11,7],
  [13,1,3,17,5,2,15,13],
  [13,1,3,17,5,2,15,13],
  [13,1,3,17,5,2,15,17],
  [13,1,3,17,5,2,15,17]]

private def earlyNineChunk07 : List (List Nat) := [
  [13,1,3,17,5,7,1,3],
  [13,1,3,17,5,7,1,3],
  [13,1,3,17,5,7,1,8],
  [13,1,3,17,5,7,1,8],
  [13,1,3,17,5,7,5,13],
  [13,1,3,17,5,7,5,13],
  [13,1,3,17,5,7,5,18],
  [13,1,3,17,5,7,5,18]]

private def earlyNineChunk08 : List (List Nat) := [
  [13,1,8,2,11,2,1,3],
  [13,1,8,2,11,2,1,3],
  [13,1,8,2,11,2,1,8],
  [13,1,8,2,11,2,1,8],
  [13,1,8,2,11,2,5,13],
  [13,1,8,2,11,2,5,13],
  [13,1,8,2,11,2,5,18],
  [13,1,8,2,11,2,5,18]]

private def earlyNineChunk09 : List (List Nat) := [
  [13,1,8,2,11,6,11,3],
  [13,1,8,2,11,6,11,3],
  [13,1,8,2,11,6,11,7],
  [13,1,8,2,11,6,11,7],
  [13,1,8,2,11,6,15,13],
  [13,1,8,2,11,6,15,13],
  [13,1,8,2,11,6,15,17],
  [13,1,8,2,11,6,15,17]]

private def earlyNineChunk10 : List (List Nat) := [
  [13,1,8,2,15,12,0,13],
  [13,1,8,2,15,12,0,13],
  [13,1,8,2,15,12,0,18],
  [13,1,8,2,15,12,0,18],
  [13,1,8,2,15,12,5,3],
  [13,1,8,2,15,12,5,3],
  [13,1,8,2,15,12,5,8],
  [13,1,8,2,15,12,5,8]]

private def earlyNineChunk11 : List (List Nat) := [
  [13,1,8,2,15,16,10,13],
  [13,1,8,2,15,16,10,13],
  [13,1,8,2,15,16,10,17],
  [13,1,8,2,15,16,10,17],
  [13,1,8,2,15,16,15,3],
  [13,1,8,2,15,16,15,3],
  [13,1,8,2,15,16,15,7],
  [13,1,8,2,15,16,15,7]]

private def earlyNineChunk12 : List (List Nat) := [
  [13,1,8,7,1,2,11,3],
  [13,1,8,7,1,2,11,3],
  [13,1,8,7,1,2,11,7],
  [13,1,8,7,1,2,11,7],
  [13,1,8,7,1,2,15,13],
  [13,1,8,7,1,2,15,13],
  [13,1,8,7,1,2,15,17],
  [13,1,8,7,1,2,15,17]]

private def earlyNineChunk13 : List (List Nat) := [
  [13,1,8,7,1,7,1,3],
  [13,1,8,7,1,7,1,3],
  [13,1,8,7,1,7,1,8],
  [13,1,8,7,1,7,1,8],
  [13,1,8,7,1,7,5,13],
  [13,1,8,7,1,7,5,13],
  [13,1,8,7,1,7,5,18],
  [13,1,8,7,1,7,5,18]]

private def earlyNineChunk14 : List (List Nat) := [
  [13,1,8,7,5,12,10,13],
  [13,1,8,7,5,12,10,13],
  [13,1,8,7,5,12,10,17],
  [13,1,8,7,5,12,10,17],
  [13,1,8,7,5,12,15,3],
  [13,1,8,7,5,12,15,3],
  [13,1,8,7,5,12,15,7],
  [13,1,8,7,5,12,15,7]]

private def earlyNineChunk15 : List (List Nat) := [
  [13,1,8,7,5,17,0,13],
  [13,1,8,7,5,17,0,13],
  [13,1,8,7,5,17,0,18],
  [13,1,8,7,5,17,0,18],
  [13,1,8,7,5,17,5,3],
  [13,1,8,7,5,17,5,3],
  [13,1,8,7,5,17,5,8],
  [13,1,8,7,5,17,5,8]]

private def earlyNineChunk16 : List (List Nat) := [
  [13,5,13,12,0,12,10,13],
  [13,5,13,12,0,12,10,13],
  [13,5,13,12,0,12,10,17],
  [13,5,13,12,0,12,10,17],
  [13,5,13,12,0,12,15,3],
  [13,5,13,12,0,12,15,3],
  [13,5,13,12,0,12,15,7],
  [13,5,13,12,0,12,15,7]]

private def earlyNineChunk17 : List (List Nat) := [
  [13,5,13,12,0,17,0,13],
  [13,5,13,12,0,17,0,13],
  [13,5,13,12,0,17,0,18],
  [13,5,13,12,0,17,0,18],
  [13,5,13,12,0,17,5,3],
  [13,5,13,12,0,17,5,3],
  [13,5,13,12,0,17,5,8],
  [13,5,13,12,0,17,5,8]]

private def earlyNineChunk18 : List (List Nat) := [
  [13,5,13,12,5,2,11,3],
  [13,5,13,12,5,2,11,3],
  [13,5,13,12,5,2,11,7],
  [13,5,13,12,5,2,11,7],
  [13,5,13,12,5,2,15,13],
  [13,5,13,12,5,2,15,13],
  [13,5,13,12,5,2,15,17],
  [13,5,13,12,5,2,15,17]]

private def earlyNineChunk19 : List (List Nat) := [
  [13,5,13,12,5,7,1,3],
  [13,5,13,12,5,7,1,3],
  [13,5,13,12,5,7,1,8],
  [13,5,13,12,5,7,1,8],
  [13,5,13,12,5,7,5,13],
  [13,5,13,12,5,7,5,13],
  [13,5,13,12,5,7,5,18],
  [13,5,13,12,5,7,5,18]]

private def earlyNineChunk20 : List (List Nat) := [
  [13,5,13,16,10,12,0,13],
  [13,5,13,16,10,12,0,13],
  [13,5,13,16,10,12,0,18],
  [13,5,13,16,10,12,0,18],
  [13,5,13,16,10,12,5,3],
  [13,5,13,16,10,12,5,3],
  [13,5,13,16,10,12,5,8],
  [13,5,13,16,10,12,5,8]]

private def earlyNineChunk21 : List (List Nat) := [
  [13,5,13,16,10,16,10,13],
  [13,5,13,16,10,16,10,13],
  [13,5,13,16,10,16,10,17],
  [13,5,13,16,10,16,10,17],
  [13,5,13,16,10,16,15,3],
  [13,5,13,16,10,16,15,3],
  [13,5,13,16,10,16,15,7],
  [13,5,13,16,10,16,15,7]]

private def earlyNineChunk22 : List (List Nat) := [
  [13,5,13,16,15,2,1,3],
  [13,5,13,16,15,2,1,3],
  [13,5,13,16,15,2,1,8],
  [13,5,13,16,15,2,1,8],
  [13,5,13,16,15,2,5,13],
  [13,5,13,16,15,2,5,13],
  [13,5,13,16,15,2,5,18],
  [13,5,13,16,15,2,5,18]]

private def earlyNineChunk23 : List (List Nat) := [
  [13,5,13,16,15,6,11,3],
  [13,5,13,16,15,6,11,3],
  [13,5,13,16,15,6,11,7],
  [13,5,13,16,15,6,11,7],
  [13,5,13,16,15,6,15,13],
  [13,5,13,16,15,6,15,13],
  [13,5,13,16,15,6,15,17],
  [13,5,13,16,15,6,15,17]]

private def earlyNineChunk24 : List (List Nat) := [
  [13,5,18,2,1,2,11,3],
  [13,5,18,2,1,2,11,3],
  [13,5,18,2,1,2,11,7],
  [13,5,18,2,1,2,11,7],
  [13,5,18,2,1,2,15,13],
  [13,5,18,2,1,2,15,13],
  [13,5,18,2,1,2,15,17],
  [13,5,18,2,1,2,15,17]]

private def earlyNineChunk25 : List (List Nat) := [
  [13,5,18,2,1,7,1,3],
  [13,5,18,2,1,7,1,3],
  [13,5,18,2,1,7,1,8],
  [13,5,18,2,1,7,1,8],
  [13,5,18,2,1,7,5,13],
  [13,5,18,2,1,7,5,13],
  [13,5,18,2,1,7,5,18],
  [13,5,18,2,1,7,5,18]]

private def earlyNineChunk26 : List (List Nat) := [
  [13,5,18,2,5,12,10,13],
  [13,5,18,2,5,12,10,13],
  [13,5,18,2,5,12,10,17],
  [13,5,18,2,5,12,10,17],
  [13,5,18,2,5,12,15,3],
  [13,5,18,2,5,12,15,3],
  [13,5,18,2,5,12,15,7],
  [13,5,18,2,5,12,15,7]]

private def earlyNineChunk27 : List (List Nat) := [
  [13,5,18,2,5,17,0,13],
  [13,5,18,2,5,17,0,13],
  [13,5,18,2,5,17,0,18],
  [13,5,18,2,5,17,0,18],
  [13,5,18,2,5,17,5,3],
  [13,5,18,2,5,17,5,3],
  [13,5,18,2,5,17,5,8],
  [13,5,18,2,5,17,5,8]]

private def earlyNineChunk28 : List (List Nat) := [
  [13,5,18,6,11,2,1,3],
  [13,5,18,6,11,2,1,3],
  [13,5,18,6,11,2,1,8],
  [13,5,18,6,11,2,1,8],
  [13,5,18,6,11,2,5,13],
  [13,5,18,6,11,2,5,13],
  [13,5,18,6,11,2,5,18],
  [13,5,18,6,11,2,5,18]]

private def earlyNineChunk29 : List (List Nat) := [
  [13,5,18,6,11,6,11,3],
  [13,5,18,6,11,6,11,3],
  [13,5,18,6,11,6,11,7],
  [13,5,18,6,11,6,11,7],
  [13,5,18,6,11,6,15,13],
  [13,5,18,6,11,6,15,13],
  [13,5,18,6,11,6,15,17],
  [13,5,18,6,11,6,15,17]]

private def earlyNineChunk30 : List (List Nat) := [
  [13,5,18,6,15,12,0,13],
  [13,5,18,6,15,12,0,13],
  [13,5,18,6,15,12,0,18],
  [13,5,18,6,15,12,0,18],
  [13,5,18,6,15,12,5,3],
  [13,5,18,6,15,12,5,3],
  [13,5,18,6,15,12,5,8],
  [13,5,18,6,15,12,5,8]]

private def earlyNineChunk31 : List (List Nat) := [
  [13,5,18,6,15,16,10,13],
  [13,5,18,6,15,16,10,13],
  [13,5,18,6,15,16,10,17],
  [13,5,18,6,15,16,10,17],
  [13,5,18,6,15,16,15,3],
  [13,5,18,6,15,16,15,3],
  [13,5,18,6,15,16,15,7],
  [13,5,18,6,15,16,15,7]]

private def earlyNineRows : List (List Nat) :=
  earlyNineChunk00 ++ earlyNineChunk01 ++ earlyNineChunk02 ++ earlyNineChunk03 ++ earlyNineChunk04 ++ earlyNineChunk05 ++ earlyNineChunk06 ++ earlyNineChunk07 ++ earlyNineChunk08 ++ earlyNineChunk09 ++ earlyNineChunk10 ++ earlyNineChunk11 ++ earlyNineChunk12 ++ earlyNineChunk13 ++ earlyNineChunk14 ++ earlyNineChunk15 ++ earlyNineChunk16 ++ earlyNineChunk17 ++ earlyNineChunk18 ++ earlyNineChunk19 ++ earlyNineChunk20 ++ earlyNineChunk21 ++ earlyNineChunk22 ++ earlyNineChunk23 ++ earlyNineChunk24 ++ earlyNineChunk25 ++ earlyNineChunk26 ++ earlyNineChunk27 ++ earlyNineChunk28 ++ earlyNineChunk29 ++ earlyNineChunk30 ++ earlyNineChunk31

private theorem earlyNineRows_exact :
    inv (bad21 9) [13] 1 1 0=earlyNineRows := by
  decide +kernel

private theorem earlyNineChunk00_check :
    earlyNineChunk00.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk01_check :
    earlyNineChunk01.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk02_check :
    earlyNineChunk02.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk03_check :
    earlyNineChunk03.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk04_check :
    earlyNineChunk04.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk05_check :
    earlyNineChunk05.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk06_check :
    earlyNineChunk06.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk07_check :
    earlyNineChunk07.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk08_check :
    earlyNineChunk08.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk09_check :
    earlyNineChunk09.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk10_check :
    earlyNineChunk10.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk11_check :
    earlyNineChunk11.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk12_check :
    earlyNineChunk12.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk13_check :
    earlyNineChunk13.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk14_check :
    earlyNineChunk14.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk15_check :
    earlyNineChunk15.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk16_check :
    earlyNineChunk16.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk17_check :
    earlyNineChunk17.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk18_check :
    earlyNineChunk18.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk19_check :
    earlyNineChunk19.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk20_check :
    earlyNineChunk20.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk21_check :
    earlyNineChunk21.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk22_check :
    earlyNineChunk22.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk23_check :
    earlyNineChunk23.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk24_check :
    earlyNineChunk24.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk25_check :
    earlyNineChunk25.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk26_check :
    earlyNineChunk26.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk27_check :
    earlyNineChunk27.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk28_check :
    earlyNineChunk28.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk29_check :
    earlyNineChunk29.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk30_check :
    earlyNineChunk30.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyNineChunk31_check :
    earlyNineChunk31.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private def earlyTenChunk00 : List (List Nat) := [
  [13,1,3,12,10,12,0,14],
  [13,1,3,12,10,12,0,14],
  [13,1,3,12,10,12,0,18],
  [13,1,3,12,10,12,0,18],
  [13,1,3,12,10,12,5,4],
  [13,1,3,12,10,12,5,4],
  [13,1,3,12,10,12,5,8],
  [13,1,3,12,10,12,5,8]]

private def earlyTenChunk01 : List (List Nat) := [
  [13,1,3,12,10,16,10,13],
  [13,1,3,12,10,16,10,13],
  [13,1,3,12,10,16,10,18],
  [13,1,3,12,10,16,10,18],
  [13,1,3,12,10,16,15,3],
  [13,1,3,12,10,16,15,3],
  [13,1,3,12,10,16,15,8],
  [13,1,3,12,10,16,15,8]]

private def earlyTenChunk02 : List (List Nat) := [
  [13,1,3,12,15,2,1,4],
  [13,1,3,12,15,2,1,4],
  [13,1,3,12,15,2,1,8],
  [13,1,3,12,15,2,1,8],
  [13,1,3,12,15,2,5,14],
  [13,1,3,12,15,2,5,14],
  [13,1,3,12,15,2,5,18],
  [13,1,3,12,15,2,5,18]]

private def earlyTenChunk03 : List (List Nat) := [
  [13,1,3,12,15,6,11,3],
  [13,1,3,12,15,6,11,3],
  [13,1,3,12,15,6,11,8],
  [13,1,3,12,15,6,11,8],
  [13,1,3,12,15,6,15,13],
  [13,1,3,12,15,6,15,13],
  [13,1,3,12,15,6,15,18],
  [13,1,3,12,15,6,15,18]]

private def earlyTenChunk04 : List (List Nat) := [
  [13,1,3,17,0,12,10,13],
  [13,1,3,17,0,12,10,13],
  [13,1,3,17,0,12,10,18],
  [13,1,3,17,0,12,10,18],
  [13,1,3,17,0,12,15,3],
  [13,1,3,17,0,12,15,3],
  [13,1,3,17,0,12,15,8],
  [13,1,3,17,0,12,15,8]]

private def earlyTenChunk05 : List (List Nat) := [
  [13,1,3,17,0,17,0,14],
  [13,1,3,17,0,17,0,14],
  [13,1,3,17,0,17,0,18],
  [13,1,3,17,0,17,0,18],
  [13,1,3,17,0,17,5,4],
  [13,1,3,17,0,17,5,4],
  [13,1,3,17,0,17,5,8],
  [13,1,3,17,0,17,5,8]]

private def earlyTenChunk06 : List (List Nat) := [
  [13,1,3,17,5,2,11,3],
  [13,1,3,17,5,2,11,3],
  [13,1,3,17,5,2,11,8],
  [13,1,3,17,5,2,11,8],
  [13,1,3,17,5,2,15,13],
  [13,1,3,17,5,2,15,13],
  [13,1,3,17,5,2,15,18],
  [13,1,3,17,5,2,15,18]]

private def earlyTenChunk07 : List (List Nat) := [
  [13,1,3,17,5,7,1,4],
  [13,1,3,17,5,7,1,4],
  [13,1,3,17,5,7,1,8],
  [13,1,3,17,5,7,1,8],
  [13,1,3,17,5,7,5,14],
  [13,1,3,17,5,7,5,14],
  [13,1,3,17,5,7,5,18],
  [13,1,3,17,5,7,5,18]]

private def earlyTenChunk08 : List (List Nat) := [
  [13,1,8,2,11,2,1,4],
  [13,1,8,2,11,2,1,4],
  [13,1,8,2,11,2,1,8],
  [13,1,8,2,11,2,1,8],
  [13,1,8,2,11,2,5,14],
  [13,1,8,2,11,2,5,14],
  [13,1,8,2,11,2,5,18],
  [13,1,8,2,11,2,5,18]]

private def earlyTenChunk09 : List (List Nat) := [
  [13,1,8,2,11,6,11,3],
  [13,1,8,2,11,6,11,3],
  [13,1,8,2,11,6,11,8],
  [13,1,8,2,11,6,11,8],
  [13,1,8,2,11,6,15,13],
  [13,1,8,2,11,6,15,13],
  [13,1,8,2,11,6,15,18],
  [13,1,8,2,11,6,15,18]]

private def earlyTenChunk10 : List (List Nat) := [
  [13,1,8,2,15,12,0,14],
  [13,1,8,2,15,12,0,14],
  [13,1,8,2,15,12,0,18],
  [13,1,8,2,15,12,0,18],
  [13,1,8,2,15,12,5,4],
  [13,1,8,2,15,12,5,4],
  [13,1,8,2,15,12,5,8],
  [13,1,8,2,15,12,5,8]]

private def earlyTenChunk11 : List (List Nat) := [
  [13,1,8,2,15,16,10,13],
  [13,1,8,2,15,16,10,13],
  [13,1,8,2,15,16,10,18],
  [13,1,8,2,15,16,10,18],
  [13,1,8,2,15,16,15,3],
  [13,1,8,2,15,16,15,3],
  [13,1,8,2,15,16,15,8],
  [13,1,8,2,15,16,15,8]]

private def earlyTenChunk12 : List (List Nat) := [
  [13,1,8,7,1,2,11,3],
  [13,1,8,7,1,2,11,3],
  [13,1,8,7,1,2,11,8],
  [13,1,8,7,1,2,11,8],
  [13,1,8,7,1,2,15,13],
  [13,1,8,7,1,2,15,13],
  [13,1,8,7,1,2,15,18],
  [13,1,8,7,1,2,15,18]]

private def earlyTenChunk13 : List (List Nat) := [
  [13,1,8,7,1,7,1,4],
  [13,1,8,7,1,7,1,4],
  [13,1,8,7,1,7,1,8],
  [13,1,8,7,1,7,1,8],
  [13,1,8,7,1,7,5,14],
  [13,1,8,7,1,7,5,14],
  [13,1,8,7,1,7,5,18],
  [13,1,8,7,1,7,5,18]]

private def earlyTenChunk14 : List (List Nat) := [
  [13,1,8,7,5,12,10,13],
  [13,1,8,7,5,12,10,13],
  [13,1,8,7,5,12,10,18],
  [13,1,8,7,5,12,10,18],
  [13,1,8,7,5,12,15,3],
  [13,1,8,7,5,12,15,3],
  [13,1,8,7,5,12,15,8],
  [13,1,8,7,5,12,15,8]]

private def earlyTenChunk15 : List (List Nat) := [
  [13,1,8,7,5,17,0,14],
  [13,1,8,7,5,17,0,14],
  [13,1,8,7,5,17,0,18],
  [13,1,8,7,5,17,0,18],
  [13,1,8,7,5,17,5,4],
  [13,1,8,7,5,17,5,4],
  [13,1,8,7,5,17,5,8],
  [13,1,8,7,5,17,5,8]]

private def earlyTenChunk16 : List (List Nat) := [
  [13,5,13,12,0,12,10,13],
  [13,5,13,12,0,12,10,13],
  [13,5,13,12,0,12,10,18],
  [13,5,13,12,0,12,10,18],
  [13,5,13,12,0,12,15,3],
  [13,5,13,12,0,12,15,3],
  [13,5,13,12,0,12,15,8],
  [13,5,13,12,0,12,15,8]]

private def earlyTenChunk17 : List (List Nat) := [
  [13,5,13,12,0,17,0,14],
  [13,5,13,12,0,17,0,14],
  [13,5,13,12,0,17,0,18],
  [13,5,13,12,0,17,0,18],
  [13,5,13,12,0,17,5,4],
  [13,5,13,12,0,17,5,4],
  [13,5,13,12,0,17,5,8],
  [13,5,13,12,0,17,5,8]]

private def earlyTenChunk18 : List (List Nat) := [
  [13,5,13,12,5,2,11,3],
  [13,5,13,12,5,2,11,3],
  [13,5,13,12,5,2,11,8],
  [13,5,13,12,5,2,11,8],
  [13,5,13,12,5,2,15,13],
  [13,5,13,12,5,2,15,13],
  [13,5,13,12,5,2,15,18],
  [13,5,13,12,5,2,15,18]]

private def earlyTenChunk19 : List (List Nat) := [
  [13,5,13,12,5,7,1,4],
  [13,5,13,12,5,7,1,4],
  [13,5,13,12,5,7,1,8],
  [13,5,13,12,5,7,1,8],
  [13,5,13,12,5,7,5,14],
  [13,5,13,12,5,7,5,14],
  [13,5,13,12,5,7,5,18],
  [13,5,13,12,5,7,5,18]]

private def earlyTenChunk20 : List (List Nat) := [
  [13,5,13,16,10,12,0,14],
  [13,5,13,16,10,12,0,14],
  [13,5,13,16,10,12,0,18],
  [13,5,13,16,10,12,0,18],
  [13,5,13,16,10,12,5,4],
  [13,5,13,16,10,12,5,4],
  [13,5,13,16,10,12,5,8],
  [13,5,13,16,10,12,5,8]]

private def earlyTenChunk21 : List (List Nat) := [
  [13,5,13,16,10,16,10,13],
  [13,5,13,16,10,16,10,13],
  [13,5,13,16,10,16,10,18],
  [13,5,13,16,10,16,10,18],
  [13,5,13,16,10,16,15,3],
  [13,5,13,16,10,16,15,3],
  [13,5,13,16,10,16,15,8],
  [13,5,13,16,10,16,15,8]]

private def earlyTenChunk22 : List (List Nat) := [
  [13,5,13,16,15,2,1,4],
  [13,5,13,16,15,2,1,4],
  [13,5,13,16,15,2,1,8],
  [13,5,13,16,15,2,1,8],
  [13,5,13,16,15,2,5,14],
  [13,5,13,16,15,2,5,14],
  [13,5,13,16,15,2,5,18],
  [13,5,13,16,15,2,5,18]]

private def earlyTenChunk23 : List (List Nat) := [
  [13,5,13,16,15,6,11,3],
  [13,5,13,16,15,6,11,3],
  [13,5,13,16,15,6,11,8],
  [13,5,13,16,15,6,11,8],
  [13,5,13,16,15,6,15,13],
  [13,5,13,16,15,6,15,13],
  [13,5,13,16,15,6,15,18],
  [13,5,13,16,15,6,15,18]]

private def earlyTenChunk24 : List (List Nat) := [
  [13,5,18,2,1,2,11,3],
  [13,5,18,2,1,2,11,3],
  [13,5,18,2,1,2,11,8],
  [13,5,18,2,1,2,11,8],
  [13,5,18,2,1,2,15,13],
  [13,5,18,2,1,2,15,13],
  [13,5,18,2,1,2,15,18],
  [13,5,18,2,1,2,15,18]]

private def earlyTenChunk25 : List (List Nat) := [
  [13,5,18,2,1,7,1,4],
  [13,5,18,2,1,7,1,4],
  [13,5,18,2,1,7,1,8],
  [13,5,18,2,1,7,1,8],
  [13,5,18,2,1,7,5,14],
  [13,5,18,2,1,7,5,14],
  [13,5,18,2,1,7,5,18],
  [13,5,18,2,1,7,5,18]]

private def earlyTenChunk26 : List (List Nat) := [
  [13,5,18,2,5,12,10,13],
  [13,5,18,2,5,12,10,13],
  [13,5,18,2,5,12,10,18],
  [13,5,18,2,5,12,10,18],
  [13,5,18,2,5,12,15,3],
  [13,5,18,2,5,12,15,3],
  [13,5,18,2,5,12,15,8],
  [13,5,18,2,5,12,15,8]]

private def earlyTenChunk27 : List (List Nat) := [
  [13,5,18,2,5,17,0,14],
  [13,5,18,2,5,17,0,14],
  [13,5,18,2,5,17,0,18],
  [13,5,18,2,5,17,0,18],
  [13,5,18,2,5,17,5,4],
  [13,5,18,2,5,17,5,4],
  [13,5,18,2,5,17,5,8],
  [13,5,18,2,5,17,5,8]]

private def earlyTenChunk28 : List (List Nat) := [
  [13,5,18,6,11,2,1,4],
  [13,5,18,6,11,2,1,4],
  [13,5,18,6,11,2,1,8],
  [13,5,18,6,11,2,1,8],
  [13,5,18,6,11,2,5,14],
  [13,5,18,6,11,2,5,14],
  [13,5,18,6,11,2,5,18],
  [13,5,18,6,11,2,5,18]]

private def earlyTenChunk29 : List (List Nat) := [
  [13,5,18,6,11,6,11,3],
  [13,5,18,6,11,6,11,3],
  [13,5,18,6,11,6,11,8],
  [13,5,18,6,11,6,11,8],
  [13,5,18,6,11,6,15,13],
  [13,5,18,6,11,6,15,13],
  [13,5,18,6,11,6,15,18],
  [13,5,18,6,11,6,15,18]]

private def earlyTenChunk30 : List (List Nat) := [
  [13,5,18,6,15,12,0,14],
  [13,5,18,6,15,12,0,14],
  [13,5,18,6,15,12,0,18],
  [13,5,18,6,15,12,0,18],
  [13,5,18,6,15,12,5,4],
  [13,5,18,6,15,12,5,4],
  [13,5,18,6,15,12,5,8],
  [13,5,18,6,15,12,5,8]]

private def earlyTenChunk31 : List (List Nat) := [
  [13,5,18,6,15,16,10,13],
  [13,5,18,6,15,16,10,13],
  [13,5,18,6,15,16,10,18],
  [13,5,18,6,15,16,10,18],
  [13,5,18,6,15,16,15,3],
  [13,5,18,6,15,16,15,3],
  [13,5,18,6,15,16,15,8],
  [13,5,18,6,15,16,15,8]]

private def earlyTenRows : List (List Nat) :=
  earlyTenChunk00 ++ earlyTenChunk01 ++ earlyTenChunk02 ++ earlyTenChunk03 ++ earlyTenChunk04 ++ earlyTenChunk05 ++ earlyTenChunk06 ++ earlyTenChunk07 ++ earlyTenChunk08 ++ earlyTenChunk09 ++ earlyTenChunk10 ++ earlyTenChunk11 ++ earlyTenChunk12 ++ earlyTenChunk13 ++ earlyTenChunk14 ++ earlyTenChunk15 ++ earlyTenChunk16 ++ earlyTenChunk17 ++ earlyTenChunk18 ++ earlyTenChunk19 ++ earlyTenChunk20 ++ earlyTenChunk21 ++ earlyTenChunk22 ++ earlyTenChunk23 ++ earlyTenChunk24 ++ earlyTenChunk25 ++ earlyTenChunk26 ++ earlyTenChunk27 ++ earlyTenChunk28 ++ earlyTenChunk29 ++ earlyTenChunk30 ++ earlyTenChunk31

private theorem earlyTenRows_exact :
    inv (bad21 10) [13] 1 1 0=earlyTenRows := by
  decide +kernel

private theorem earlyTenChunk00_check :
    earlyTenChunk00.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk01_check :
    earlyTenChunk01.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk02_check :
    earlyTenChunk02.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk03_check :
    earlyTenChunk03.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk04_check :
    earlyTenChunk04.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk05_check :
    earlyTenChunk05.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk06_check :
    earlyTenChunk06.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk07_check :
    earlyTenChunk07.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk08_check :
    earlyTenChunk08.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk09_check :
    earlyTenChunk09.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk10_check :
    earlyTenChunk10.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk11_check :
    earlyTenChunk11.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk12_check :
    earlyTenChunk12.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk13_check :
    earlyTenChunk13.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk14_check :
    earlyTenChunk14.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk15_check :
    earlyTenChunk15.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk16_check :
    earlyTenChunk16.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk17_check :
    earlyTenChunk17.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk18_check :
    earlyTenChunk18.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk19_check :
    earlyTenChunk19.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk20_check :
    earlyTenChunk20.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk21_check :
    earlyTenChunk21.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk22_check :
    earlyTenChunk22.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk23_check :
    earlyTenChunk23.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk24_check :
    earlyTenChunk24.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk25_check :
    earlyTenChunk25.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk26_check :
    earlyTenChunk26.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk27_check :
    earlyTenChunk27.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk28_check :
    earlyTenChunk28.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk29_check :
    earlyTenChunk29.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk30_check :
    earlyTenChunk30.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

private theorem earlyTenChunk31_check :
    earlyTenChunk31.all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  decide +kernel

theorem late_rows_check :
    (inv bad25 [7] 1 0 1).all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  rw [lateRows_exact]
  simp only [lateRows, List.all_append,
    lateChunk00_check,
    lateChunk01_check,
    lateChunk02_check,
    lateChunk03_check,
    lateChunk04_check,
    lateChunk05_check,
    lateChunk06_check,
    lateChunk07_check,
    lateChunk08_check,
    lateChunk09_check,
    lateChunk10_check,
    lateChunk11_check,
    lateChunk12_check,
    lateChunk13_check,
    lateChunk14_check,
    lateChunk15_check,
    lateChunk16_check,
    lateChunk17_check,
    lateChunk18_check,
    lateChunk19_check,
    lateChunk20_check,
    lateChunk21_check,
    lateChunk22_check,
    lateChunk23_check,
    lateChunk24_check,
    lateChunk25_check,
    lateChunk26_check,
    lateChunk27_check,
    lateChunk28_check,
    lateChunk29_check,
    lateChunk30_check,
    lateChunk31_check, Bool.and_self]

theorem early_rows_check (a : Nat) (ha : a=9 ∨ a=10) :
    (inv (bad21 a) [13] 1 1 0).all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  rcases ha with rfl | rfl
  ·
    rw [earlyNineRows_exact]
    simp only [earlyNineRows, List.all_append,
      earlyNineChunk00_check,
      earlyNineChunk01_check,
      earlyNineChunk02_check,
      earlyNineChunk03_check,
      earlyNineChunk04_check,
      earlyNineChunk05_check,
      earlyNineChunk06_check,
      earlyNineChunk07_check,
      earlyNineChunk08_check,
      earlyNineChunk09_check,
      earlyNineChunk10_check,
      earlyNineChunk11_check,
      earlyNineChunk12_check,
      earlyNineChunk13_check,
      earlyNineChunk14_check,
      earlyNineChunk15_check,
      earlyNineChunk16_check,
      earlyNineChunk17_check,
      earlyNineChunk18_check,
      earlyNineChunk19_check,
      earlyNineChunk20_check,
      earlyNineChunk21_check,
      earlyNineChunk22_check,
      earlyNineChunk23_check,
      earlyNineChunk24_check,
      earlyNineChunk25_check,
      earlyNineChunk26_check,
      earlyNineChunk27_check,
      earlyNineChunk28_check,
      earlyNineChunk29_check,
      earlyNineChunk30_check,
      earlyNineChunk31_check, Bool.and_self]
  ·
    rw [earlyTenRows_exact]
    simp only [earlyTenRows, List.all_append,
      earlyTenChunk00_check,
      earlyTenChunk01_check,
      earlyTenChunk02_check,
      earlyTenChunk03_check,
      earlyTenChunk04_check,
      earlyTenChunk05_check,
      earlyTenChunk06_check,
      earlyTenChunk07_check,
      earlyTenChunk08_check,
      earlyTenChunk09_check,
      earlyTenChunk10_check,
      earlyTenChunk11_check,
      earlyTenChunk12_check,
      earlyTenChunk13_check,
      earlyTenChunk14_check,
      earlyTenChunk15_check,
      earlyTenChunk16_check,
      earlyTenChunk17_check,
      earlyTenChunk18_check,
      earlyTenChunk19_check,
      earlyTenChunk20_check,
      earlyTenChunk21_check,
      earlyTenChunk22_check,
      earlyTenChunk23_check,
      earlyTenChunk24_check,
      earlyTenChunk25_check,
      earlyTenChunk26_check,
      earlyTenChunk27_check,
      earlyTenChunk28_check,
      earlyTenChunk29_check,
      earlyTenChunk30_check,
      earlyTenChunk31_check, Bool.and_self]

theorem full_padded_prefix_mem
    (X seed ys Z : List Nat) (l h j r p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hj : j≤1)
    (hr : exitCarry X.reverse h=r) (hlen : ys.length≤X.length)
    (hseed : ∃ T, X=seed++T)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
      ys++Z) :
    X.take ys.length∈inv ys seed l r p := by
  have hcover := prefix_preimages_cover X seed ys Z l h 0 j
    (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t
    hX hG hl hh (by decide) hj hlen hseed hmap
  have hb : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j≤1 :=
    exit_bound _ j hj (fun a ha => hG a (List.mem_reverse.mp ha))
  have hc : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=1 := by omega
  rcases hc with h0 | h1
  · apply List.mem_append_left
    simpa only [hr,h0,Nat.add_zero] using hcover
  · apply List.mem_append_right
    simpa only [hr,h1] using hcover

theorem sixteen_prefix_mem
    (B E : List Nat) (n : Nat) (hB : bounded B)
    (hGB : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hBr : exitCarry B.reverse 1=1)
    (hSeedB : ∃ b T, (b=10 ∨ b=12 ∨ b=14) ∧ B=b::T)
    (hn : n≤B.length)
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E) :
    B.take n∈before16 (E.take n) := by
  have hlen := congrArg List.length h16
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hlen
  have hEn : n≤E.length := by omega
  have htake : (E.take n).length=n := List.length_take_of_le hEn
  have hcut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      E.take n++E.drop n := by rw [h16,List.take_append_drop]
  obtain ⟨b,T,hb,hBT⟩ := hSeedB
  have hm := full_padded_prefix_mem B [b] (E.take n) (E.drop n) 1 1 1 1 3 4
    hB hGB (by decide) (by decide) (by decide) hBr
    (by rw [htake]; exact hn) ⟨T,hBT⟩ hcut
  have hm' : B.take n∈inv (E.take n) [b] 1 1 3 := by
    simpa only [htake] using hm
  simp only [before16,List.mem_append]
  rcases hb with rfl | rfl | rfl
  · exact Or.inl (Or.inl hm')
  · exact Or.inl (Or.inr hm')
  · exact Or.inr hm'

theorem complete_phase16_to24_bad_prefix_impossible
    (B E S A P V : List Nat)
    (hB : bounded B)
    (hE : bounded E)
    (hS : bounded S)
    (hA : bounded A)
    (hP : bounded P)
    (hGB : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hGE : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hBr : exitCarry B.reverse 1=1) (hEr : exitCarry E.reverse 1=0)
    (hSr : exitCarry S.reverse 0=1) (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedB : ∃ b T, (b=10 ∨ b=12 ∨ b=14) ∧ B=b::T)
    (hSeedE : (∃ T, E=4::T) ∨ (∃ T, E=9::T))
    (hSeedS : ∃ T, S=13::T) (hSeedA : ∃ T, A=7::T)
    (hSeedP : ∃ T, P=7::T) (hElast : E.getLastD 0=10)
    (h16 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=S++[4])
    (h20 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=A++[16])
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=10::P)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=(bad25++V)++[4])
    : False := by
  have h16len := congrArg List.length h16
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h16len
  have h18len := congrArg List.length h18
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h18len
  simp only [List.length_append,List.length_cons,List.length_nil] at h18len
  have h20len := congrArg List.length h20
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have h22len := congrArg List.length h22
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h22len
  simp only [List.length_append,List.length_cons,List.length_nil] at h22len
  have h24len := congrArg List.length h24
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h24len
  simp only [bad25,List.length_append,List.length_cons,List.length_nil] at h24len
  have hP8 : 8≤P.length := by omega
  have hA8 : 8≤A.length := by omega
  have hS8 : 8≤S.length := by omega
  have hE8 : 8≤E.length := by omega
  have hB7 : 7≤B.length := by omega
  have hp7 : (P.take 7).length=7 := List.length_take_of_le (by omega)
  have ha8 : (A.take 8).length=8 := List.length_take_of_le hA8
  have hs8 : (S.take 8).length=8 := List.length_take_of_le hS8
  have hSinv : S.take 8∈inv (A.take 8) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 8++(A.drop 8++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := full_padded_prefix_mem S [13] (A.take 8) (A.drop 8++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha8]; exact hS8) hSeedS hc
    simpa only [ha8] using hm
  have hAinv : A.take 8∈inv (10::(P.take 8).take 7) [7] 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 7)++P.drop 7 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := full_padded_prefix_mem A [7] (10::P.take 7) (P.drop 7)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp7]; exact hA8) hSeedA hc
    have hmin : min (7:Nat) 8=7 := by decide
    simpa only [List.length_cons,hp7,List.take_take,hmin] using hm
  have hPinv : P.take 8∈inv bad25 [7] 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        bad25++(V++[4]) := by simpa only [List.append_assoc] using h24
    have hm := full_padded_prefix_mem P [7] bad25 (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr hP8 hSeedP hc
    simpa only [bad25,List.length_cons,List.length_nil] using hm
  have hLate := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp late_rows_check) (P.take 8) hPinv))
      (A.take 8) hAinv)
  have hArows : A.take 8=bad21 9 ∨ A.take 8=bad21 10 := by
    rcases hLate with hNil | hRows
    · exact False.elim (by simpa only [hNil,List.not_mem_nil] using hSinv)
    · exact hRows
  have hEinv : E.take 8∈before18 (S.take 8) := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        S.take 8++(S.drop 8++[4]) := by
      rw [h18,←List.append_assoc,List.take_append_drop]
    rcases hSeedE with h4 | h9
    · apply List.mem_append_left
      have hm := full_padded_prefix_mem E [4] (S.take 8) (S.drop 8++[4])
        1 1 0 0 3 2 hE hGE (by decide) (by decide) (by decide) hEr
        (by rw [hs8]; exact hE8) h4 hc
      simpa only [hs8] using hm
    · apply List.mem_append_right
      have hm := full_padded_prefix_mem E [9] (S.take 8) (S.drop 8++[4])
        1 1 0 0 3 2 hE hGE (by decide) (by decide) (by decide) hEr
        (by rw [hs8]; exact hE8) h9 hc
      simpa only [hs8] using hm
  have finish (a : Nat) (ha : a=9 ∨ a=10) (hArow : A.take 8=bad21 a) : False := by
    have hSrow : S.take 8∈inv (bad21 a) [13] 1 1 0 := by
      simpa only [hArow] using hSinv
    have hEarly := of_decide_eq_true
      ((List.all_eq_true.mp ((List.all_eq_true.mp (early_rows_check a ha))
        (S.take 8) hSrow)) (E.take 8) hEinv)
    by_cases hB8 : 8≤B.length
    · have hm := sixteen_prefix_mem B E 8 hB hGB hBr hSeedB hB8 h16
      simpa only [hEarly.1,List.not_mem_nil] using hm
    · have hEeq : E.length=8 := by omega
      have hEtake : E.take 8=E := List.take_of_length_le (by omega)
      have hm := sixteen_prefix_mem B E 7 hB hGB hBr hSeedB hB7 h16
      rcases hEarly.2 with hNil | hLast
      · have hmin : min (7:Nat) 8=7 := by decide
        have hNil' : before16 (E.take 7)=[] := by
          simpa only [List.take_take,hmin] using hNil
        simpa only [hNil',List.not_mem_nil] using hm
      · exact hLast (by simpa only [hEtake] using hElast)
  rcases hArows with h9 | h10
  · exact finish 9 (Or.inl rfl) h9
  · exact finish 10 (Or.inr rfl) h10

#print axioms lateRows_exact
#print axioms lateChunk00_check
#print axioms lateChunk01_check
#print axioms lateChunk02_check
#print axioms lateChunk03_check
#print axioms lateChunk04_check
#print axioms lateChunk05_check
#print axioms lateChunk06_check
#print axioms lateChunk07_check
#print axioms lateChunk08_check
#print axioms lateChunk09_check
#print axioms lateChunk10_check
#print axioms lateChunk11_check
#print axioms lateChunk12_check
#print axioms lateChunk13_check
#print axioms lateChunk14_check
#print axioms lateChunk15_check
#print axioms lateChunk16_check
#print axioms lateChunk17_check
#print axioms lateChunk18_check
#print axioms lateChunk19_check
#print axioms lateChunk20_check
#print axioms lateChunk21_check
#print axioms lateChunk22_check
#print axioms lateChunk23_check
#print axioms lateChunk24_check
#print axioms lateChunk25_check
#print axioms lateChunk26_check
#print axioms lateChunk27_check
#print axioms lateChunk28_check
#print axioms lateChunk29_check
#print axioms lateChunk30_check
#print axioms lateChunk31_check
#print axioms earlyNineRows_exact
#print axioms earlyNineChunk00_check
#print axioms earlyNineChunk01_check
#print axioms earlyNineChunk02_check
#print axioms earlyNineChunk03_check
#print axioms earlyNineChunk04_check
#print axioms earlyNineChunk05_check
#print axioms earlyNineChunk06_check
#print axioms earlyNineChunk07_check
#print axioms earlyNineChunk08_check
#print axioms earlyNineChunk09_check
#print axioms earlyNineChunk10_check
#print axioms earlyNineChunk11_check
#print axioms earlyNineChunk12_check
#print axioms earlyNineChunk13_check
#print axioms earlyNineChunk14_check
#print axioms earlyNineChunk15_check
#print axioms earlyNineChunk16_check
#print axioms earlyNineChunk17_check
#print axioms earlyNineChunk18_check
#print axioms earlyNineChunk19_check
#print axioms earlyNineChunk20_check
#print axioms earlyNineChunk21_check
#print axioms earlyNineChunk22_check
#print axioms earlyNineChunk23_check
#print axioms earlyNineChunk24_check
#print axioms earlyNineChunk25_check
#print axioms earlyNineChunk26_check
#print axioms earlyNineChunk27_check
#print axioms earlyNineChunk28_check
#print axioms earlyNineChunk29_check
#print axioms earlyNineChunk30_check
#print axioms earlyNineChunk31_check
#print axioms earlyTenRows_exact
#print axioms earlyTenChunk00_check
#print axioms earlyTenChunk01_check
#print axioms earlyTenChunk02_check
#print axioms earlyTenChunk03_check
#print axioms earlyTenChunk04_check
#print axioms earlyTenChunk05_check
#print axioms earlyTenChunk06_check
#print axioms earlyTenChunk07_check
#print axioms earlyTenChunk08_check
#print axioms earlyTenChunk09_check
#print axioms earlyTenChunk10_check
#print axioms earlyTenChunk11_check
#print axioms earlyTenChunk12_check
#print axioms earlyTenChunk13_check
#print axioms earlyTenChunk14_check
#print axioms earlyTenChunk15_check
#print axioms earlyTenChunk16_check
#print axioms earlyTenChunk17_check
#print axioms earlyTenChunk18_check
#print axioms earlyTenChunk19_check
#print axioms earlyTenChunk20_check
#print axioms earlyTenChunk21_check
#print axioms earlyTenChunk22_check
#print axioms earlyTenChunk23_check
#print axioms earlyTenChunk24_check
#print axioms earlyTenChunk25_check
#print axioms earlyTenChunk26_check
#print axioms earlyTenChunk27_check
#print axioms earlyTenChunk28_check
#print axioms earlyTenChunk29_check
#print axioms earlyTenChunk30_check
#print axioms earlyTenChunk31_check
#print axioms late_rows_check
#print axioms early_rows_check
#print axioms full_padded_prefix_mem
#print axioms sixteen_prefix_mem
#print axioms complete_phase16_to24_bad_prefix_impossible
end PhaseSixteenTwentyFourHighSevenExclusion
end UniformCapLeftTailDynamics
