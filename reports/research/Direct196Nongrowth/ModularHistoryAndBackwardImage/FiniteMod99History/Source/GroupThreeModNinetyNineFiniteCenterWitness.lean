import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. One fixed positive thirteen-row finite history.
Every canonical digit, folded column, lower/reflected carry and mod3/9/11/99
residue is explicit. The first K-non9 column at or after7 is15, the exact
midpoint of M-width30. The saved graph supplied a path; this certificate uses
only exact Foundation APIs and ordinary kernel arithmetic on fixed values.
No actual196 reachability, actual time, backward predecessor, periodic orbit
or arbitrary-width realization is asserted. Native verification is pending.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.GroupThreeModNinetyNineFiniteCenterWitness

def digitsX : Nat → Nat
  | 0 => 9
  | 1 => 5
  | 2 => 9
  | 3 => 9
  | 4 => 4
  | 5 => 9
  | 6 => 9
  | 7 => 5
  | 8 => 0
  | 9 => 0
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 3
  | 14 => 7
  | 15 => 0
  | 16 => 9
  | 17 => 9
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 4
  | 23 => 0
  | 24 => 0
  | 25 => 2
  | 26 => 3
  | 27 => 0
  | 28 => 1
  | _ => 0

def qX : Nat → Nat := columnSum digitsX 29

private theorem canX : Canonical 10320040000990739990059949959 digitsX 29 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 29, digitsX i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowX :
    Canonical 10320040000990739990059949959 digitsX 29 ∧
    Admissible 29 qX ∧
    (List.range 29).map qX = [10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10] ∧
    (List.range 30).map (carry qX) = [0,1,0,1,1,0,0,1,0,0,0,0,1,1,0,1,0,1,1,1,0,0,0,1,1,0,1,1,0,1] ∧
    (List.range 30).map (fun i => backCarry qX 29 i) = [1,0,1,1,0,1,1,0,0,0,1,1,1,0,1,0,1,1,0,0,0,0,1,0,0,1,1,0,1,0] ∧
    10320040000990739990059949959 % 3 = 1 ∧ 10320040000990739990059949959 % 9 = 7 ∧
    10320040000990739990059949959 % 11 = 0 ∧ 10320040000990739990059949959 % 99 = 88 ∧
    DecimalDigits.value qX 29 % 11 = 0 := by
  exact ⟨canX, NormalizationBridge.canonical_admissible 10320040000990739990059949959 digitsX 29 canX, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsW : Nat → Nat
  | 0 => 0
  | 1 => 6
  | 2 => 2
  | 3 => 2
  | 4 => 5
  | 5 => 9
  | 6 => 3
  | 7 => 6
  | 8 => 0
  | 9 => 0
  | 10 => 9
  | 11 => 8
  | 12 => 9
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | 16 => 8
  | 17 => 9
  | 18 => 0
  | 19 => 1
  | 20 => 0
  | 21 => 5
  | 22 => 3
  | 23 => 0
  | 24 => 5
  | 25 => 1
  | 26 => 3
  | 27 => 6
  | 28 => 0
  | 29 => 1
  | _ => 0

def qW : Nat → Nat := columnSum digitsW 30

private theorem canW : Canonical 106315035010984449890063952260 digitsW 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 30, digitsW i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowW :
    Canonical 106315035010984449890063952260 digitsW 30 ∧
    Admissible 30 qW ∧
    (List.range 30).map qW = [1,6,8,5,6,14,3,9,5,0,10,8,18,12,8,8,12,18,8,10,0,5,9,3,14,6,5,8,6,1] ∧
    (List.range 31).map (carry qW) = [0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,0,1,1,0,1,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 31).map (fun i => backCarry qW 30 i) = [0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,0,1,1,0,1,0,0,0,0,1,0,0,0,0,0,0] ∧
    106315035010984449890063952260 % 3 = 2 ∧ 106315035010984449890063952260 % 9 = 5 ∧
    106315035010984449890063952260 % 11 = 0 ∧ 106315035010984449890063952260 % 99 = 77 ∧
    DecimalDigits.value qW 30 % 11 = 0 := by
  exact ⟨canW, NormalizationBridge.canonical_admissible 106315035010984449890063952260 digitsW 30 canW, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsV : Nat → Nat
  | 0 => 1
  | 1 => 6
  | 2 => 8
  | 3 => 5
  | 4 => 6
  | 5 => 4
  | 6 => 4
  | 7 => 9
  | 8 => 5
  | 9 => 0
  | 10 => 0
  | 11 => 9
  | 12 => 8
  | 13 => 3
  | 14 => 9
  | 15 => 8
  | 16 => 2
  | 17 => 9
  | 18 => 9
  | 19 => 0
  | 20 => 1
  | 21 => 5
  | 22 => 9
  | 23 => 3
  | 24 => 4
  | 25 => 7
  | 26 => 5
  | 27 => 8
  | 28 => 6
  | 29 => 1
  | _ => 0

def qV : Nat → Nat := columnSum digitsV 30

private theorem canV : Canonical 168574395109928938900594465861 digitsV 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 30, digitsV i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowV :
    Canonical 168574395109928938900594465861 digitsV 30 ∧
    Admissible 30 qV ∧
    (List.range 30).map qV = [2,12,16,10,13,8,7,18,10,1,0,18,17,5,17,17,5,17,18,0,1,10,18,7,8,13,10,16,12,2] ∧
    (List.range 31).map (carry qV) = [0,0,1,1,1,1,0,0,1,1,0,0,1,1,0,1,1,0,1,1,0,0,1,1,0,0,1,1,1,1,0] ∧
    (List.range 31).map (fun i => backCarry qV 30 i) = [0,1,1,1,1,0,0,1,1,0,0,1,1,0,1,1,0,1,1,0,0,1,1,0,0,1,1,1,1,0,0] ∧
    168574395109928938900594465861 % 3 = 1 ∧ 168574395109928938900594465861 % 9 = 1 ∧
    168574395109928938900594465861 % 11 = 0 ∧ 168574395109928938900594465861 % 99 = 55 ∧
    DecimalDigits.value qV 30 % 11 = 0 := by
  exact ⟨canV, NormalizationBridge.canonical_admissible 168574395109928938900594465861 digitsV 30 canV, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsS : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 4
  | 5 => 9
  | 6 => 7
  | 7 => 8
  | 8 => 1
  | 9 => 2
  | 10 => 0
  | 11 => 8
  | 12 => 8
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 6
  | 17 => 7
  | 18 => 9
  | 19 => 1
  | 20 => 1
  | 21 => 0
  | 22 => 9
  | 23 => 8
  | 24 => 8
  | 25 => 3
  | 26 => 1
  | 27 => 7
  | 28 => 3
  | 29 => 3
  | _ => 0

def qS : Nat → Nat := columnSum digitsS 30

private theorem canS : Canonical 337138890119768768802187941722 digitsS 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 30, digitsS i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowS :
    Canonical 337138890119768768802187941722 digitsS 30 ∧
    Admissible 30 qS ∧
    (List.range 30).map qS = [5,5,14,2,7,17,15,17,1,3,1,17,15,12,15,15,12,15,17,1,3,1,17,15,17,7,2,14,5,5] ∧
    (List.range 31).map (carry qS) = [0,0,0,1,0,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,0,0,0,1,1,1,0,0,1,0,0] ∧
    (List.range 31).map (fun i => backCarry qS 30 i) = [0,0,1,0,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,0,0,0,1,1,1,0,0,1,0,0,0] ∧
    337138890119768768802187941722 % 3 = 2 ∧ 337138890119768768802187941722 % 9 = 2 ∧
    337138890119768768802187941722 % 11 = 0 ∧ 337138890119768768802187941722 % 99 = 11 ∧
    DecimalDigits.value qS 30 % 11 = 0 := by
  exact ⟨canS, NormalizationBridge.canonical_admissible 337138890119768768802187941722 digitsS 30 canS, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsM : Nat → Nat
  | 0 => 5
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 7
  | 5 => 7
  | 6 => 6
  | 7 => 8
  | 8 => 2
  | 9 => 3
  | 10 => 1
  | 11 => 7
  | 12 => 6
  | 13 => 3
  | 14 => 6
  | 15 => 6
  | 16 => 3
  | 17 => 6
  | 18 => 8
  | 19 => 2
  | 20 => 3
  | 21 => 1
  | 22 => 7
  | 23 => 6
  | 24 => 8
  | 25 => 8
  | 26 => 2
  | 27 => 4
  | 28 => 6
  | 29 => 5
  | _ => 0

def qM : Nat → Nat := columnSum digitsM 30

private theorem canM : Canonical 564288671328636636713286773455 digitsM 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 30, digitsM i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowM :
    Canonical 564288671328636636713286773455 digitsM 30 ∧
    Admissible 30 qM ∧
    (List.range 30).map qM = [10,11,8,5,15,15,12,15,3,6,3,15,12,6,12,12,6,12,15,3,6,3,15,12,15,15,5,8,11,10] ∧
    (List.range 31).map (carry qM) = [0,1,1,0,0,1,1,1,1,0,0,0,1,1,0,1,1,0,1,1,0,0,0,1,1,1,1,0,0,1,1] ∧
    (List.range 31).map (fun i => backCarry qM 30 i) = [1,1,0,0,1,1,1,1,0,0,0,1,1,0,1,1,0,1,1,0,0,0,1,1,1,1,0,0,1,1,0] ∧
    564288671328636636713286773455 % 3 = 1 ∧ 564288671328636636713286773455 % 9 = 4 ∧
    564288671328636636713286773455 % 11 = 0 ∧ 564288671328636636713286773455 % 99 = 22 ∧
    DecimalDigits.value qM 30 % 11 = 0 := by
  exact ⟨canM, NormalizationBridge.canonical_admissible 564288671328636636713286773455 digitsM 30 canM, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsK : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 9
  | 3 => 5
  | 4 => 5
  | 5 => 6
  | 6 => 3
  | 7 => 6
  | 8 => 4
  | 9 => 6
  | 10 => 3
  | 11 => 5
  | 12 => 3
  | 13 => 7
  | 14 => 2
  | 15 => 3
  | 16 => 7
  | 17 => 2
  | 18 => 6
  | 19 => 4
  | 20 => 6
  | 21 => 3
  | 22 => 5
  | 23 => 3
  | 24 => 6
  | 25 => 6
  | 26 => 6
  | 27 => 8
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | _ => 0

def qK : Nat → Nat := columnSum digitsK 31

private theorem canK : Canonical 1118666353646273273536463655920 digitsK 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 31, digitsK i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowK :
    Canonical 1118666353646273273536463655920 digitsK 31 ∧
    Admissible 31 qK ∧
    (List.range 31).map qK = [1,3,10,13,11,12,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,9,9,12,11,13,10,3,1] ∧
    (List.range 32).map (carry qK) = [0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0] ∧
    (List.range 32).map (fun i => backCarry qK 31 i) = [0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0] ∧
    1118666353646273273536463655920 % 3 = 2 ∧ 1118666353646273273536463655920 % 9 = 8 ∧
    1118666353646273273536463655920 % 11 = 0 ∧ 1118666353646273273536463655920 % 99 = 44 ∧
    DecimalDigits.value qK 31 % 11 = 0 := by
  exact ⟨canK, NormalizationBridge.canonical_admissible 1118666353646273273536463655920 digitsK 31 canK, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsJ : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 4
  | 4 => 2
  | 5 => 3
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 7
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 9
  | 25 => 2
  | 26 => 2
  | 27 => 4
  | 28 => 1
  | 29 => 4
  | 30 => 1
  | _ => 0

def qJ : Nat → Nat := columnSum digitsJ 31

private theorem canJ : Canonical 1414229999999997000000000324031 digitsJ 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 31, digitsJ i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowJ :
    Canonical 1414229999999997000000000324031 digitsJ 31 ∧
    Admissible 31 qJ ∧
    (List.range 31).map qJ = [2,7,1,8,4,5,9,9,9,9,9,9,9,9,9,14,9,9,9,9,9,9,9,9,9,5,4,8,1,7,2] ∧
    (List.range 32).map (carry qJ) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0] ∧
    (List.range 32).map (fun i => backCarry qJ 31 i) = [0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ∧
    1414229999999997000000000324031 % 3 = 1 ∧ 1414229999999997000000000324031 % 9 = 7 ∧
    1414229999999997000000000324031 % 11 = 0 ∧ 1414229999999997000000000324031 % 99 = 88 ∧
    DecimalDigits.value qJ 31 % 11 = 0 := by
  exact ⟨canJ, NormalizationBridge.canonical_admissible 1414229999999997000000000324031 digitsJ 31 canJ, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsC : Nat → Nat
  | 0 => 2
  | 1 => 7
  | 2 => 1
  | 3 => 8
  | 4 => 4
  | 5 => 5
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 4
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 6
  | 26 => 4
  | 27 => 8
  | 28 => 1
  | 29 => 7
  | 30 => 2
  | _ => 0

def qC : Nat → Nat := columnSum digitsC 31

private theorem canC : Canonical 2718460000000004999999999548172 digitsC 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 31, digitsC i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowC :
    Canonical 2718460000000004999999999548172 digitsC 31 ∧
    Admissible 31 qC ∧
    (List.range 31).map qC = [4,14,2,16,8,11,9,9,9,9,9,9,9,9,9,8,9,9,9,9,9,9,9,9,9,11,8,16,2,14,4] ∧
    (List.range 32).map (carry qC) = [0,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0] ∧
    (List.range 32).map (fun i => backCarry qC 31 i) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,1,0,0] ∧
    2718460000000004999999999548172 % 3 = 2 ∧ 2718460000000004999999999548172 % 9 = 5 ∧
    2718460000000004999999999548172 % 11 = 0 ∧ 2718460000000004999999999548172 % 99 = 77 ∧
    DecimalDigits.value qC 31 % 11 = 0 := by
  exact ⟨canC, NormalizationBridge.canonical_admissible 2718460000000004999999999548172 digitsC 31 canC, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsB : Nat → Nat
  | 0 => 4
  | 1 => 4
  | 2 => 3
  | 3 => 6
  | 4 => 9
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 9
  | 25 => 1
  | 26 => 9
  | 27 => 6
  | 28 => 3
  | 29 => 4
  | 30 => 5
  | _ => 0

def qB : Nat → Nat := columnSum digitsB 31

private theorem canB : Canonical 5436919999999999000000000196344 digitsB 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 31, digitsB i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowB :
    Canonical 5436919999999999000000000196344 digitsB 31 ∧
    Admissible 31 qB ∧
    (List.range 31).map qB = [9,8,6,12,18,2,9,9,9,9,9,9,9,9,9,18,9,9,9,9,9,9,9,9,9,2,18,12,6,8,9] ∧
    (List.range 32).map (carry qB) = [0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,0,0,0] ∧
    (List.range 32).map (fun i => backCarry qB 31 i) = [0,0,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0] ∧
    5436919999999999000000000196344 % 3 = 1 ∧ 5436919999999999000000000196344 % 9 = 1 ∧
    5436919999999999000000000196344 % 11 = 0 ∧ 5436919999999999000000000196344 % 99 = 55 ∧
    DecimalDigits.value qB 31 % 11 = 0 := by
  exact ⟨canB, NormalizationBridge.canonical_admissible 5436919999999999000000000196344 digitsB 31 canB, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsF : Nat → Nat
  | 0 => 9
  | 1 => 8
  | 2 => 6
  | 3 => 2
  | 4 => 9
  | 5 => 3
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 8
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 3
  | 26 => 8
  | 27 => 3
  | 28 => 7
  | 29 => 8
  | 30 => 9
  | _ => 0

def qF : Nat → Nat := columnSum digitsF 31

private theorem canF : Canonical 9873830000000008999999999392689 digitsF 31 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 31, digitsF i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowF :
    Canonical 9873830000000008999999999392689 digitsF 31 ∧
    Admissible 31 qF ∧
    (List.range 31).map qF = [18,16,13,5,17,6,9,9,9,9,9,9,9,9,9,16,9,9,9,9,9,9,9,9,9,6,17,5,13,16,18] ∧
    (List.range 32).map (carry qF) = [0,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,1,1,1] ∧
    (List.range 32).map (fun i => backCarry qF 31 i) = [1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0] ∧
    9873830000000008999999999392689 % 3 = 2 ∧ 9873830000000008999999999392689 % 9 = 2 ∧
    9873830000000008999999999392689 % 11 = 0 ∧ 9873830000000008999999999392689 % 99 = 11 ∧
    DecimalDigits.value qF 31 % 11 = 0 := by
  exact ⟨canF, NormalizationBridge.canonical_admissible 9873830000000008999999999392689 digitsF 31 canF, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsA : Nat → Nat
  | 0 => 8
  | 1 => 7
  | 2 => 4
  | 3 => 6
  | 4 => 7
  | 5 => 7
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 6
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 7
  | 26 => 7
  | 27 => 6
  | 28 => 3
  | 29 => 7
  | 30 => 9
  | 31 => 1
  | _ => 0

def qA : Nat → Nat := columnSum digitsA 32

private theorem canA : Canonical 19736770000000006999999999776478 digitsA 32 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 32, digitsA i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowA :
    Canonical 19736770000000006999999999776478 digitsA 32 ∧
    Admissible 32 qA ∧
    (List.range 32).map qA = [9,16,11,9,13,14,16,9,9,9,9,9,9,9,9,6,6,9,9,9,9,9,9,9,9,16,14,13,9,11,16,9] ∧
    (List.range 33).map (carry qA) = [0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1] ∧
    (List.range 33).map (fun i => backCarry qA 32 i) = [1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0] ∧
    19736770000000006999999999776478 % 3 = 1 ∧ 19736770000000006999999999776478 % 9 = 4 ∧
    19736770000000006999999999776478 % 11 = 0 ∧ 19736770000000006999999999776478 % 99 = 22 ∧
    DecimalDigits.value qA 32 % 11 = 0 := by
  exact ⟨canA, NormalizationBridge.canonical_admissible 19736770000000006999999999776478 digitsA 32 canA, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsE : Nat → Nat
  | 0 => 9
  | 1 => 6
  | 2 => 2
  | 3 => 0
  | 4 => 4
  | 5 => 5
  | 6 => 7
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 7
  | 16 => 6
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 9
  | 25 => 6
  | 26 => 5
  | 27 => 4
  | 28 => 0
  | 29 => 2
  | 30 => 7
  | 31 => 0
  | 32 => 1
  | _ => 0

def qE : Nat → Nat := columnSum digitsE 33

private theorem canE : Canonical 107204569999999967000000007540269 digitsE 33 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 33, digitsE i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowE :
    Canonical 107204569999999967000000007540269 digitsE 33 ∧
    Admissible 33 qE ∧
    (List.range 33).map qE = [10,6,9,2,4,9,12,6,9,9,9,9,9,9,9,16,12,16,9,9,9,9,9,9,9,6,12,9,4,2,9,6,10] ∧
    (List.range 34).map (carry qE) = [0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,0,0,0,0,1] ∧
    (List.range 34).map (fun i => backCarry qE 33 i) = [1,0,0,0,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0] ∧
    107204569999999967000000007540269 % 3 = 2 ∧ 107204569999999967000000007540269 % 9 = 8 ∧
    107204569999999967000000007540269 % 11 = 0 ∧ 107204569999999967000000007540269 % 99 = 44 ∧
    DecimalDigits.value qE 33 % 11 = 0 := by
  exact ⟨canE, NormalizationBridge.canonical_admissible 107204569999999967000000007540269 digitsE 33 canE, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def digitsD : Nat → Nat
  | 0 => 0
  | 1 => 7
  | 2 => 9
  | 3 => 2
  | 4 => 4
  | 5 => 9
  | 6 => 2
  | 7 => 7
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 6
  | 16 => 3
  | 17 => 7
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 7
  | 26 => 2
  | 27 => 0
  | 28 => 5
  | 29 => 2
  | 30 => 9
  | 31 => 6
  | 32 => 0
  | 33 => 1
  | _ => 0

def qD : Nat → Nat := columnSum digitsD 34

private theorem canD : Canonical 1069250270000000736999999972942970 digitsD 34 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 34, digitsD i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowD :
    Canonical 1069250270000000736999999972942970 digitsD 34 ∧
    Admissible 34 qD ∧
    (List.range 34).map qD = [1,7,15,11,6,14,2,9,16,9,9,9,9,9,9,6,10,10,6,9,9,9,9,9,9,16,9,2,14,6,11,15,7,1] ∧
    (List.range 35).map (carry qD) = [0,0,0,1,1,0,1,0,0,1,1,1,1,1,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,0,1,1,0,0] ∧
    (List.range 35).map (fun i => backCarry qD 34 i) = [0,0,1,1,0,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,0,0,1,0,1,1,0,0,0] ∧
    1069250270000000736999999972942970 % 3 = 1 ∧ 1069250270000000736999999972942970 % 9 = 7 ∧
    1069250270000000736999999972942970 % 11 = 0 ∧ 1069250270000000736999999972942970 % 99 = 88 ∧
    DecimalDigits.value qD 34 % 11 = 0 := by
  exact ⟨canD, NormalizationBridge.canonical_admissible 1069250270000000736999999972942970 digitsD 34 canD, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem stepX : Lychrel196.step 10320040000990739990059949959 = 106315035010984449890063952260 := by
  exact (FoldedDecimal.step_eq_word_value 10320040000990739990059949959 digitsX qX 29
    canX (fun _ _ => rfl)).trans (by decide)

private theorem stepW : Lychrel196.step 106315035010984449890063952260 = 168574395109928938900594465861 := by
  exact (FoldedDecimal.step_eq_word_value 106315035010984449890063952260 digitsW qW 30
    canW (fun _ _ => rfl)).trans (by decide)

private theorem stepV : Lychrel196.step 168574395109928938900594465861 = 337138890119768768802187941722 := by
  exact (FoldedDecimal.step_eq_word_value 168574395109928938900594465861 digitsV qV 30
    canV (fun _ _ => rfl)).trans (by decide)

private theorem stepS : Lychrel196.step 337138890119768768802187941722 = 564288671328636636713286773455 := by
  exact (FoldedDecimal.step_eq_word_value 337138890119768768802187941722 digitsS qS 30
    canS (fun _ _ => rfl)).trans (by decide)

private theorem stepM : Lychrel196.step 564288671328636636713286773455 = 1118666353646273273536463655920 := by
  exact (FoldedDecimal.step_eq_word_value 564288671328636636713286773455 digitsM qM 30
    canM (fun _ _ => rfl)).trans (by decide)

private theorem stepK : Lychrel196.step 1118666353646273273536463655920 = 1414229999999997000000000324031 := by
  exact (FoldedDecimal.step_eq_word_value 1118666353646273273536463655920 digitsK qK 31
    canK (fun _ _ => rfl)).trans (by decide)

private theorem stepJ : Lychrel196.step 1414229999999997000000000324031 = 2718460000000004999999999548172 := by
  exact (FoldedDecimal.step_eq_word_value 1414229999999997000000000324031 digitsJ qJ 31
    canJ (fun _ _ => rfl)).trans (by decide)

private theorem stepC : Lychrel196.step 2718460000000004999999999548172 = 5436919999999999000000000196344 := by
  exact (FoldedDecimal.step_eq_word_value 2718460000000004999999999548172 digitsC qC 31
    canC (fun _ _ => rfl)).trans (by decide)

private theorem stepB : Lychrel196.step 5436919999999999000000000196344 = 9873830000000008999999999392689 := by
  exact (FoldedDecimal.step_eq_word_value 5436919999999999000000000196344 digitsB qB 31
    canB (fun _ _ => rfl)).trans (by decide)

private theorem stepF : Lychrel196.step 9873830000000008999999999392689 = 19736770000000006999999999776478 := by
  exact (FoldedDecimal.step_eq_word_value 9873830000000008999999999392689 digitsF qF 31
    canF (fun _ _ => rfl)).trans (by decide)

private theorem stepA : Lychrel196.step 19736770000000006999999999776478 = 107204569999999967000000007540269 := by
  exact (FoldedDecimal.step_eq_word_value 19736770000000006999999999776478 digitsA qA 32
    canA (fun _ _ => rfl)).trans (by decide)

private theorem stepE : Lychrel196.step 107204569999999967000000007540269 = 1069250270000000736999999972942970 := by
  exact (FoldedDecimal.step_eq_word_value 107204569999999967000000007540269 digitsE qE 33
    canE (fun _ _ => rfl)).trans (by decide)

private theorem orbit_0 : orbit 10320040000990739990059949959 0 = 10320040000990739990059949959 := by
  rfl

private theorem orbit_1 : orbit 10320040000990739990059949959 1 = 106315035010984449890063952260 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 0) = 106315035010984449890063952260
  exact (congrArg Lychrel196.step orbit_0).trans stepX

private theorem orbit_2 : orbit 10320040000990739990059949959 2 = 168574395109928938900594465861 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 1) = 168574395109928938900594465861
  exact (congrArg Lychrel196.step orbit_1).trans stepW

private theorem orbit_3 : orbit 10320040000990739990059949959 3 = 337138890119768768802187941722 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 2) = 337138890119768768802187941722
  exact (congrArg Lychrel196.step orbit_2).trans stepV

private theorem orbit_4 : orbit 10320040000990739990059949959 4 = 564288671328636636713286773455 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 3) = 564288671328636636713286773455
  exact (congrArg Lychrel196.step orbit_3).trans stepS

private theorem orbit_5 : orbit 10320040000990739990059949959 5 = 1118666353646273273536463655920 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 4) = 1118666353646273273536463655920
  exact (congrArg Lychrel196.step orbit_4).trans stepM

private theorem orbit_6 : orbit 10320040000990739990059949959 6 = 1414229999999997000000000324031 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 5) = 1414229999999997000000000324031
  exact (congrArg Lychrel196.step orbit_5).trans stepK

private theorem orbit_7 : orbit 10320040000990739990059949959 7 = 2718460000000004999999999548172 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 6) = 2718460000000004999999999548172
  exact (congrArg Lychrel196.step orbit_6).trans stepJ

private theorem orbit_8 : orbit 10320040000990739990059949959 8 = 5436919999999999000000000196344 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 7) = 5436919999999999000000000196344
  exact (congrArg Lychrel196.step orbit_7).trans stepC

private theorem orbit_9 : orbit 10320040000990739990059949959 9 = 9873830000000008999999999392689 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 8) = 9873830000000008999999999392689
  exact (congrArg Lychrel196.step orbit_8).trans stepB

private theorem orbit_10 : orbit 10320040000990739990059949959 10 = 19736770000000006999999999776478 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 9) = 19736770000000006999999999776478
  exact (congrArg Lychrel196.step orbit_9).trans stepF

private theorem orbit_11 : orbit 10320040000990739990059949959 11 = 107204569999999967000000007540269 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 10) = 107204569999999967000000007540269
  exact (congrArg Lychrel196.step orbit_10).trans stepA

private theorem orbit_12 : orbit 10320040000990739990059949959 12 = 1069250270000000736999999972942970 := by
  change Lychrel196.step (orbit 10320040000990739990059949959 11) = 1069250270000000736999999972942970
  exact (congrArg Lychrel196.step orbit_11).trans stepE

private theorem finite_modular_trace :
    ∀ k, k ≤ 12 → orbit 10320040000990739990059949959 k % 11 = 0 ∧
      orbit 10320040000990739990059949959 k % 99 = (88 * 2^k) % 99 := by
  intro k hk
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_0).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_0).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_1).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_1).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_2).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_2).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_3).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_3).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_4).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_4).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_5).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_5).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_6).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_6).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_7).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_7).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_8).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_8).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_9).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_9).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_10).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_10).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_11).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_11).trans (by decide)⟩
  · exact ⟨(congrArg (fun n : Nat => n % 11) orbit_12).trans (by decide),
      (congrArg (fun n : Nat => n % 99) orbit_12).trans (by decide)⟩

theorem positive_mod99_twelve_step_history :
    0 < 10320040000990739990059949959 ∧ 10320040000990739990059949959 ≠ 196 ∧
    10320040000990739990059949959 % 3 = 1 ∧ 10320040000990739990059949959 % 9 = 7 ∧
    10320040000990739990059949959 % 11 = 0 ∧ 10320040000990739990059949959 % 99 = 88 ∧
    (orbit 10320040000990739990059949959 0 = 10320040000990739990059949959 ∧
      orbit 10320040000990739990059949959 1 = 106315035010984449890063952260 ∧
      orbit 10320040000990739990059949959 2 = 168574395109928938900594465861 ∧
      orbit 10320040000990739990059949959 3 = 337138890119768768802187941722 ∧
      orbit 10320040000990739990059949959 4 = 564288671328636636713286773455 ∧
      orbit 10320040000990739990059949959 5 = 1118666353646273273536463655920 ∧
      orbit 10320040000990739990059949959 6 = 1414229999999997000000000324031 ∧
      orbit 10320040000990739990059949959 7 = 2718460000000004999999999548172 ∧
      orbit 10320040000990739990059949959 8 = 5436919999999999000000000196344 ∧
      orbit 10320040000990739990059949959 9 = 9873830000000008999999999392689 ∧
      orbit 10320040000990739990059949959 10 = 19736770000000006999999999776478 ∧
      orbit 10320040000990739990059949959 11 = 107204569999999967000000007540269 ∧
      orbit 10320040000990739990059949959 12 = 1069250270000000736999999972942970) ∧
    (∀ k, k ≤ 12 → orbit 10320040000990739990059949959 k % 11 = 0 ∧
      orbit 10320040000990739990059949959 k % 99 = (88 * 2^k) % 99) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨orbit_0, orbit_1, orbit_2, orbit_3, orbit_4, orbit_5, orbit_6, orbit_7, orbit_8, orbit_9, orbit_10, orbit_11, orbit_12⟩, finite_modular_trace⟩

theorem complete_thirteen_row_mod99_realization :
    (Canonical 10320040000990739990059949959 digitsX 29 ∧
    Admissible 29 qX ∧
    (List.range 29).map qX = [10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10] ∧
    (List.range 30).map (carry qX) = [0,1,0,1,1,0,0,1,0,0,0,0,1,1,0,1,0,1,1,1,0,0,0,1,1,0,1,1,0,1] ∧
    (List.range 30).map (fun i => backCarry qX 29 i) = [1,0,1,1,0,1,1,0,0,0,1,1,1,0,1,0,1,1,0,0,0,0,1,0,0,1,1,0,1,0] ∧
    10320040000990739990059949959 % 3 = 1 ∧ 10320040000990739990059949959 % 9 = 7 ∧
    10320040000990739990059949959 % 11 = 0 ∧ 10320040000990739990059949959 % 99 = 88 ∧
    DecimalDigits.value qX 29 % 11 = 0) ∧
    (Canonical 106315035010984449890063952260 digitsW 30 ∧
    Admissible 30 qW ∧
    (List.range 30).map qW = [1,6,8,5,6,14,3,9,5,0,10,8,18,12,8,8,12,18,8,10,0,5,9,3,14,6,5,8,6,1] ∧
    (List.range 31).map (carry qW) = [0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,0,1,1,0,1,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 31).map (fun i => backCarry qW 30 i) = [0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,0,1,1,0,1,0,0,0,0,1,0,0,0,0,0,0] ∧
    106315035010984449890063952260 % 3 = 2 ∧ 106315035010984449890063952260 % 9 = 5 ∧
    106315035010984449890063952260 % 11 = 0 ∧ 106315035010984449890063952260 % 99 = 77 ∧
    DecimalDigits.value qW 30 % 11 = 0) ∧
    (Canonical 168574395109928938900594465861 digitsV 30 ∧
    Admissible 30 qV ∧
    (List.range 30).map qV = [2,12,16,10,13,8,7,18,10,1,0,18,17,5,17,17,5,17,18,0,1,10,18,7,8,13,10,16,12,2] ∧
    (List.range 31).map (carry qV) = [0,0,1,1,1,1,0,0,1,1,0,0,1,1,0,1,1,0,1,1,0,0,1,1,0,0,1,1,1,1,0] ∧
    (List.range 31).map (fun i => backCarry qV 30 i) = [0,1,1,1,1,0,0,1,1,0,0,1,1,0,1,1,0,1,1,0,0,1,1,0,0,1,1,1,1,0,0] ∧
    168574395109928938900594465861 % 3 = 1 ∧ 168574395109928938900594465861 % 9 = 1 ∧
    168574395109928938900594465861 % 11 = 0 ∧ 168574395109928938900594465861 % 99 = 55 ∧
    DecimalDigits.value qV 30 % 11 = 0) ∧
    (Canonical 337138890119768768802187941722 digitsS 30 ∧
    Admissible 30 qS ∧
    (List.range 30).map qS = [5,5,14,2,7,17,15,17,1,3,1,17,15,12,15,15,12,15,17,1,3,1,17,15,17,7,2,14,5,5] ∧
    (List.range 31).map (carry qS) = [0,0,0,1,0,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,0,0,0,1,1,1,0,0,1,0,0] ∧
    (List.range 31).map (fun i => backCarry qS 30 i) = [0,0,1,0,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,0,0,0,1,1,1,0,0,1,0,0,0] ∧
    337138890119768768802187941722 % 3 = 2 ∧ 337138890119768768802187941722 % 9 = 2 ∧
    337138890119768768802187941722 % 11 = 0 ∧ 337138890119768768802187941722 % 99 = 11 ∧
    DecimalDigits.value qS 30 % 11 = 0) ∧
    (Canonical 564288671328636636713286773455 digitsM 30 ∧
    Admissible 30 qM ∧
    (List.range 30).map qM = [10,11,8,5,15,15,12,15,3,6,3,15,12,6,12,12,6,12,15,3,6,3,15,12,15,15,5,8,11,10] ∧
    (List.range 31).map (carry qM) = [0,1,1,0,0,1,1,1,1,0,0,0,1,1,0,1,1,0,1,1,0,0,0,1,1,1,1,0,0,1,1] ∧
    (List.range 31).map (fun i => backCarry qM 30 i) = [1,1,0,0,1,1,1,1,0,0,0,1,1,0,1,1,0,1,1,0,0,0,1,1,1,1,0,0,1,1,0] ∧
    564288671328636636713286773455 % 3 = 1 ∧ 564288671328636636713286773455 % 9 = 4 ∧
    564288671328636636713286773455 % 11 = 0 ∧ 564288671328636636713286773455 % 99 = 22 ∧
    DecimalDigits.value qM 30 % 11 = 0) ∧
    (Canonical 1118666353646273273536463655920 digitsK 31 ∧
    Admissible 31 qK ∧
    (List.range 31).map qK = [1,3,10,13,11,12,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,9,9,12,11,13,10,3,1] ∧
    (List.range 32).map (carry qK) = [0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0] ∧
    (List.range 32).map (fun i => backCarry qK 31 i) = [0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0] ∧
    1118666353646273273536463655920 % 3 = 2 ∧ 1118666353646273273536463655920 % 9 = 8 ∧
    1118666353646273273536463655920 % 11 = 0 ∧ 1118666353646273273536463655920 % 99 = 44 ∧
    DecimalDigits.value qK 31 % 11 = 0) ∧
    (Canonical 1414229999999997000000000324031 digitsJ 31 ∧
    Admissible 31 qJ ∧
    (List.range 31).map qJ = [2,7,1,8,4,5,9,9,9,9,9,9,9,9,9,14,9,9,9,9,9,9,9,9,9,5,4,8,1,7,2] ∧
    (List.range 32).map (carry qJ) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0] ∧
    (List.range 32).map (fun i => backCarry qJ 31 i) = [0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ∧
    1414229999999997000000000324031 % 3 = 1 ∧ 1414229999999997000000000324031 % 9 = 7 ∧
    1414229999999997000000000324031 % 11 = 0 ∧ 1414229999999997000000000324031 % 99 = 88 ∧
    DecimalDigits.value qJ 31 % 11 = 0) ∧
    (Canonical 2718460000000004999999999548172 digitsC 31 ∧
    Admissible 31 qC ∧
    (List.range 31).map qC = [4,14,2,16,8,11,9,9,9,9,9,9,9,9,9,8,9,9,9,9,9,9,9,9,9,11,8,16,2,14,4] ∧
    (List.range 32).map (carry qC) = [0,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0] ∧
    (List.range 32).map (fun i => backCarry qC 31 i) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,1,0,0] ∧
    2718460000000004999999999548172 % 3 = 2 ∧ 2718460000000004999999999548172 % 9 = 5 ∧
    2718460000000004999999999548172 % 11 = 0 ∧ 2718460000000004999999999548172 % 99 = 77 ∧
    DecimalDigits.value qC 31 % 11 = 0) ∧
    (Canonical 5436919999999999000000000196344 digitsB 31 ∧
    Admissible 31 qB ∧
    (List.range 31).map qB = [9,8,6,12,18,2,9,9,9,9,9,9,9,9,9,18,9,9,9,9,9,9,9,9,9,2,18,12,6,8,9] ∧
    (List.range 32).map (carry qB) = [0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,0,0,0] ∧
    (List.range 32).map (fun i => backCarry qB 31 i) = [0,0,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0] ∧
    5436919999999999000000000196344 % 3 = 1 ∧ 5436919999999999000000000196344 % 9 = 1 ∧
    5436919999999999000000000196344 % 11 = 0 ∧ 5436919999999999000000000196344 % 99 = 55 ∧
    DecimalDigits.value qB 31 % 11 = 0) ∧
    (Canonical 9873830000000008999999999392689 digitsF 31 ∧
    Admissible 31 qF ∧
    (List.range 31).map qF = [18,16,13,5,17,6,9,9,9,9,9,9,9,9,9,16,9,9,9,9,9,9,9,9,9,6,17,5,13,16,18] ∧
    (List.range 32).map (carry qF) = [0,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,0,1,1,1] ∧
    (List.range 32).map (fun i => backCarry qF 31 i) = [1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0] ∧
    9873830000000008999999999392689 % 3 = 2 ∧ 9873830000000008999999999392689 % 9 = 2 ∧
    9873830000000008999999999392689 % 11 = 0 ∧ 9873830000000008999999999392689 % 99 = 11 ∧
    DecimalDigits.value qF 31 % 11 = 0) ∧
    (Canonical 19736770000000006999999999776478 digitsA 32 ∧
    Admissible 32 qA ∧
    (List.range 32).map qA = [9,16,11,9,13,14,16,9,9,9,9,9,9,9,9,6,6,9,9,9,9,9,9,9,9,16,14,13,9,11,16,9] ∧
    (List.range 33).map (carry qA) = [0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1] ∧
    (List.range 33).map (fun i => backCarry qA 32 i) = [1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0] ∧
    19736770000000006999999999776478 % 3 = 1 ∧ 19736770000000006999999999776478 % 9 = 4 ∧
    19736770000000006999999999776478 % 11 = 0 ∧ 19736770000000006999999999776478 % 99 = 22 ∧
    DecimalDigits.value qA 32 % 11 = 0) ∧
    (Canonical 107204569999999967000000007540269 digitsE 33 ∧
    Admissible 33 qE ∧
    (List.range 33).map qE = [10,6,9,2,4,9,12,6,9,9,9,9,9,9,9,16,12,16,9,9,9,9,9,9,9,6,12,9,4,2,9,6,10] ∧
    (List.range 34).map (carry qE) = [0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,1,1,0,0,0,0,1] ∧
    (List.range 34).map (fun i => backCarry qE 33 i) = [1,0,0,0,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0] ∧
    107204569999999967000000007540269 % 3 = 2 ∧ 107204569999999967000000007540269 % 9 = 8 ∧
    107204569999999967000000007540269 % 11 = 0 ∧ 107204569999999967000000007540269 % 99 = 44 ∧
    DecimalDigits.value qE 33 % 11 = 0) ∧
    (Canonical 1069250270000000736999999972942970 digitsD 34 ∧
    Admissible 34 qD ∧
    (List.range 34).map qD = [1,7,15,11,6,14,2,9,16,9,9,9,9,9,9,6,10,10,6,9,9,9,9,9,9,16,9,2,14,6,11,15,7,1] ∧
    (List.range 35).map (carry qD) = [0,0,0,1,1,0,1,0,0,1,1,1,1,1,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,0,1,1,0,0] ∧
    (List.range 35).map (fun i => backCarry qD 34 i) = [0,0,1,1,0,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,0,0,1,0,1,1,0,0,0] ∧
    1069250270000000736999999972942970 % 3 = 1 ∧ 1069250270000000736999999972942970 % 9 = 7 ∧
    1069250270000000736999999972942970 % 11 = 0 ∧ 1069250270000000736999999972942970 % 99 = 88 ∧
    DecimalDigits.value qD 34 % 11 = 0) := by
  exact ⟨rowX, rowW, rowV, rowS, rowM, rowK, rowJ, rowC, rowB, rowF, rowA, rowE, rowD⟩

theorem retained_mod99_group_three_center_exit :
    (List.range 6).map qX = [10,5,12,11,4,9] ∧
    (List.range 6).map qW = [1,6,8,5,6,14] ∧
    (List.range 6).map qV = [2,12,16,10,13,8] ∧
    (List.range 6).map qS = [5,5,14,2,7,17] ∧
    (List.range 6).map qM = [10,11,8,5,15,15] ∧
    (List.range 7).map qK = [1,3,10,13,11,12,9] ∧
    (List.range 7).map qJ = [2,7,1,8,4,5,9] ∧
    (List.range 7).map qC = [4,14,2,16,8,11,9] ∧
    (List.range 7).map qB = [9,8,6,12,18,2,9] ∧
    (List.range 7).map qF = [18,16,13,5,17,6,9] ∧
    (List.range 12).map qD = [1,7,15,11,6,14,2,9,16,9,9,9] ∧
    [carry qX 29,carry qW 30,carry qV 30,carry qS 30,carry qM 30,carry qK 31,carry qJ 31,carry qC 31,carry qB 31,carry qF 31,carry qA 32,carry qE 33] = [1,0,0,0,1,0,0,0,0,1,1,1] ∧
    qM 6 = 12 ∧
    qM 7 = 15 ∧
    qF 5 = 6 ∧
    qK 5 = 12 ∧
    qD 5 = 14 ∧
    (∀ i, 7 ≤ i → i < 15 → qK i = 9) ∧
    qK 15 ≠ 9 ∧
    qK 15 = 6 ∧
    qJ 15 = 14 ∧
    qC 15 = 8 ∧
    qB 15 = 18 ∧
    qF 15 = 16 ∧
    qM 14 = 12 ∧
    qM 15 = 12 ∧
    carry qM 15 = 1 ∧
    carry qM 16 = 1 ∧
    backCarry qM 30 15 = 1 ∧
    2*15 = 30 ∧
    15 < 30-5 ∧
    DecimalDigits.value qX 29 % 11 = 0 ∧
    10320040000990739990059949959 % 99 = 88 := by
  have hBefore : ∀ i, 7 ≤ i → i < 15 → qK i = 9 := by
    have hFinite : ∀ i : Fin 15, 7 ≤ i.val → qK i.val = 9 := by decide
    intro i hLow hHigh
    exact hFinite ⟨i, hHigh⟩ hLow
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hBefore, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms positive_mod99_twelve_step_history
#print axioms complete_thirteen_row_mod99_realization
#print axioms retained_mod99_group_three_center_exit
end P196.Direct196Nongrowth.GroupThreeModNinetyNineFiniteCenterWitness
