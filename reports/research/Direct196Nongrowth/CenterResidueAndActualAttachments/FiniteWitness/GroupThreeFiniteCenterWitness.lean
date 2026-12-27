import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Two fixed positive finite histories from frozen DATA.
Both explicitly named seeds reach the same current value after12 reverse-add
steps and join after2. All actual canonical digits, full folded words and both
carry traces are retained. The first K-non9 column is13, exactly the midpoint.
No search is rerun. No actual196 reachability, P196 return cycle, or arbitrary
finite-word extension theorem is claimed. Ordinary kernel decide only.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness

def digitsX0 : Nat → Nat
  | 0 => 9
  | 1 => 5
  | 2 => 3
  | 3 => 9
  | 4 => 4
  | 5 => 9
  | 6 => 9
  | 7 => 5
  | 8 => 1
  | 9 => 9
  | 10 => 9
  | 11 => 6
  | 12 => 9
  | 13 => 0
  | 14 => 0
  | 15 => 3
  | 16 => 0
  | 17 => 0
  | 18 => 4
  | 19 => 0
  | 20 => 0
  | 21 => 2
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | _ => 0

def qX0 : Nat → Nat := columnSum digitsX0 25

private theorem canX0 : Canonical 1002004003009699159949359 digitsX0 25 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 25, digitsX0 i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowX0 :
    Canonical 1002004003009699159949359 digitsX0 25 ∧
    Admissible 25 qX0 ∧
    (List.range 25).map qX0 = [10,5,3,11,4,9,13,5,1,12,9,6,18,6,9,12,1,5,13,9,4,11,3,5,10] ∧
    (List.range 26).map (carry qX0) = [0,1,0,0,1,0,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,1,0,0,1] ∧
    (List.range 26).map (fun i => backCarry qX0 25 i) = [1,0,0,1,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,1,0,0,1,0] := by
  exact ⟨canX0, NormalizationBridge.canonical_admissible 1002004003009699159949359 digitsX0 25 canX0, by decide, by decide, by decide⟩

def digitsW0 : Nat → Nat
  | 0 => 0
  | 1 => 6
  | 2 => 3
  | 3 => 1
  | 4 => 5
  | 5 => 9
  | 6 => 3
  | 7 => 6
  | 8 => 1
  | 9 => 2
  | 10 => 0
  | 11 => 7
  | 12 => 8
  | 13 => 7
  | 14 => 9
  | 15 => 2
  | 16 => 2
  | 17 => 5
  | 18 => 3
  | 19 => 0
  | 20 => 5
  | 21 => 1
  | 22 => 4
  | 23 => 5
  | 24 => 0
  | 25 => 1
  | _ => 0

def qW0 : Nat → Nat := columnSum digitsW0 26

private theorem canW0 : Canonical 10541503522978702163951360 digitsW0 26 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 26, digitsW0 i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowW0 :
    Canonical 10541503522978702163951360 digitsW0 26 ∧
    Admissible 26 qW0 ∧
    (List.range 26).map qW0 = [1,6,8,5,6,14,3,9,6,4,2,16,15,15,16,2,4,6,9,3,14,6,5,8,6,1] ∧
    (List.range 27).map (carry qW0) = [0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 27).map (fun i => backCarry qW0 26 i) = [0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,0] := by
  exact ⟨canW0, NormalizationBridge.canonical_admissible 10541503522978702163951360 digitsW0 26 canW0, by decide, by decide, by decide⟩

def digitsV : Nat → Nat
  | 0 => 1
  | 1 => 6
  | 2 => 8
  | 3 => 5
  | 4 => 6
  | 5 => 4
  | 6 => 4
  | 7 => 9
  | 8 => 6
  | 9 => 4
  | 10 => 2
  | 11 => 6
  | 12 => 6
  | 13 => 6
  | 14 => 7
  | 15 => 3
  | 16 => 4
  | 17 => 6
  | 18 => 9
  | 19 => 3
  | 20 => 4
  | 21 => 7
  | 22 => 5
  | 23 => 8
  | 24 => 6
  | 25 => 1
  | _ => 0

def qV : Nat → Nat := columnSum digitsV 26

private theorem canV : Canonical 16857439643766624694465861 digitsV 26 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 26, digitsV i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowV :
    Canonical 16857439643766624694465861 digitsV 26 ∧
    Admissible 26 qV ∧
    (List.range 26).map qV = [2,12,16,10,13,8,7,18,12,8,5,13,12,12,13,5,8,12,18,7,8,13,10,16,12,2] ∧
    (List.range 27).map (carry qV) = [0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0] ∧
    (List.range 27).map (fun i => backCarry qV 26 i) = [0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0] := by
  exact ⟨canV, NormalizationBridge.canonical_admissible 16857439643766624694465861 digitsV 26 canV, by decide, by decide, by decide⟩

def digitsS : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 4
  | 5 => 9
  | 6 => 7
  | 7 => 8
  | 8 => 3
  | 9 => 9
  | 10 => 5
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 4
  | 15 => 6
  | 16 => 8
  | 17 => 2
  | 18 => 9
  | 19 => 8
  | 20 => 8
  | 21 => 3
  | 22 => 1
  | 23 => 7
  | 24 => 3
  | 25 => 3
  | _ => 0

def qS : Nat → Nat := columnSum digitsS 26

private theorem canS : Canonical 33713889286433359387941722 digitsS 26 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 26, digitsS i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowS :
    Canonical 33713889286433359387941722 digitsS 26 ∧
    Admissible 26 qS ∧
    (List.range 26).map qS = [5,5,14,2,7,17,15,17,5,17,11,7,6,6,7,11,17,5,17,15,17,7,2,14,5,5] ∧
    (List.range 27).map (carry qS) = [0,0,0,1,0,0,1,1,1,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,0,0] ∧
    (List.range 27).map (fun i => backCarry qS 26 i) = [0,0,1,0,0,1,1,1,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,0,0,0] := by
  exact ⟨canS, NormalizationBridge.canonical_admissible 33713889286433359387941722 digitsS 26 canS, by decide, by decide, by decide⟩

def digitsM : Nat → Nat
  | 0 => 5
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 7
  | 5 => 7
  | 6 => 6
  | 7 => 8
  | 8 => 6
  | 9 => 7
  | 10 => 2
  | 11 => 8
  | 12 => 6
  | 13 => 6
  | 14 => 7
  | 15 => 1
  | 16 => 8
  | 17 => 6
  | 18 => 7
  | 19 => 6
  | 20 => 8
  | 21 => 8
  | 22 => 2
  | 23 => 4
  | 24 => 6
  | 25 => 5
  | _ => 0

def qM : Nat → Nat := columnSum digitsM 26

private theorem canM : Canonical 56428867681766827686773455 digitsM 26 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 26, digitsM i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowM :
    Canonical 56428867681766827686773455 digitsM 26 ∧
    Admissible 26 qM ∧
    (List.range 26).map qM = [10,11,8,5,15,15,12,15,12,15,3,15,12,12,15,3,15,12,15,12,15,15,5,8,11,10] ∧
    (List.range 27).map (carry qM) = [0,1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1] ∧
    (List.range 27).map (fun i => backCarry qM 26 i) = [1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1,0] := by
  exact ⟨canM, NormalizationBridge.canonical_admissible 56428867681766827686773455 digitsM 26 canM, by decide, by decide, by decide⟩

def digitsK : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 9
  | 3 => 5
  | 4 => 5
  | 5 => 6
  | 6 => 3
  | 7 => 6
  | 8 => 3
  | 9 => 6
  | 10 => 4
  | 11 => 5
  | 12 => 3
  | 13 => 3
  | 14 => 6
  | 15 => 4
  | 16 => 5
  | 17 => 3
  | 18 => 6
  | 19 => 3
  | 20 => 6
  | 21 => 6
  | 22 => 6
  | 23 => 8
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | _ => 0

def qK : Nat → Nat := columnSum digitsK 27

private theorem canK : Canonical 111866636354633546363655920 digitsK 27 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 27, digitsK i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowK :
    Canonical 111866636354633546363655920 digitsK 27 ∧
    Admissible 27 qK ∧
    (List.range 27).map qK = [1,3,10,13,11,12,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,12,11,13,10,3,1] ∧
    (List.range 28).map (carry qK) = [0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,0,0] ∧
    (List.range 28).map (fun i => backCarry qK 27 i) = [0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0] := by
  exact ⟨canK, NormalizationBridge.canonical_admissible 111866636354633546363655920 digitsK 27 canK, by decide, by decide, by decide⟩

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
  | 13 => 7
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 2
  | 22 => 2
  | 23 => 4
  | 24 => 1
  | 25 => 4
  | 26 => 1
  | _ => 0

def qJ : Nat → Nat := columnSum digitsJ 27

private theorem canJ : Canonical 141422999999970000000324031 digitsJ 27 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 27, digitsJ i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowJ :
    Canonical 141422999999970000000324031 digitsJ 27 ∧
    Admissible 27 qJ ∧
    (List.range 27).map qJ = [2,7,1,8,4,5,9,9,9,9,9,9,9,14,9,9,9,9,9,9,9,5,4,8,1,7,2] ∧
    (List.range 28).map (carry qJ) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0] ∧
    (List.range 28).map (fun i => backCarry qJ 27 i) = [0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  exact ⟨canJ, NormalizationBridge.canonical_admissible 141422999999970000000324031 digitsJ 27 canJ, by decide, by decide, by decide⟩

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
  | 13 => 4
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 6
  | 22 => 4
  | 23 => 8
  | 24 => 1
  | 25 => 7
  | 26 => 2
  | _ => 0

def qC : Nat → Nat := columnSum digitsC 27

private theorem canC : Canonical 271846000000049999999548172 digitsC 27 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 27, digitsC i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowC :
    Canonical 271846000000049999999548172 digitsC 27 ∧
    Admissible 27 qC ∧
    (List.range 27).map qC = [4,14,2,16,8,11,9,9,9,9,9,9,9,8,9,9,9,9,9,9,9,11,8,16,2,14,4] ∧
    (List.range 28).map (carry qC) = [0,0,1,0,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,0,1,0] ∧
    (List.range 28).map (fun i => backCarry qC 27 i) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,0,0] := by
  exact ⟨canC, NormalizationBridge.canonical_admissible 271846000000049999999548172 digitsC 27 canC, by decide, by decide, by decide⟩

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
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 1
  | 22 => 9
  | 23 => 6
  | 24 => 3
  | 25 => 4
  | 26 => 5
  | _ => 0

def qB : Nat → Nat := columnSum digitsB 27

private theorem canB : Canonical 543691999999990000000196344 digitsB 27 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 27, digitsB i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowB :
    Canonical 543691999999990000000196344 digitsB 27 ∧
    Admissible 27 qB ∧
    (List.range 27).map qB = [9,8,6,12,18,2,9,9,9,9,9,9,9,18,9,9,9,9,9,9,9,2,18,12,6,8,9] ∧
    (List.range 28).map (carry qB) = [0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,0,0] ∧
    (List.range 28).map (fun i => backCarry qB 27 i) = [0,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0] := by
  exact ⟨canB, NormalizationBridge.canonical_admissible 543691999999990000000196344 digitsB 27 canB, by decide, by decide, by decide⟩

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
  | 13 => 8
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 3
  | 22 => 8
  | 23 => 3
  | 24 => 7
  | 25 => 8
  | 26 => 9
  | _ => 0

def qF : Nat → Nat := columnSum digitsF 27

private theorem canF : Canonical 987383000000089999999392689 digitsF 27 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 27, digitsF i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowF :
    Canonical 987383000000089999999392689 digitsF 27 ∧
    Admissible 27 qF ∧
    (List.range 27).map qF = [18,16,13,5,17,6,9,9,9,9,9,9,9,16,9,9,9,9,9,9,9,6,17,5,13,16,18] ∧
    (List.range 28).map (carry qF) = [0,1,1,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,1,1] ∧
    (List.range 28).map (fun i => backCarry qF 27 i) = [1,1,1,0,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,1,1,0] := by
  exact ⟨canF, NormalizationBridge.canonical_admissible 987383000000089999999392689 digitsF 27 canF, by decide, by decide, by decide⟩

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
  | 13 => 6
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 7
  | 22 => 7
  | 23 => 6
  | 24 => 3
  | 25 => 7
  | 26 => 9
  | 27 => 1
  | _ => 0

def qA : Nat → Nat := columnSum digitsA 28

private theorem canA : Canonical 1973677000000069999999776478 digitsA 28 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 28, digitsA i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowA :
    Canonical 1973677000000069999999776478 digitsA 28 ∧
    Admissible 28 qA ∧
    (List.range 28).map qA = [9,16,11,9,13,14,16,9,9,9,9,9,9,6,6,9,9,9,9,9,9,16,14,13,9,11,16,9] ∧
    (List.range 29).map (carry qA) = [0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1] ∧
    (List.range 29).map (fun i => backCarry qA 28 i) = [1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0] := by
  exact ⟨canA, NormalizationBridge.canonical_admissible 1973677000000069999999776478 digitsA 28 canA, by decide, by decide, by decide⟩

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
  | 13 => 7
  | 14 => 6
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 6
  | 22 => 5
  | 23 => 4
  | 24 => 0
  | 25 => 2
  | 26 => 7
  | 27 => 0
  | 28 => 1
  | _ => 0

def qE : Nat → Nat := columnSum digitsE 29

private theorem canE : Canonical 10720456999999670000007540269 digitsE 29 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 29, digitsE i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowE :
    Canonical 10720456999999670000007540269 digitsE 29 ∧
    Admissible 29 qE ∧
    (List.range 29).map qE = [10,6,9,2,4,9,12,6,9,9,9,9,9,16,12,16,9,9,9,9,9,6,12,9,4,2,9,6,10] ∧
    (List.range 30).map (carry qE) = [0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,0,0,0,1] ∧
    (List.range 30).map (fun i => backCarry qE 29 i) = [1,0,0,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0] := by
  exact ⟨canE, NormalizationBridge.canonical_admissible 10720456999999670000007540269 digitsE 29 canE, by decide, by decide, by decide⟩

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
  | 13 => 6
  | 14 => 3
  | 15 => 7
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 7
  | 22 => 2
  | 23 => 0
  | 24 => 5
  | 25 => 2
  | 26 => 9
  | 27 => 6
  | 28 => 0
  | 29 => 1
  | _ => 0

def qD : Nat → Nat := columnSum digitsD 30

private theorem canD : Canonical 106925027000007369999972942970 digitsD 30 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 30, digitsD i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowD :
    Canonical 106925027000007369999972942970 digitsD 30 ∧
    Admissible 30 qD ∧
    (List.range 30).map qD = [1,7,15,11,6,14,2,9,16,9,9,9,9,6,10,10,6,9,9,9,9,16,9,2,14,6,11,15,7,1] ∧
    (List.range 31).map (carry qD) = [0,0,0,1,1,0,1,0,0,1,1,1,1,1,0,1,1,0,0,0,0,0,1,1,0,1,0,1,1,0,0] ∧
    (List.range 31).map (fun i => backCarry qD 30 i) = [0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,1,0,1,1,1,1,1,0,0,1,0,1,1,0,0,0] := by
  exact ⟨canD, NormalizationBridge.canonical_admissible 106925027000007369999972942970 digitsD 30 canD, by decide, by decide, by decide⟩

def digitsX1 : Nat → Nat
  | 0 => 9
  | 1 => 5
  | 2 => 9
  | 3 => 2
  | 4 => 4
  | 5 => 9
  | 6 => 9
  | 7 => 5
  | 8 => 1
  | 9 => 9
  | 10 => 9
  | 11 => 6
  | 12 => 9
  | 13 => 0
  | 14 => 0
  | 15 => 3
  | 16 => 0
  | 17 => 0
  | 18 => 4
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 3
  | 23 => 0
  | 24 => 1
  | _ => 0

def qX1 : Nat → Nat := columnSum digitsX1 25

private theorem canX1 : Canonical 1030004003009699159942959 digitsX1 25 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 25, digitsX1 i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowX1 :
    Canonical 1030004003009699159942959 digitsX1 25 ∧
    Admissible 25 qX1 ∧
    (List.range 25).map qX1 = [10,5,12,2,4,9,13,5,1,12,9,6,18,6,9,12,1,5,13,9,4,2,12,5,10] ∧
    (List.range 26).map (carry qX1) = [0,1,0,1,0,0,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,0,1,0,1] ∧
    (List.range 26).map (fun i => backCarry qX1 25 i) = [1,0,1,0,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,0,1,0,1,0] := by
  exact ⟨canX1, NormalizationBridge.canonical_admissible 1030004003009699159942959 digitsX1 25 canX1, by decide, by decide, by decide⟩

def digitsW1 : Nat → Nat
  | 0 => 0
  | 1 => 6
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 9
  | 6 => 3
  | 7 => 6
  | 8 => 1
  | 9 => 2
  | 10 => 0
  | 11 => 7
  | 12 => 8
  | 13 => 7
  | 14 => 9
  | 15 => 2
  | 16 => 2
  | 17 => 5
  | 18 => 3
  | 19 => 0
  | 20 => 5
  | 21 => 2
  | 22 => 2
  | 23 => 6
  | 24 => 0
  | 25 => 1
  | _ => 0

def qW1 : Nat → Nat := columnSum digitsW1 26

private theorem canW1 : Canonical 10622503522978702163943260 digitsW1 26 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hDigits : ∀ i : Fin 26, digitsW1 i ≤ 9 := by decide
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem rowW1 :
    Canonical 10622503522978702163943260 digitsW1 26 ∧
    Admissible 26 qW1 ∧
    (List.range 26).map qW1 = [1,6,8,5,6,14,3,9,6,4,2,16,15,15,16,2,4,6,9,3,14,6,5,8,6,1] ∧
    (List.range 27).map (carry qW1) = [0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 27).map (fun i => backCarry qW1 26 i) = [0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,0] := by
  exact ⟨canW1, NormalizationBridge.canonical_admissible 10622503522978702163943260 digitsW1 26 canW1, by decide, by decide, by decide⟩

private theorem stepX0 : Lychrel196.step 1002004003009699159949359 = 10541503522978702163951360 := by
  exact (FoldedDecimal.step_eq_word_value 1002004003009699159949359 digitsX0 qX0 25
    canX0 (fun _ _ => rfl)).trans (by decide)

private theorem stepW0 : Lychrel196.step 10541503522978702163951360 = 16857439643766624694465861 := by
  exact (FoldedDecimal.step_eq_word_value 10541503522978702163951360 digitsW0 qW0 26
    canW0 (fun _ _ => rfl)).trans (by decide)

private theorem stepV : Lychrel196.step 16857439643766624694465861 = 33713889286433359387941722 := by
  exact (FoldedDecimal.step_eq_word_value 16857439643766624694465861 digitsV qV 26
    canV (fun _ _ => rfl)).trans (by decide)

private theorem stepS : Lychrel196.step 33713889286433359387941722 = 56428867681766827686773455 := by
  exact (FoldedDecimal.step_eq_word_value 33713889286433359387941722 digitsS qS 26
    canS (fun _ _ => rfl)).trans (by decide)

private theorem stepM : Lychrel196.step 56428867681766827686773455 = 111866636354633546363655920 := by
  exact (FoldedDecimal.step_eq_word_value 56428867681766827686773455 digitsM qM 26
    canM (fun _ _ => rfl)).trans (by decide)

private theorem stepK : Lychrel196.step 111866636354633546363655920 = 141422999999970000000324031 := by
  exact (FoldedDecimal.step_eq_word_value 111866636354633546363655920 digitsK qK 27
    canK (fun _ _ => rfl)).trans (by decide)

private theorem stepJ : Lychrel196.step 141422999999970000000324031 = 271846000000049999999548172 := by
  exact (FoldedDecimal.step_eq_word_value 141422999999970000000324031 digitsJ qJ 27
    canJ (fun _ _ => rfl)).trans (by decide)

private theorem stepC : Lychrel196.step 271846000000049999999548172 = 543691999999990000000196344 := by
  exact (FoldedDecimal.step_eq_word_value 271846000000049999999548172 digitsC qC 27
    canC (fun _ _ => rfl)).trans (by decide)

private theorem stepB : Lychrel196.step 543691999999990000000196344 = 987383000000089999999392689 := by
  exact (FoldedDecimal.step_eq_word_value 543691999999990000000196344 digitsB qB 27
    canB (fun _ _ => rfl)).trans (by decide)

private theorem stepF : Lychrel196.step 987383000000089999999392689 = 1973677000000069999999776478 := by
  exact (FoldedDecimal.step_eq_word_value 987383000000089999999392689 digitsF qF 27
    canF (fun _ _ => rfl)).trans (by decide)

private theorem stepA : Lychrel196.step 1973677000000069999999776478 = 10720456999999670000007540269 := by
  exact (FoldedDecimal.step_eq_word_value 1973677000000069999999776478 digitsA qA 28
    canA (fun _ _ => rfl)).trans (by decide)

private theorem stepE : Lychrel196.step 10720456999999670000007540269 = 106925027000007369999972942970 := by
  exact (FoldedDecimal.step_eq_word_value 10720456999999670000007540269 digitsE qE 29
    canE (fun _ _ => rfl)).trans (by decide)

private theorem stepX1 : Lychrel196.step 1030004003009699159942959 = 10622503522978702163943260 := by
  exact (FoldedDecimal.step_eq_word_value 1030004003009699159942959 digitsX1 qX1 25
    canX1 (fun _ _ => rfl)).trans (by decide)

private theorem stepW1 : Lychrel196.step 10622503522978702163943260 = 16857439643766624694465861 := by
  exact (FoldedDecimal.step_eq_word_value 10622503522978702163943260 digitsW1 qW1 26
    canW1 (fun _ _ => rfl)).trans (by decide)

private theorem orbit0_0 : orbit 1002004003009699159949359 0 = 1002004003009699159949359 := by
  rfl

private theorem orbit0_1 : orbit 1002004003009699159949359 1 = 10541503522978702163951360 := by
  change Lychrel196.step (orbit 1002004003009699159949359 0) = 10541503522978702163951360
  exact (congrArg Lychrel196.step orbit0_0).trans stepX0

private theorem orbit0_2 : orbit 1002004003009699159949359 2 = 16857439643766624694465861 := by
  change Lychrel196.step (orbit 1002004003009699159949359 1) = 16857439643766624694465861
  exact (congrArg Lychrel196.step orbit0_1).trans stepW0

private theorem orbit0_3 : orbit 1002004003009699159949359 3 = 33713889286433359387941722 := by
  change Lychrel196.step (orbit 1002004003009699159949359 2) = 33713889286433359387941722
  exact (congrArg Lychrel196.step orbit0_2).trans stepV

private theorem orbit0_4 : orbit 1002004003009699159949359 4 = 56428867681766827686773455 := by
  change Lychrel196.step (orbit 1002004003009699159949359 3) = 56428867681766827686773455
  exact (congrArg Lychrel196.step orbit0_3).trans stepS

private theorem orbit0_5 : orbit 1002004003009699159949359 5 = 111866636354633546363655920 := by
  change Lychrel196.step (orbit 1002004003009699159949359 4) = 111866636354633546363655920
  exact (congrArg Lychrel196.step orbit0_4).trans stepM

private theorem orbit0_6 : orbit 1002004003009699159949359 6 = 141422999999970000000324031 := by
  change Lychrel196.step (orbit 1002004003009699159949359 5) = 141422999999970000000324031
  exact (congrArg Lychrel196.step orbit0_5).trans stepK

private theorem orbit0_7 : orbit 1002004003009699159949359 7 = 271846000000049999999548172 := by
  change Lychrel196.step (orbit 1002004003009699159949359 6) = 271846000000049999999548172
  exact (congrArg Lychrel196.step orbit0_6).trans stepJ

private theorem orbit0_8 : orbit 1002004003009699159949359 8 = 543691999999990000000196344 := by
  change Lychrel196.step (orbit 1002004003009699159949359 7) = 543691999999990000000196344
  exact (congrArg Lychrel196.step orbit0_7).trans stepC

private theorem orbit0_9 : orbit 1002004003009699159949359 9 = 987383000000089999999392689 := by
  change Lychrel196.step (orbit 1002004003009699159949359 8) = 987383000000089999999392689
  exact (congrArg Lychrel196.step orbit0_8).trans stepB

private theorem orbit0_10 : orbit 1002004003009699159949359 10 = 1973677000000069999999776478 := by
  change Lychrel196.step (orbit 1002004003009699159949359 9) = 1973677000000069999999776478
  exact (congrArg Lychrel196.step orbit0_9).trans stepF

private theorem orbit0_11 : orbit 1002004003009699159949359 11 = 10720456999999670000007540269 := by
  change Lychrel196.step (orbit 1002004003009699159949359 10) = 10720456999999670000007540269
  exact (congrArg Lychrel196.step orbit0_10).trans stepA

private theorem orbit0_12 : orbit 1002004003009699159949359 12 = 106925027000007369999972942970 := by
  change Lychrel196.step (orbit 1002004003009699159949359 11) = 106925027000007369999972942970
  exact (congrArg Lychrel196.step orbit0_11).trans stepE

private theorem orbit1_0 : orbit 1030004003009699159942959 0 = 1030004003009699159942959 := by
  rfl

private theorem orbit1_1 : orbit 1030004003009699159942959 1 = 10622503522978702163943260 := by
  change Lychrel196.step (orbit 1030004003009699159942959 0) = 10622503522978702163943260
  exact (congrArg Lychrel196.step orbit1_0).trans stepX1

private theorem orbit1_2 : orbit 1030004003009699159942959 2 = 16857439643766624694465861 := by
  change Lychrel196.step (orbit 1030004003009699159942959 1) = 16857439643766624694465861
  exact (congrArg Lychrel196.step orbit1_1).trans stepW1

private theorem orbit1_3 : orbit 1030004003009699159942959 3 = 33713889286433359387941722 := by
  change Lychrel196.step (orbit 1030004003009699159942959 2) = 33713889286433359387941722
  exact (congrArg Lychrel196.step orbit1_2).trans stepV

private theorem orbit1_4 : orbit 1030004003009699159942959 4 = 56428867681766827686773455 := by
  change Lychrel196.step (orbit 1030004003009699159942959 3) = 56428867681766827686773455
  exact (congrArg Lychrel196.step orbit1_3).trans stepS

private theorem orbit1_5 : orbit 1030004003009699159942959 5 = 111866636354633546363655920 := by
  change Lychrel196.step (orbit 1030004003009699159942959 4) = 111866636354633546363655920
  exact (congrArg Lychrel196.step orbit1_4).trans stepM

private theorem orbit1_6 : orbit 1030004003009699159942959 6 = 141422999999970000000324031 := by
  change Lychrel196.step (orbit 1030004003009699159942959 5) = 141422999999970000000324031
  exact (congrArg Lychrel196.step orbit1_5).trans stepK

private theorem orbit1_7 : orbit 1030004003009699159942959 7 = 271846000000049999999548172 := by
  change Lychrel196.step (orbit 1030004003009699159942959 6) = 271846000000049999999548172
  exact (congrArg Lychrel196.step orbit1_6).trans stepJ

private theorem orbit1_8 : orbit 1030004003009699159942959 8 = 543691999999990000000196344 := by
  change Lychrel196.step (orbit 1030004003009699159942959 7) = 543691999999990000000196344
  exact (congrArg Lychrel196.step orbit1_7).trans stepC

private theorem orbit1_9 : orbit 1030004003009699159942959 9 = 987383000000089999999392689 := by
  change Lychrel196.step (orbit 1030004003009699159942959 8) = 987383000000089999999392689
  exact (congrArg Lychrel196.step orbit1_8).trans stepB

private theorem orbit1_10 : orbit 1030004003009699159942959 10 = 1973677000000069999999776478 := by
  change Lychrel196.step (orbit 1030004003009699159942959 9) = 1973677000000069999999776478
  exact (congrArg Lychrel196.step orbit1_9).trans stepF

private theorem orbit1_11 : orbit 1030004003009699159942959 11 = 10720456999999670000007540269 := by
  change Lychrel196.step (orbit 1030004003009699159942959 10) = 10720456999999670000007540269
  exact (congrArg Lychrel196.step orbit1_10).trans stepA

private theorem orbit1_12 : orbit 1030004003009699159942959 12 = 106925027000007369999972942970 := by
  change Lychrel196.step (orbit 1030004003009699159942959 11) = 106925027000007369999972942970
  exact (congrArg Lychrel196.step orbit1_11).trans stepE

theorem two_positive_twelve_step_histories :
    0 < 1002004003009699159949359 ∧ 0 < 1030004003009699159942959 ∧
    1002004003009699159949359 ≠ 1030004003009699159942959 ∧
    1002004003009699159949359 ≠ 196 ∧ 1030004003009699159942959 ≠ 196 ∧
    (orbit 1002004003009699159949359 0 = 1002004003009699159949359 ∧
      orbit 1002004003009699159949359 1 = 10541503522978702163951360 ∧
      orbit 1002004003009699159949359 2 = 16857439643766624694465861 ∧
      orbit 1002004003009699159949359 3 = 33713889286433359387941722 ∧
      orbit 1002004003009699159949359 4 = 56428867681766827686773455 ∧
      orbit 1002004003009699159949359 5 = 111866636354633546363655920 ∧
      orbit 1002004003009699159949359 6 = 141422999999970000000324031 ∧
      orbit 1002004003009699159949359 7 = 271846000000049999999548172 ∧
      orbit 1002004003009699159949359 8 = 543691999999990000000196344 ∧
      orbit 1002004003009699159949359 9 = 987383000000089999999392689 ∧
      orbit 1002004003009699159949359 10 = 1973677000000069999999776478 ∧
      orbit 1002004003009699159949359 11 = 10720456999999670000007540269 ∧
      orbit 1002004003009699159949359 12 = 106925027000007369999972942970) ∧
    (orbit 1030004003009699159942959 0 = 1030004003009699159942959 ∧
      orbit 1030004003009699159942959 1 = 10622503522978702163943260 ∧
      orbit 1030004003009699159942959 2 = 16857439643766624694465861 ∧
      orbit 1030004003009699159942959 3 = 33713889286433359387941722 ∧
      orbit 1030004003009699159942959 4 = 56428867681766827686773455 ∧
      orbit 1030004003009699159942959 5 = 111866636354633546363655920 ∧
      orbit 1030004003009699159942959 6 = 141422999999970000000324031 ∧
      orbit 1030004003009699159942959 7 = 271846000000049999999548172 ∧
      orbit 1030004003009699159942959 8 = 543691999999990000000196344 ∧
      orbit 1030004003009699159942959 9 = 987383000000089999999392689 ∧
      orbit 1030004003009699159942959 10 = 1973677000000069999999776478 ∧
      orbit 1030004003009699159942959 11 = 10720456999999670000007540269 ∧
      orbit 1030004003009699159942959 12 = 106925027000007369999972942970) ∧
    orbit 1002004003009699159949359 2 = orbit 1030004003009699159942959 2 ∧
    orbit 1002004003009699159949359 12 = orbit 1030004003009699159942959 12 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨orbit0_0, orbit0_1, orbit0_2, orbit0_3, orbit0_4, orbit0_5, orbit0_6, orbit0_7, orbit0_8, orbit0_9, orbit0_10, orbit0_11, orbit0_12⟩,
    ⟨orbit1_0, orbit1_1, orbit1_2, orbit1_3, orbit1_4, orbit1_5, orbit1_6, orbit1_7, orbit1_8, orbit1_9, orbit1_10, orbit1_11, orbit1_12⟩,
    orbit0_2.trans orbit1_2.symm, orbit0_12.trans orbit1_12.symm⟩

theorem complete_thirteen_row_realization :
    (Canonical 1002004003009699159949359 digitsX0 25 ∧
    Admissible 25 qX0 ∧
    (List.range 25).map qX0 = [10,5,3,11,4,9,13,5,1,12,9,6,18,6,9,12,1,5,13,9,4,11,3,5,10] ∧
    (List.range 26).map (carry qX0) = [0,1,0,0,1,0,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,1,0,0,1] ∧
    (List.range 26).map (fun i => backCarry qX0 25 i) = [1,0,0,1,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,1,0,0,1,0]) ∧
    (Canonical 10541503522978702163951360 digitsW0 26 ∧
    Admissible 26 qW0 ∧
    (List.range 26).map qW0 = [1,6,8,5,6,14,3,9,6,4,2,16,15,15,16,2,4,6,9,3,14,6,5,8,6,1] ∧
    (List.range 27).map (carry qW0) = [0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 27).map (fun i => backCarry qW0 26 i) = [0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,0]) ∧
    (Canonical 16857439643766624694465861 digitsV 26 ∧
    Admissible 26 qV ∧
    (List.range 26).map qV = [2,12,16,10,13,8,7,18,12,8,5,13,12,12,13,5,8,12,18,7,8,13,10,16,12,2] ∧
    (List.range 27).map (carry qV) = [0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0] ∧
    (List.range 27).map (fun i => backCarry qV 26 i) = [0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0]) ∧
    (Canonical 33713889286433359387941722 digitsS 26 ∧
    Admissible 26 qS ∧
    (List.range 26).map qS = [5,5,14,2,7,17,15,17,5,17,11,7,6,6,7,11,17,5,17,15,17,7,2,14,5,5] ∧
    (List.range 27).map (carry qS) = [0,0,0,1,0,0,1,1,1,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,0,0] ∧
    (List.range 27).map (fun i => backCarry qS 26 i) = [0,0,1,0,0,1,1,1,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,0,0,0]) ∧
    (Canonical 56428867681766827686773455 digitsM 26 ∧
    Admissible 26 qM ∧
    (List.range 26).map qM = [10,11,8,5,15,15,12,15,12,15,3,15,12,12,15,3,15,12,15,12,15,15,5,8,11,10] ∧
    (List.range 27).map (carry qM) = [0,1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1] ∧
    (List.range 27).map (fun i => backCarry qM 26 i) = [1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1,0]) ∧
    (Canonical 111866636354633546363655920 digitsK 27 ∧
    Admissible 27 qK ∧
    (List.range 27).map qK = [1,3,10,13,11,12,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,12,11,13,10,3,1] ∧
    (List.range 28).map (carry qK) = [0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,0,0] ∧
    (List.range 28).map (fun i => backCarry qK 27 i) = [0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0]) ∧
    (Canonical 141422999999970000000324031 digitsJ 27 ∧
    Admissible 27 qJ ∧
    (List.range 27).map qJ = [2,7,1,8,4,5,9,9,9,9,9,9,9,14,9,9,9,9,9,9,9,5,4,8,1,7,2] ∧
    (List.range 28).map (carry qJ) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0] ∧
    (List.range 28).map (fun i => backCarry qJ 27 i) = [0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) ∧
    (Canonical 271846000000049999999548172 digitsC 27 ∧
    Admissible 27 qC ∧
    (List.range 27).map qC = [4,14,2,16,8,11,9,9,9,9,9,9,9,8,9,9,9,9,9,9,9,11,8,16,2,14,4] ∧
    (List.range 28).map (carry qC) = [0,0,1,0,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,0,1,0] ∧
    (List.range 28).map (fun i => backCarry qC 27 i) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,0,0]) ∧
    (Canonical 543691999999990000000196344 digitsB 27 ∧
    Admissible 27 qB ∧
    (List.range 27).map qB = [9,8,6,12,18,2,9,9,9,9,9,9,9,18,9,9,9,9,9,9,9,2,18,12,6,8,9] ∧
    (List.range 28).map (carry qB) = [0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,0,0] ∧
    (List.range 28).map (fun i => backCarry qB 27 i) = [0,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0]) ∧
    (Canonical 987383000000089999999392689 digitsF 27 ∧
    Admissible 27 qF ∧
    (List.range 27).map qF = [18,16,13,5,17,6,9,9,9,9,9,9,9,16,9,9,9,9,9,9,9,6,17,5,13,16,18] ∧
    (List.range 28).map (carry qF) = [0,1,1,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,1,1] ∧
    (List.range 28).map (fun i => backCarry qF 27 i) = [1,1,1,0,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,1,1,0]) ∧
    (Canonical 1973677000000069999999776478 digitsA 28 ∧
    Admissible 28 qA ∧
    (List.range 28).map qA = [9,16,11,9,13,14,16,9,9,9,9,9,9,6,6,9,9,9,9,9,9,16,14,13,9,11,16,9] ∧
    (List.range 29).map (carry qA) = [0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1] ∧
    (List.range 29).map (fun i => backCarry qA 28 i) = [1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0]) ∧
    (Canonical 10720456999999670000007540269 digitsE 29 ∧
    Admissible 29 qE ∧
    (List.range 29).map qE = [10,6,9,2,4,9,12,6,9,9,9,9,9,16,12,16,9,9,9,9,9,6,12,9,4,2,9,6,10] ∧
    (List.range 30).map (carry qE) = [0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,0,0,0,1] ∧
    (List.range 30).map (fun i => backCarry qE 29 i) = [1,0,0,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0]) ∧
    (Canonical 106925027000007369999972942970 digitsD 30 ∧
    Admissible 30 qD ∧
    (List.range 30).map qD = [1,7,15,11,6,14,2,9,16,9,9,9,9,6,10,10,6,9,9,9,9,16,9,2,14,6,11,15,7,1] ∧
    (List.range 31).map (carry qD) = [0,0,0,1,1,0,1,0,0,1,1,1,1,1,0,1,1,0,0,0,0,0,1,1,0,1,0,1,1,0,0] ∧
    (List.range 31).map (fun i => backCarry qD 30 i) = [0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,1,0,1,1,1,1,1,0,0,1,0,1,1,0,0,0]) ∧
    (Canonical 1030004003009699159942959 digitsX1 25 ∧
    Admissible 25 qX1 ∧
    (List.range 25).map qX1 = [10,5,12,2,4,9,13,5,1,12,9,6,18,6,9,12,1,5,13,9,4,2,12,5,10] ∧
    (List.range 26).map (carry qX1) = [0,1,0,1,0,0,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,0,1,0,1] ∧
    (List.range 26).map (fun i => backCarry qX1 25 i) = [1,0,1,0,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,0,1,0,1,0]) ∧
    (Canonical 10622503522978702163943260 digitsW1 26 ∧
    Admissible 26 qW1 ∧
    (List.range 26).map qW1 = [1,6,8,5,6,14,3,9,6,4,2,16,15,15,16,2,4,6,9,3,14,6,5,8,6,1] ∧
    (List.range 27).map (carry qW1) = [0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 27).map (fun i => backCarry qW1 26 i) = [0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,0]) := by
  exact ⟨rowX0, rowW0, rowV, rowS, rowM, rowK, rowJ, rowC, rowB, rowF, rowA, rowE, rowD, rowX1, rowW1⟩

theorem retained_group_three_center_first_exit :
    (List.range 6).map qX0 = [10,5,3,11,4,9] ∧
    (List.range 6).map qX1 = [10,5,12,2,4,9] ∧
    (List.range 6).map qW0 = [1,6,8,5,6,14] ∧
    (List.range 6).map qV = [2,12,16,10,13,8] ∧
    (List.range 6).map qS = [5,5,14,2,7,17] ∧
    (List.range 6).map qM = [10,11,8,5,15,15] ∧
    (List.range 7).map qK = [1,3,10,13,11,12,9] ∧
    (List.range 7).map qJ = [2,7,1,8,4,5,9] ∧
    (List.range 7).map qC = [4,14,2,16,8,11,9] ∧
    (List.range 7).map qB = [9,8,6,12,18,2,9] ∧
    (List.range 7).map qF = [18,16,13,5,17,6,9] ∧
    (List.range 12).map qD = [1,7,15,11,6,14,2,9,16,9,9,9] ∧
    [carry qX0 25,carry qW0 26,carry qV 26,carry qS 26,carry qM 26,carry qK 27,carry qJ 27,carry qC 27,carry qB 27,carry qF 27,carry qA 28,carry qE 29] = [1,0,0,0,1,0,0,0,0,1,1,1] ∧
    carry qX1 25 = 1 ∧
    qM 6 = 12 ∧
    qM 7 = 15 ∧
    qF 5 = 6 ∧
    qK 5 = 12 ∧
    qD 5 = 14 ∧
    (∀ i, 7 ≤ i → i < 13 → qK i = 9) ∧
    qK 13 ≠ 9 ∧
    qK 13 = 6 ∧
    qJ 13 = 14 ∧
    qC 13 = 8 ∧
    qB 13 = 18 ∧
    qF 13 = 16 ∧
    2*13 = 26 ∧
    13 < 26-5 := by
  have hBefore : ∀ i, 7 ≤ i → i < 13 → qK i = 9 := by
    have hFinite : ∀ i : Fin 13, 7 ≤ i.val → qK i.val = 9 := by decide
    intro i hLow hHigh
    exact hFinite ⟨i, hHigh⟩ hLow
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hBefore, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms two_positive_twelve_step_histories
#print axioms complete_thirteen_row_realization
#print axioms retained_group_three_center_first_exit
end P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness
