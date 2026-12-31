import P196.UniformCapLeftTailDynamics.RootEightB581DLowSevenPhaseFortyFour
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenZeroOnePhysical

/-! The LOW phase46/48 continuation of the SAME original late record.
Both complete input records are retained. Every source and image carry is
defined from its own word. No original-arrival or source11 premise is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DLowSevenPhaseFortyFour
open B581Row107U9SevenFourthElevenZeroOnePhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DLowSevenOriginalFortySixFortyEight

private theorem drop_two_tail (X : List Nat) : X.drop 2=X.tail.tail := by
  cases X with
  | nil => rfl
  | cons x X =>
    cases X <;> rfl

private theorem split_two_before_terminal
    (x y k : Nat) (X R : List Nat) (hx : x≠k) (hy : y≠k)
    (h : x::y::R=X++[k]) :
    X=x::y::X.drop 2 ∧ R=X.drop 2++[k] := by
  cases X with
  | nil =>
    have hh : x=k := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) h
    exact False.elim (hx hh)
  | cons v X =>
    cases X with
    | nil =>
      have hh : y=k := by
        simpa only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] using
          congrArg (fun W : List Nat => W.tail.headD 0) h
      exact False.elim (hy hh)
    | cons w A =>
      change x::y::R=v::w::(A++[k]) at h
      have hFirst : x=v := congrArg (fun W : List Nat => W.headD 0) h
      have hSecond : y=w := congrArg (fun W : List Nat => W.tail.headD 0) h
      have hRest : R=A++[k] := congrArg (fun W : List Nat => W.tail.tail) h
      change v::w::A=x::y::A ∧ R=A++[k]
      constructor
      · rw [hFirst,hSecond]
      · exact hRest

structure LowSevenOriginalFortySixFortyEightData
    (Q : Nat → List Nat) (Z U T : List Nat) (a : Nat) : Prop where
  original : U9SevenFourthElevenZeroOneCutData Q
  low44 : LowSevenFortyFourData Z U T ((Q 43).drop 4) ((Q 45).drop 4) a
  following45_bounded : bounded (((Q 45).drop 4).drop 2)
  following47_bounded : bounded (((Q 47).drop 3).drop 2)
  following49_bounded : bounded (((Q 49).drop 3).drop 2)
  source43_port_bit : exitCarry (((Q 43).drop 4).drop 2).reverse 0≤1
  source45_port_bit : exitCarry (((Q 45).drop 4).drop 2).reverse 1≤1
  source47_port_bit : exitCarry (((Q 47).drop 3).drop 2).reverse 1≤1
  image46_port_bit : exitCarry (aligned (((Q 45).drop 4).drop 2) 0 1).reverse 1≤1
  image48_port_bit : exitCarry (aligned (((Q 47).drop 3).drop 2) 0 1).reverse 0≤1
  word45 : (Q 45).drop 4=
    9::(7+exitCarry (((Q 43).drop 4).drop 2).reverse 0)::((Q 45).drop 4).drop 2
  image46_word : aligned ((Q 45).drop 4) 1 1=
    9::(15+2*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      exitCarry (((Q 45).drop 4).drop 2).reverse 1)::
      aligned (((Q 45).drop 4).drop 2) 0 1
  image46_reverse : exitCarry (aligned ((Q 45).drop 4) 1 1).reverse 1=1
  phase46_map : paddedScan (aligned ((Q 45).drop 4) 1 1) 0 1
    (6+exitCarry (aligned ((Q 45).drop 4) 1 1).reverse 1) 4=(Q 47).drop 3
  word47 : (Q 47).drop 3=
    16::(5+2*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      exitCarry (((Q 45).drop 4).drop 2).reverse 1)::((Q 47).drop 3).drop 2
  phase46_residual : paddedScan (aligned (((Q 45).drop 4).drop 2) 0 1) 1 1
    (5+2*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      exitCarry (((Q 45).drop 4).drop 2).reverse 1+
      exitCarry (aligned (((Q 45).drop 4).drop 2) 0 1).reverse 1) 4=
      ((Q 47).drop 3).drop 2
  following47_state : Terminal16State ((((Q 47).drop 3).drop 2)++[13])
    (6+2*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      exitCarry (((Q 45).drop 4).drop 2).reverse 1)
  tail47_reverse : exitCarry ((Q 47).drop 3).tail.reverse 1=0
  image48_word : aligned ((Q 47).drop 3) 0 1=
    12::(11+4*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      2*exitCarry (((Q 45).drop 4).drop 2).reverse 1+
      exitCarry (((Q 47).drop 3).drop 2).reverse 1)::
      aligned (((Q 47).drop 3).drop 2) 0 1
  image48_reverse : exitCarry (aligned ((Q 47).drop 3) 0 1).reverse 0=1
  phase48_map : paddedScan (aligned ((Q 47).drop 3) 0 1) 1 0
    (8+exitCarry (aligned ((Q 47).drop 3) 0 1).reverse 0) 2=(Q 49).drop 3++[4]
  word49 : (Q 49).drop 3=
    12::(5+4*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      2*exitCarry (((Q 45).drop 4).drop 2).reverse 1+
      exitCarry (((Q 47).drop 3).drop 2).reverse 1)::((Q 49).drop 3).drop 2
  phase48_residual : paddedScan (aligned (((Q 47).drop 3).drop 2) 0 1) 1 0
    (1+4*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      2*exitCarry (((Q 45).drop 4).drop 2).reverse 1+
      exitCarry (((Q 47).drop 3).drop 2).reverse 1+
      exitCarry (aligned (((Q 47).drop 3).drop 2) 0 1).reverse 0) 2=
      ((Q 49).drop 3).drop 2++[4]
  following49_state : Terminal16State ((((Q 49).drop 3).drop 2)++[4,10])
    (2+4*exitCarry (((Q 43).drop 4).drop 2).reverse 0+
      2*exitCarry (((Q 45).drop 4).drop 2).reverse 1+
      exitCarry (((Q 47).drop 3).drop 2).reverse 1)
  source43_one_following49_nonempty :
    exitCarry (((Q 43).drop 4).drop 2).reverse 0=1 →
      ((Q 49).drop 3).drop 2≠[]

/-- Complete LOW continuation through the original phase46 and phase48 maps.
The two entire hypotheses are retained, and no independent carry is identified
with another. Literal padded suffixes remain in both residual states. -/
theorem low_seven_original_phase46_phase48_complete
    (Q : Nat → List Nat) (Z U T : List Nat) (a : Nat)
    (hLate : U9SevenFourthElevenZeroOneCutData Q)
    (hLow : LowSevenFortyFourData Z U T ((Q 43).drop 4) ((Q 45).drop 4) a) :
    LowSevenOriginalFortySixFortyEightData Q Z U T a := by
  let S := (Q 43).drop 4
  let L := (Q 45).drop 4
  let Y := L.drop 2
  let M := (Q 47).drop 3
  let A := M.drop 2
  let N := (Q 49).drop 3
  let B := N.drop 2
  let e := exitCarry (S.drop 2).reverse 0
  let y := exitCarry Y.reverse 1
  let b := exitCarry A.reverse 1
  let I := aligned Y 0 1
  let J := aligned A 0 1
  let q46 := exitCarry I.reverse 1
  let q48 := exitCarry J.reverse 0
  have he : e≤1 := by
    simpa only [e,S,drop_two_tail] using hLow.source_port_bit
  have hY : bounded Y := by
    intro n hn
    have ht : n∈L.tail.tail := by simpa only [Y,drop_two_tail] using hn
    exact hLate.source45_bounded n
      (List.mem_of_mem_tail (List.mem_of_mem_tail ht))
  have hy : y≤1 := exit_bound Y.reverse 1 (by decide)
    (fun n hn => hY n (List.mem_reverse.mp hn))
  have hLWord : L=9::(7+e)::Y := by
    simpa only [L,Y,e,S,drop_two_tail] using hLow.word45
  have hLStart : L=9::L.tail := by
    simp only [hLWord,List.tail_cons]
  have hLTailWord : L.tail=(7+e)::Y := by
    simpa only [List.tail_cons] using congrArg List.tail hLWord
  have hLTailReverse : exitCarry L.tail.reverse 1=0 := hLow.tail45_reverse
  have h45LeftMod : (7+e+1)%10=8+e := by omega
  have h45RightMod : (7+e+y)%10=7+e+y := by omega
  have h45Div : (7+e+1)/10=0 := by omega
  have h46Cell : (8+e)+(7+e+y)=15+2*e+y := by omega
  have hImage46Tail : aligned L.tail 1 1=(15+2*e+y)::I := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 1) hLTailWord).trans
      (aligned_cons (7+e) Y 1 1)
    change aligned L.tail 1 1=
      ((7+e+1)%10+(7+e+y)%10)::aligned Y ((7+e+1)/10) 1 at hh
    simpa only [h45LeftMod,h45RightMod,h45Div,h46Cell] using hh
  have hImage46Start : aligned L 1 1=9::aligned L.tail 1 1 := by
    simpa only [hLTailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 1) hLStart).trans
        (aligned_cons 9 L.tail 1 1)
  have hImage46Word : aligned L 1 1=9::(15+2*e+y)::I :=
    hImage46Start.trans (congrArg (fun X : List Nat => 9::X) hImage46Tail)
  have hI : bounded I := by
    intro n hn
    apply hLate.image46_bounded n
    rw [hImage46Word]
    exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem (15+2*e+y) hn)
  have hq46 : q46≤1 := exit_bound I.reverse 1 (by decide)
    (fun n hn => hI n (List.mem_reverse.mp hn))
  have hImage46TailReverse : exitCarry (aligned L.tail 1 1).reverse 1=1 := by
    have hh : (15+2*e+y+q46)/10=1 := by omega
    simpa only [hImage46Tail,List.reverse_cons,exit_append,exitCarry,q46] using hh
  have hImage46Reverse : exitCarry (aligned L 1 1).reverse 1=1 := by
    simp only [hImage46Start,List.reverse_cons,exit_append,exitCarry,
      hImage46TailReverse,Nat.reduceAdd,Nat.reduceDiv]
  have hFull46 : paddedScan (aligned L 1 1) 0 1
      (6+exitCarry (aligned L 1 1).reverse 1) 4=M := hLate.phase46_map
  have hFirst46 :
      16::paddedScan (aligned L.tail 1 1) 0 1 0 4=M := by
    have hh := hFull46
    rw [hImage46Reverse,hImage46Start,padded_scan_cons] at hh
    simpa only [hImage46TailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have h46Mod : (15+2*e+y)%10=5+2*e+y := by omega
  have h46Div : (15+2*e+y)/10=1 := by omega
  have h46Pad : (15+2*e+y+q46)%10=5+2*e+y+q46 := by omega
  have hSecond46 :
      16::(5+2*e+y)::paddedScan I 1 1 (5+2*e+y+q46) 4=M := by
    have hh := hFirst46
    rw [hImage46Tail,padded_scan_cons] at hh
    change 16::((15+2*e+y)%10+0)::
      paddedScan I ((15+2*e+y)/10) 1 ((15+2*e+y+q46)%10) 4=M at hh
    simpa only [Nat.add_zero,h46Mod,h46Div,h46Pad] using hh
  have hResidual46 : paddedScan I 1 1 (5+2*e+y+q46) 4=A := by
    simpa only [A,drop_two_tail,List.tail_cons] using
      congrArg (fun X : List Nat => X.drop 2) hSecond46
  have hMWord : M=16::(5+2*e+y)::A := by
    have hh := hSecond46
    rw [hResidual46] at hh
    exact hh.symm
  have hA : bounded A := by
    intro n hn
    have ht : n∈M.tail.tail := by simpa only [A,drop_two_tail] using hn
    exact hLate.source47_bounded n
      (List.mem_of_mem_tail (List.mem_of_mem_tail ht))
  have hb : b≤1 := exit_bound A.reverse 1 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hStateA : Terminal16State (A++[13]) (6+2*e+y) := by
    have hh := padded_terminal16_state I A 1 1 (5+2*e+y+q46) 4 (6+2*e+y)
      hI (by decide) (by decide) (by decide)
      (by change 5+2*e+y+q46+1=6+2*e+y+q46; omega) hResidual46.symm
    simpa only [Nat.reduceAdd] using hh
  have hMStart : M=16::M.tail := by
    simp only [hMWord,List.tail_cons]
  have hMTailWord : M.tail=(5+2*e+y)::A := by
    simpa only [List.tail_cons] using congrArg List.tail hMWord
  have hMTailReverse : exitCarry M.tail.reverse 1=0 := by
    have hh : (5+2*e+y+b)/10=0 := by omega
    simpa only [hMTailWord,List.reverse_cons,exit_append,exitCarry,b] using hh
  have h47LeftMod : (5+2*e+y+1)%10=6+2*e+y := by omega
  have h47RightMod : (5+2*e+y+b)%10=5+2*e+y+b := by omega
  have h47Div : (5+2*e+y+1)/10=0 := by omega
  have h48Cell : (6+2*e+y)+(5+2*e+y+b)=11+4*e+2*y+b := by omega
  have hImage48Tail : aligned M.tail 1 1=(11+4*e+2*y+b)::J := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 1) hMTailWord).trans
      (aligned_cons (5+2*e+y) A 1 1)
    change aligned M.tail 1 1=
      ((5+2*e+y+1)%10+(5+2*e+y+b)%10)::aligned A ((5+2*e+y+1)/10) 1 at hh
    simpa only [h47LeftMod,h47RightMod,h47Div,h48Cell] using hh
  have hImage48Start : aligned M 0 1=12::aligned M.tail 1 1 := by
    simpa only [hMTailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 0 1) hMStart).trans
        (aligned_cons 16 M.tail 0 1)
  have hImage48Word : aligned M 0 1=12::(11+4*e+2*y+b)::J :=
    hImage48Start.trans (congrArg (fun X : List Nat => 12::X) hImage48Tail)
  have hImage48Bound : bounded (aligned M 0 1) := by
    simpa only [hLate.image48] using hLate.image48_bounded
  have hJ : bounded J := by
    intro n hn
    apply hImage48Bound n
    rw [hImage48Word]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem (11+4*e+2*y+b) hn)
  have hq48 : q48≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hImage48TailReverse : exitCarry (aligned M.tail 1 1).reverse 0=1 := by
    have hh : (11+4*e+2*y+b+q48)/10=1 := by omega
    simpa only [hImage48Tail,List.reverse_cons,exit_append,exitCarry,q48] using hh
  have hImage48Reverse : exitCarry (aligned M 0 1).reverse 0=1 := by
    simp only [hImage48Start,List.reverse_cons,exit_append,exitCarry,
      hImage48TailReverse,Nat.reduceAdd,Nat.reduceDiv]
  have hFull48 : paddedScan (aligned M 0 1) 1 0
      (8+exitCarry (aligned M 0 1).reverse 0) 2=N++[4] := by
    simpa only [hLate.image48] using hLate.phase48_map
  have hFirst48 :
      12::paddedScan (aligned M.tail 1 1) 1 0 3 2=N++[4] := by
    have hh := hFull48
    rw [hImage48Reverse,hImage48Start,padded_scan_cons] at hh
    simpa only [hImage48TailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have h48Mod : (11+4*e+2*y+b+1)%10=2+4*e+2*y+b := by omega
  have h48Div : (11+4*e+2*y+b+1)/10=1 := by omega
  have h48Pad : (11+4*e+2*y+b+q48)%10=1+4*e+2*y+b+q48 := by omega
  have h49Cell : (2+4*e+2*y+b)+3=5+4*e+2*y+b := by omega
  have hSecond48 :
      12::(5+4*e+2*y+b)::paddedScan J 1 0 (1+4*e+2*y+b+q48) 2=N++[4] := by
    have hh := hFirst48
    rw [hImage48Tail,padded_scan_cons] at hh
    change 12::((11+4*e+2*y+b+1)%10+3)::
      paddedScan J ((11+4*e+2*y+b+1)/10) 0 ((11+4*e+2*y+b+q48)%10) 2=N++[4] at hh
    simpa only [h48Mod,h48Div,h48Pad,h49Cell] using hh
  obtain ⟨hNWord,hResidual48⟩ :=
    split_two_before_terminal 12 (5+4*e+2*y+b) 4 N
      (paddedScan J 1 0 (1+4*e+2*y+b+q48) 2) (by decide) (by omega) hSecond48
  have hB : bounded B := by
    intro n hn
    have ht : n∈N.tail.tail := by simpa only [B,drop_two_tail] using hn
    exact hLate.target49_bounded n
      (List.mem_of_mem_tail (List.mem_of_mem_tail ht))
  have hStateB : Terminal16State (B++[4,10]) (2+4*e+2*y+b) := by
    have hh := padded_terminal16_state J (B++[4]) 1 0
      (1+4*e+2*y+b+q48) 2 (2+4*e+2*y+b) hJ
      (by decide) (by decide) (by decide)
      (by change 1+4*e+2*y+b+q48+1=2+4*e+2*y+b+q48; omega) hResidual48.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hBNonempty : e=1 → B≠[] := by
    intro heOne hNil
    have hh := (terminal16_head_bounds (B++[4,10]) (2+4*e+2*y+b) hStateB).1
    simp only [hNil,List.nil_append,List.cons_append,List.headD_cons] at hh
    omega
  exact
    { original := hLate
      low44 := hLow
      following45_bounded := hY
      following47_bounded := hA
      following49_bounded := hB
      source43_port_bit := he
      source45_port_bit := hy
      source47_port_bit := hb
      image46_port_bit := hq46
      image48_port_bit := hq48
      word45 := hLWord
      image46_word := hImage46Word
      image46_reverse := hImage46Reverse
      phase46_map := hFull46
      word47 := hMWord
      phase46_residual := hResidual46
      following47_state := hStateA
      tail47_reverse := hMTailReverse
      image48_word := hImage48Word
      image48_reverse := hImage48Reverse
      phase48_map := hFull48
      word49 := hNWord
      phase48_residual := hResidual48
      following49_state := hStateB
      source43_one_following49_nonempty := hBNonempty }

#print axioms low_seven_original_phase46_phase48_complete
end B581DLowSevenOriginalFortySixFortyEight
end UniformCapLeftTailDynamics
