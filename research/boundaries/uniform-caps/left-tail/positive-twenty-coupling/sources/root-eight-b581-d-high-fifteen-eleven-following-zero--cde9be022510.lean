import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenPhaseFortySixFortyEightCut

/-! A coupled following-port restriction for the zero high14 branch.
The literal phase47 state1, actual reverse inlet1 value1, and SAME complete
phase48 map force the phase49 following reverse inlet0 value0.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581DHighFourteenPhaseFortySixFortyEightCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFifteenElevenFollowingZero

private theorem state_one_scalar
    (a t u : Nat) (ha : a≤11) (ht : t≤1) (hu : u≤1)
    (hCarry : (a+t)/10=1) :
    9≤a ∧ (a+1)%10+(a+t)%10≤4 ∧
      ((a+1)%10+(a+t)%10+u)/10=0 ∧
      ((a+1)%10+(a+t)%10)%10=(a+1)%10+(a+t)%10 := by
  have hLower : 9≤a := by omega
  have hFirst : (a+1)%10≤2 := by omega
  have hSecond : (a+t)%10≤2 := by omega
  refine ⟨hLower,?_,?_,?_⟩ <;> omega

structure PositiveFollowingZeroData (Q : Nat → List Nat) : Prop where
  earlier : FifteenElevenLateData Q
  following47_reverse : exitCarry ((Q 47).drop 3).tail.tail.reverse 1=1
  following47_lower : 9≤((Q 47).drop 3).tail.tail.headD 0
  following47_upper : ((Q 47).drop 3).tail.tail.headD 0≤11
  following48_reverse :
    exitCarry (aligned ((Q 47).drop 3).tail.tail 1 1).reverse 0=0
  word49 : (Q 49).drop 3=11::4::((Q 49).drop 3).tail.tail
  following49_nonempty : ((Q 49).drop 3).tail.tail≠[]
  following49_lower : 2≤((Q 49).drop 3).tail.tail.headD 0
  following49_upper : ((Q 49).drop 3).tail.tail.headD 0≤6
  following49_reverse : exitCarry ((Q 49).drop 3).tail.tail.reverse 0=0
  following49_state :
    Terminal16State (((Q 49).drop 3).tail.tail++[4,10]) 2
  phase48_residual :
    paddedScan (aligned ((Q 47).drop 3).tail.tail 1 1) 0 0 2 2=
      ((Q 49).drop 3).tail.tail++[4]

theorem phase47_following_positive_forces_phase49_following_zero
    (Q : Nat → List Nat) (hData : FifteenElevenLateData Q)
    (hPositive : exitCarry ((Q 47).drop 3).tail.tail.reverse 1=1) :
    PositiveFollowingZeroData Q := by
  let K := ((Q 47).drop 3).tail.tail
  let H := ((Q 49).drop 3).tail.tail
  have hK : bounded K := fun n hn =>
    hData.earlier.source47_bounded n
      (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hH : bounded H := fun n hn =>
    hData.earlier.target49_bounded n
      (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hKOne : exitCarry K.reverse 1=1 := hPositive
  have hKNonempty : K≠[] := hData.following47_nonempty
  obtain ⟨a,A,hKWord⟩ := List.exists_cons_of_ne_nil hKNonempty
  have hA : bounded A := fun n hn =>
    hK n (by rw [hKWord]; exact List.mem_cons_of_mem a hn)
  let t := exitCarry A.reverse 1
  have ht : t≤1 := exit_bound A.reverse 1 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hCarry : (a+t)/10=1 := by
    have hh : exitCarry K.reverse 1=1 := hPositive
    rw [hKWord,List.reverse_cons,exit_append] at hh
    exact hh
  have hUpper : a≤11 := by
    have hState : Terminal16State (K++[13]) 1 := hData.following47_state
    have hh := (terminal16_head_bounds (K++[13]) 1 hState).2
    simpa only [hKWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let g := (a+1)%10+(a+t)%10
  let J := aligned A ((a+1)/10) 1
  have hImage : aligned K 1 1=g::J := by
    exact (congrArg (fun X : List Nat => aligned X 1 1) hKWord).trans
      (aligned_cons a A 1 1)
  have hWholeImage : bounded (aligned K 1 1) := by
    intro n hn
    exact hData.earlier.image48_bounded n (by
      rw [hData.image48]
      exact List.mem_cons_of_mem 11
        (List.mem_cons_of_mem (1+exitCarry K.reverse 1) hn))
  have hJ : bounded J := fun n hn =>
    hWholeImage n (by rw [hImage]; exact List.mem_cons_of_mem g hn)
  let u := exitCarry J.reverse 0
  have hu : u≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  obtain ⟨hLower,hGUpper,hGZero,hGRem⟩ :=
    state_one_scalar a t u hUpper ht hu hCarry
  have hGBound : g≤4 := hGUpper
  have hGMod : g%10=g := hGRem
  have hImageZero : exitCarry (aligned K 1 1).reverse 0=0 := by
    rw [hImage,List.reverse_cons,exit_append]
    exact hGZero
  have hMap : paddedScan (aligned K 1 1) 0 0 2 2=H++[4] := by
    have hh := hData.phase48_residual
    change paddedScan (aligned K 1 1) 0 0
      (1+exitCarry K.reverse 1+exitCarry (aligned K 1 1).reverse 0) 2=H++[4] at hh
    simpa only [hKOne,hImageZero,Nat.reduceAdd] using hh
  have hHNonempty : H≠[] := by
    intro hNil
    have hLength := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hLength
    rw [hNil,List.length_nil] at hLength
    have hKLength : K.length=0 := by omega
    exact hKNonempty (List.length_eq_zero_iff.mp hKLength)
  obtain ⟨x,B,hHWord⟩ := List.exists_cons_of_ne_nil hHNonempty
  have hHead : g+2=x := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap
    rw [hImage,padded_scan_cons,hHWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hGMod] using hh
  have hxLower : 2≤x := by omega
  have hxUpper : x≤6 := by omega
  have hB : bounded B := fun n hn =>
    hH n (by rw [hHWord]; exact List.mem_cons_of_mem x hn)
  have hBBit : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  have hTailZero : (x+exitCarry B.reverse 0)/10=0 := by omega
  have hReverse : exitCarry H.reverse 0=0 := by
    rw [hHWord,List.reverse_cons,exit_append]
    exact hTailZero
  have hWord49 : (Q 49).drop 3=11::4::H := by
    simpa only [hPositive,Nat.reduceAdd] using hData.word49
  have hState49 : Terminal16State (H++[4,10]) 2 := by
    simpa only [hPositive,Nat.reduceAdd] using hData.following49_state
  exact {
    earlier := hData
    following47_reverse := hPositive
    following47_lower := by
      change 9≤K.headD 0
      simpa only [hKWord,List.headD_cons] using hLower
    following47_upper := by
      change K.headD 0≤11
      simpa only [hKWord,List.headD_cons] using hUpper
    following48_reverse := hImageZero
    word49 := hWord49
    following49_nonempty := hHNonempty
    following49_lower := by
      change 2≤H.headD 0
      simpa only [hHWord,List.headD_cons] using hxLower
    following49_upper := by
      change H.headD 0≤6
      simpa only [hHWord,List.headD_cons] using hxUpper
    following49_reverse := hReverse
    following49_state := hState49
    phase48_residual := hMap }

end B581DHighFifteenElevenFollowingZero
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFifteenElevenFollowingZero.phase47_following_positive_forces_phase49_following_zero
