import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenZeroOnePhysical

/-! Exact phase46/48 continuations of the SAME original D cut.
The two phase45 prefixes are transported through the complete maps, including
the phase48 terminal [4] and the literal states [13] and [4,10].
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581Row107U9SevenFourthElevenZeroOnePhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFourteenPhaseFortySixFortyEightCut

private theorem ten_decimal (u : Nat) (hu : u≤1) :
    (10+u)/10=1 ∧ (10+u)%10=u := by
  constructor <;> omega

private theorem thirteen_decimal (u : Nat) (hu : u≤1) :
    (13+u)/10=1 ∧ (13+u)%10=3+u := by
  constructor <;> omega

private theorem small_decimal (x : Nat) (hx : x≤9) :
    x/10=0 ∧ x%10=x := by
  constructor <;> omega

private theorem two_cells_before_terminal
    (X G : List Nat) (a b i j p t z : Nat)
    (h : a::b::paddedScan G i j p t=X++[z]) :
    X=a::b::X.tail.tail ∧
      paddedScan G i j p t=X.tail.tail++[z] := by
  have hLength := congrArg List.length h
  simp only [List.length_cons,List.length_append,List.length_nil,
    padded_scan_length] at hLength
  have hTwo : 2≤X.length := by omega
  cases X with
  | nil =>
      simp only [List.length_nil] at hTwo
      omega
  | cons x X =>
      cases X with
      | nil =>
          simp only [List.length_cons,List.length_nil] at hTwo
          omega
      | cons y Y =>
          simp only [List.cons_append] at h
          have hFirstHead := List.head_eq_of_cons_eq h
          have hFirstTail := List.tail_eq_of_cons_eq h
          have hSecondHead := List.head_eq_of_cons_eq hFirstTail
          have hSecondTail := List.tail_eq_of_cons_eq hFirstTail
          constructor
          · simp only [List.tail_cons,hFirstHead,hSecondHead]
          · simpa only [List.tail_cons] using hSecondTail

private theorem padded_target_nonempty
    (G X : List Nat) (i j p t : Nat)
    (h : paddedScan G i j p t=X) : X≠[] := by
  intro hNil
  have hLength := congrArg List.length h
  rw [hNil,List.length_nil,padded_scan_length] at hLength
  omega

structure FifteenElevenLateData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenFourthElevenZeroOneCutData Q
  word45 : (Q 45).drop 4=8::15::((Q 45).drop 4).tail.tail
  following45_reverse : exitCarry ((Q 45).drop 4).tail.tail.reverse 1=0
  image46 : aligned ((Q 45).drop 4) 1 1=
    18::10::aligned ((Q 45).drop 4).tail.tail 1 1
  image46_reverse : exitCarry (aligned ((Q 45).drop 4) 1 1).reverse 1=1
  word47 : (Q 47).drop 3=15::10::((Q 47).drop 3).tail.tail
  following47_nonempty : ((Q 47).drop 3).tail.tail≠[]
  following47_bit : exitCarry ((Q 47).drop 3).tail.tail.reverse 1≤1
  tail47_reverse : exitCarry ((Q 47).drop 3).tail.reverse 1=1
  phase46_residual :
    paddedScan (aligned ((Q 45).drop 4).tail.tail 1 1) 1 1
      (exitCarry (aligned ((Q 45).drop 4).tail.tail 1 1).reverse 1) 4=
        ((Q 47).drop 3).tail.tail
  following47_state :
    Terminal16State (((Q 47).drop 3).tail.tail++[13]) 1
  image48 : (Q 48).drop 3=
    11::(1+exitCarry ((Q 47).drop 3).tail.tail.reverse 1)::
      aligned ((Q 47).drop 3).tail.tail 1 1
  image48_reverse : exitCarry ((Q 48).drop 3).reverse 0=1
  word49 : (Q 49).drop 3=
    11::(3+exitCarry ((Q 47).drop 3).tail.tail.reverse 1)::
      ((Q 49).drop 3).tail.tail
  tail49_reverse : exitCarry ((Q 49).drop 3).tail.reverse 0=0
  phase48_residual :
    paddedScan (aligned ((Q 47).drop 3).tail.tail 1 1) 0 0
      (1+exitCarry ((Q 47).drop 3).tail.tail.reverse 1+
        exitCarry (aligned ((Q 47).drop 3).tail.tail 1 1).reverse 0) 2=
          ((Q 49).drop 3).tail.tail++[4]
  following49_state :
    Terminal16State (((Q 49).drop 3).tail.tail++[4,10])
      (1+exitCarry ((Q 47).drop 3).tail.tail.reverse 1)

structure SixteenTwelveLateData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenFourthElevenZeroOneCutData Q
  word45 : (Q 45).drop 4=9::6::((Q 45).drop 4).tail.tail
  following45_reverse : exitCarry ((Q 45).drop 4).tail.tail.reverse 1=0
  image46 : aligned ((Q 45).drop 4) 1 1=
    9::13::aligned ((Q 45).drop 4).tail.tail 0 1
  image46_reverse : exitCarry (aligned ((Q 45).drop 4) 1 1).reverse 1=1
  word47 : (Q 47).drop 3=16::3::((Q 47).drop 3).tail.tail
  following47_nonempty : ((Q 47).drop 3).tail.tail≠[]
  following47_bit : exitCarry ((Q 47).drop 3).tail.tail.reverse 1≤1
  tail47_reverse : exitCarry ((Q 47).drop 3).tail.reverse 1=0
  phase46_residual :
    paddedScan (aligned ((Q 45).drop 4).tail.tail 0 1) 1 1
      (3+exitCarry (aligned ((Q 45).drop 4).tail.tail 0 1).reverse 1) 4=
        ((Q 47).drop 3).tail.tail
  following47_state :
    Terminal16State (((Q 47).drop 3).tail.tail++[13]) 4
  image48 : (Q 48).drop 3=
    12::(7+exitCarry ((Q 47).drop 3).tail.tail.reverse 1)::
      aligned ((Q 47).drop 3).tail.tail 0 1
  image48_reverse : exitCarry ((Q 48).drop 3).reverse 0=1
  word49 : (Q 49).drop 3=
    12::(10+exitCarry ((Q 47).drop 3).tail.tail.reverse 1)::
      ((Q 49).drop 3).tail.tail
  tail49_reverse : exitCarry ((Q 49).drop 3).tail.reverse 0=1
  phase48_residual :
    paddedScan (aligned ((Q 47).drop 3).tail.tail 0 1) 0 0
      (7+exitCarry ((Q 47).drop 3).tail.tail.reverse 1+
        exitCarry (aligned ((Q 47).drop 3).tail.tail 0 1).reverse 0) 2=
          ((Q 49).drop 3).tail.tail++[4]
  following49_state :
    Terminal16State (((Q 49).drop 3).tail.tail++[4,10])
      (7+exitCarry ((Q 47).drop 3).tail.tail.reverse 1)

theorem phase45_eight_fifteen_complete_late
    (Q : Nat → List Nat) (hData : U9SevenFourthElevenZeroOneCutData Q)
    (hWord : (Q 45).drop 4=8::15::((Q 45).drop 4).tail.tail)
    (hFollowing : exitCarry ((Q 45).drop 4).tail.tail.reverse 1=0) :
    FifteenElevenLateData Q := by
  let L := (Q 45).drop 4
  let Y := L.tail.tail
  let M := (Q 47).drop 3
  let K := M.tail.tail
  let N := (Q 49).drop 3
  let H := N.tail.tail
  let J := aligned Y 1 1
  have hL : L=8::15::Y := hWord
  have hYZero : exitCarry Y.reverse 1=0 := hFollowing
  have hImage46 : aligned L 1 1=18::10::J := by
    simpa only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hYZero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      congrArg (fun A : List Nat => aligned A 1 1) hL
  have hJ : bounded J := fun n hn =>
    hData.image46_bounded n (by
      change n∈aligned L 1 1
      rw [hImage46]
      exact List.mem_cons_of_mem 18 (List.mem_cons_of_mem 10 hn))
  let j := exitCarry J.reverse 1
  have hj : j≤1 := exit_bound J.reverse 1 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  obtain ⟨hTenQ,hTenR⟩ := ten_decimal j hj
  have hImage46Reverse : exitCarry (aligned L 1 1).reverse 1=1 := by
    simp only [hImage46,List.reverse_cons,exit_append,exitCarry]
    change (18+(10+j)/10)/10=1
    simpa only [hTenQ] using (rfl : (18+1)/10=1)
  have hCons46 : 15::10::paddedScan J 1 1 j 4=M := by
    have hh := hData.phase46_map
    change paddedScan (aligned L 1 1) 0 1
      (6+exitCarry (aligned L 1 1).reverse 1) 4=M at hh
    rw [hImage46Reverse,hImage46,padded_scan_cons,padded_scan_cons] at hh
    simp only [List.reverse_cons,exit_append,exitCarry] at hh
    change (18%10+7)::((10+1)%10+(18+(10+j)/10)%10)::
      paddedScan J ((10+1)/10) 1 ((10+j)%10) 4=M at hh
    simpa only [hTenQ,hTenR,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have hMap46 : paddedScan J 1 1 j 4=K := by
    simpa only [List.tail_cons] using
      congrArg (fun A : List Nat => A.tail.tail) hCons46
  have hM : M=15::10::K :=
    hCons46.symm.trans (congrArg (fun A : List Nat => 15::10::A) hMap46)
  have hKNonempty : K≠[] := padded_target_nonempty J K 1 1 j 4 hMap46
  have hK : bounded K := fun n hn =>
    hData.source47_bounded n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let k := exitCarry K.reverse 1
  have hk : k≤1 := exit_bound K.reverse 1 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  obtain ⟨hKTenQ,hKTenR⟩ := ten_decimal k hk
  have hTail47 : exitCarry M.tail.reverse 1=1 := by
    simp only [hM,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
    change (10+k)/10=1
    exact hKTenQ
  have hImageM : aligned M 0 1=11::(1+k)::aligned K 1 1 := by
    have hh := congrArg (fun A : List Nat => aligned A 0 1) hM
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry] at hh
    change aligned M 0 1=(5+(15+(10+k)/10)%10)::(1+(10+k)%10)::
      aligned K 1 1 at hh
    simpa only [hKTenQ,hKTenR,Nat.reduceAdd,Nat.reduceMod] using hh
  have hImage48 : (Q 48).drop 3=11::(1+k)::aligned K 1 1 :=
    hData.image48.trans hImageM
  have hImageK : bounded (aligned K 1 1) := fun n hn =>
    hData.image48_bounded n (by
      rw [hImage48]
      exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem (1+k) hn))
  let w := exitCarry (aligned K 1 1).reverse 0
  have hw : w≤1 := exit_bound (aligned K 1 1).reverse 0 (by decide)
    (fun n hn => hImageK n (List.mem_reverse.mp hn))
  obtain ⟨hSmallQ,hSmallR⟩ := small_decimal (1+k+w) (by omega)
  obtain ⟨hForwardQ,hForwardR⟩ := small_decimal (2+k) (by omega)
  have hImage48Reverse : exitCarry ((Q 48).drop 3).reverse 0=1 := by
    simp only [hImage48,List.reverse_cons,exit_append,exitCarry]
    change (11+(1+k+w)/10)/10=1
    simpa only [hSmallQ] using (rfl : (11+0)/10=1)
  have hCons48 : 11::(3+k)::paddedScan (aligned K 1 1) 0 0
      (1+k+w) 2=N++[4] := by
    have hh := hData.phase48_map
    rw [hImage48Reverse,hImage48,padded_scan_cons,padded_scan_cons] at hh
    simp only [List.reverse_cons,exit_append,exitCarry] at hh
    change ((11+1)%10+9)::((1+k+1)%10+(11+(1+k+w)/10)%10)::
      paddedScan (aligned K 1 1) ((1+k+1)/10) 0
        ((1+k+w)%10) 2=N++[4] at hh
    have hAdd : 1+k+1=2+k := by omega
    have hHead : (2+k)+1=3+k := by omega
    simpa only [hAdd,hSmallQ,hSmallR,hForwardQ,hForwardR,hHead,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh
  obtain ⟨hN,hMap48⟩ := two_cells_before_terminal N (aligned K 1 1)
    11 (3+k) 0 0 (1+k+w) 2 4 hCons48
  have hH : bounded H := fun n hn =>
    hData.target49_bounded n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hHBit : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hTail49Scalar : (3+k+exitCarry H.reverse 0)/10=0 := by omega
  have hTail49 : exitCarry N.tail.reverse 0=0 := by
    simp only [hN,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
    change (3+k+exitCarry H.reverse 0)/10=0
    exact hTail49Scalar
  have hState47 : Terminal16State (K++[13]) 1 := by
    have hWhole : Terminal16State (15::10::(K++[13])) 6 := by
      have hh := hData.source47_state
      change Terminal16State (M++[13]) 6 at hh
      rw [hM] at hh
      simpa only [List.cons_append] using hh
    have hFirst : Terminal16State (10::(K++[13])) 9 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (10::(K++[13])) 6 15 hWhole (by decide) (by decide)
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (K++[13]) 9 10 hFirst (by decide) (by decide)
  have hState49 : Terminal16State (H++[4,10]) (1+k) := by
    have hWhole : Terminal16State (11::(3+k)::(H++[4,10])) 9 := by
      have hh := hData.target49_state
      change Terminal16State (N++[4,10]) 9 at hh
      rw [hN] at hh
      simpa only [List.cons_append] using hh
    have hFirst : Terminal16State ((3+k)::(H++[4,10])) 2 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step ((3+k)::(H++[4,10])) 9 11 hWhole
          (by decide) (by decide)
    have hSub : (3+k)-2=1+k := by omega
    simpa only [hSub] using
      terminal16_normal_step (H++[4,10]) 2 (3+k) hFirst (by omega) (by omega)
  exact {
    earlier := hData
    word45 := hL
    following45_reverse := hYZero
    image46 := hImage46
    image46_reverse := hImage46Reverse
    word47 := hM
    following47_nonempty := hKNonempty
    following47_bit := hk
    tail47_reverse := hTail47
    phase46_residual := hMap46
    following47_state := hState47
    image48 := hImage48
    image48_reverse := hImage48Reverse
    word49 := hN
    tail49_reverse := hTail49
    phase48_residual := hMap48
    following49_state := hState49 }

theorem phase45_nine_six_complete_late
    (Q : Nat → List Nat) (hData : U9SevenFourthElevenZeroOneCutData Q)
    (hWord : (Q 45).drop 4=9::6::((Q 45).drop 4).tail.tail)
    (hFollowing : exitCarry ((Q 45).drop 4).tail.tail.reverse 1=0) :
    SixteenTwelveLateData Q := by
  let L := (Q 45).drop 4
  let Y := L.tail.tail
  let M := (Q 47).drop 3
  let K := M.tail.tail
  let N := (Q 49).drop 3
  let H := N.tail.tail
  let J := aligned Y 0 1
  have hL : L=9::6::Y := hWord
  have hYZero : exitCarry Y.reverse 1=0 := hFollowing
  have hImage46 : aligned L 1 1=9::13::J := by
    simpa only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hYZero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      congrArg (fun A : List Nat => aligned A 1 1) hL
  have hJ : bounded J := fun n hn =>
    hData.image46_bounded n (by
      change n∈aligned L 1 1
      rw [hImage46]
      exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 13 hn))
  let j := exitCarry J.reverse 1
  have hj : j≤1 := exit_bound J.reverse 1 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  obtain ⟨hThirteenQ,hThirteenR⟩ := thirteen_decimal j hj
  have hImage46Reverse : exitCarry (aligned L 1 1).reverse 1=1 := by
    simp only [hImage46,List.reverse_cons,exit_append,exitCarry]
    change (9+(13+j)/10)/10=1
    simpa only [hThirteenQ] using (rfl : (9+1)/10=1)
  have hCons46 : 16::3::paddedScan J 1 1 (3+j) 4=M := by
    have hh := hData.phase46_map
    change paddedScan (aligned L 1 1) 0 1
      (6+exitCarry (aligned L 1 1).reverse 1) 4=M at hh
    rw [hImage46Reverse,hImage46,padded_scan_cons,padded_scan_cons] at hh
    simp only [List.reverse_cons,exit_append,exitCarry] at hh
    change (9%10+7)::(13%10+(9+(13+j)/10)%10)::
      paddedScan J (13/10) 1 ((13+j)%10) 4=M at hh
    simpa only [hThirteenQ,hThirteenR,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using hh
  have hMap46 : paddedScan J 1 1 (3+j) 4=K := by
    simpa only [List.tail_cons] using
      congrArg (fun A : List Nat => A.tail.tail) hCons46
  have hM : M=16::3::K :=
    hCons46.symm.trans (congrArg (fun A : List Nat => 16::3::A) hMap46)
  have hKNonempty : K≠[] := padded_target_nonempty J K 1 1 (3+j) 4 hMap46
  have hK : bounded K := fun n hn =>
    hData.source47_bounded n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let k := exitCarry K.reverse 1
  have hk : k≤1 := exit_bound K.reverse 1 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  obtain ⟨hThreeQ,hThreeR⟩ := small_decimal (3+k) (by omega)
  have hTail47 : exitCarry M.tail.reverse 1=0 := by
    simp only [hM,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
    change (3+k)/10=0
    exact hThreeQ
  have hImageM : aligned M 0 1=12::(7+k)::aligned K 0 1 := by
    have hAdd : 4+(3+k)=7+k := by omega
    have hh := congrArg (fun A : List Nat => aligned A 0 1) hM
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry] at hh
    change aligned M 0 1=(6+(16+(3+k)/10)%10)::(4+(3+k)%10)::
      aligned K 0 1 at hh
    simpa only [hThreeQ,hThreeR,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,hAdd] using hh
  have hImage48 : (Q 48).drop 3=12::(7+k)::aligned K 0 1 :=
    hData.image48.trans hImageM
  have hImageK : bounded (aligned K 0 1) := fun n hn =>
    hData.image48_bounded n (by
      rw [hImage48]
      exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem (7+k) hn))
  let w := exitCarry (aligned K 0 1).reverse 0
  have hw : w≤1 := exit_bound (aligned K 0 1).reverse 0 (by decide)
    (fun n hn => hImageK n (List.mem_reverse.mp hn))
  obtain ⟨hSmallQ,hSmallR⟩ := small_decimal (7+k+w) (by omega)
  obtain ⟨hForwardQ,hForwardR⟩ := small_decimal (8+k) (by omega)
  have hImage48Reverse : exitCarry ((Q 48).drop 3).reverse 0=1 := by
    simp only [hImage48,List.reverse_cons,exit_append,exitCarry]
    change (12+(7+k+w)/10)/10=1
    simpa only [hSmallQ] using (rfl : (12+0)/10=1)
  have hCons48 : 12::(10+k)::paddedScan (aligned K 0 1) 0 0
      (7+k+w) 2=N++[4] := by
    have hh := hData.phase48_map
    rw [hImage48Reverse,hImage48,padded_scan_cons,padded_scan_cons] at hh
    simp only [List.reverse_cons,exit_append,exitCarry] at hh
    change ((12+1)%10+9)::((7+k+1)%10+(12+(7+k+w)/10)%10)::
      paddedScan (aligned K 0 1) ((7+k+1)/10) 0
        ((7+k+w)%10) 2=N++[4] at hh
    have hAdd : 7+k+1=8+k := by omega
    have hHead : (8+k)+2=10+k := by omega
    simpa only [hAdd,hSmallQ,hSmallR,hForwardQ,hForwardR,hHead,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh
  obtain ⟨hN,hMap48⟩ := two_cells_before_terminal N (aligned K 0 1)
    12 (10+k) 0 0 (7+k+w) 2 4 hCons48
  have hH : bounded H := fun n hn =>
    hData.target49_bounded n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hHBit : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hTail49Scalar : (10+k+exitCarry H.reverse 0)/10=1 := by omega
  have hTail49 : exitCarry N.tail.reverse 0=1 := by
    simp only [hN,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
    change (10+k+exitCarry H.reverse 0)/10=1
    exact hTail49Scalar
  have hState47 : Terminal16State (K++[13]) 4 := by
    have hWhole : Terminal16State (16::3::(K++[13])) 6 := by
      have hh := hData.source47_state
      change Terminal16State (M++[13]) 6 at hh
      rw [hM] at hh
      simpa only [List.cons_append] using hh
    simpa only [Nat.reduceAdd] using
      terminal16_excess_low_step (K++[13]) 6 3 (by decide) (by decide) hWhole
  have hState49 : Terminal16State (H++[4,10]) (7+k) := by
    have hWhole : Terminal16State (12::(10+k)::(H++[4,10])) 9 := by
      have hh := hData.target49_state
      change Terminal16State (N++[4,10]) 9 at hh
      rw [hN] at hh
      simpa only [List.cons_append] using hh
    have hFirst : Terminal16State ((10+k)::(H++[4,10])) 3 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step ((10+k)::(H++[4,10])) 9 12 hWhole
          (by decide) (by decide)
    have hSub : (10+k)-3=7+k := by omega
    simpa only [hSub] using
      terminal16_normal_step (H++[4,10]) 3 (10+k) hFirst (by omega) (by omega)
  exact {
    earlier := hData
    word45 := hL
    following45_reverse := hYZero
    image46 := hImage46
    image46_reverse := hImage46Reverse
    word47 := hM
    following47_nonempty := hKNonempty
    following47_bit := hk
    tail47_reverse := hTail47
    phase46_residual := hMap46
    following47_state := hState47
    image48 := hImage48
    image48_reverse := hImage48Reverse
    word49 := hN
    tail49_reverse := hTail49
    phase48_residual := hMap48
    following49_state := hState49 }

end B581DHighFourteenPhaseFortySixFortyEightCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenPhaseFortySixFortyEightCut.phase45_eight_fifteen_complete_late
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenPhaseFortySixFortyEightCut.phase45_nine_six_complete_late
