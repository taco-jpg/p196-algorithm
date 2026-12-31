import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenCompleteCoupling

/-! A coupled high14 phase42/44 restriction. The positive reverse0 port of the
S43 following word forces a zero reverse1 port in the SAME P45 following word.
The full parent records and literal [16,16] state0 border remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DHighFourteenCompleteCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFourteenPhaseFortyFourPositive

private theorem high_image_output (n b : Nat)
    (hn15 : 15≤n) (hn17 : n≤17) (hb : b≤1) :
    7≤((n+1)%10+(n+b)%10)%10+6 ∧
    ((n+1)%10+(n+b)%10)%10+6≤12 := by
  have hFirst : (n+1)%10=n-9 := by omega
  have hSecond : (n+b)%10=n+b-10 := by omega
  have hRem : ((n-9)+(n+b-10))%10=(n-9)+(n+b-10)-10 := by omega
  rw [hFirst,hSecond,hRem]
  constructor <;> omega

private theorem border_four_head (R F : List Nat) (n : Nat)
    (hn7 : 7≤n) (hn12 : n≤12) (h : n::F=R++[4]) :
    7≤R.headD 0 ∧ R.headD 0≤12 := by
  cases R with
  | nil =>
    have hh : n=4 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) h
    omega
  | cons x A =>
    have hh : n=x := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) h
    change 7≤x ∧ x≤12
    constructor <;> omega

private theorem phase43_following_head_bounds
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a) :
    7≤S.tail.tail.headD 0 ∧ S.tail.tail.headD 0≤12 := by
  let R := T.tail
  have hRNe : R≠[] := by
    intro hNil
    have hh := hData.tail41_bounds.1
    change 15≤R.headD 0 at hh
    simp only [hNil,List.headD_nil] at hh
    omega
  obtain ⟨n,A,hRWord⟩ := List.exists_cons_of_ne_nil hRNe
  have hn15 : 15≤n := by
    have hh := hData.tail41_bounds.1
    change 15≤R.headD 0 at hh
    simpa only [hRWord,List.headD_cons] using hh
  have hn17 : n≤17 := by
    have hh := hData.tail41_bounds.2
    change R.headD 0≤17 at hh
    simpa only [hRWord,List.headD_cons] using hh
  have hR : bounded R := fun k hk =>
    hData.later.bounded41 k (List.mem_of_mem_tail hk)
  have hA : bounded A := fun k hk =>
    hR k (by rw [hRWord]; exact List.mem_cons_of_mem n hk)
  let b := exitCarry A.reverse 1
  have hb : b≤1 := exit_bound A.reverse 1 (by decide)
    (fun k hk => hA k (List.mem_reverse.mp hk))
  let g := (n+1)%10+(n+b)%10
  let J := aligned A ((n+1)/10) 1
  have hImage : aligned R 1 1=g::J :=
    (congrArg (fun X : List Nat => aligned X 1 1) hRWord).trans
      (aligned_cons n A 1 1)
  have hCons : (g%10+6)::paddedScan J (g/10) 0
      ((g+exitCarry J.reverse 0)%10) 2=S.tail.tail++[4] := by
    have hh := hData.phase42_second_residual
    change paddedScan (aligned R 1 1) 0 0 6 2=S.tail.tail++[4] at hh
    rw [hImage,padded_scan_cons] at hh
    simpa only [Nat.add_zero] using hh
  have hBounds := high_image_output n b hn15 hn17 hb
  exact border_four_head S.tail.tail
    (paddedScan J (g/10) 0 ((g+exitCarry J.reverse 0)%10) 2)
    (g%10+6) hBounds.1 hBounds.2 hCons

private theorem positive_small_image (x b : Nat)
    (hx : x≤12) (hb : b≤1) (h : (x+b)/10=1) :
    9≤x ∧ (x+1)%10+(x+b)%10≤6 := by
  have hx9 : 9≤x := by omega
  constructor
  · exact hx9
  · by_cases hNine : x=9
    · have hb1 : b=1 := by omega
      simpa only [hNine,hb1,Nat.reduceAdd,Nat.reduceMod] using
        (by decide : (0 : Nat)≤6)
    · have hx10 : 10≤x := by omega
      have hFirst : (x+1)%10=x-9 := by omega
      have hSecond : (x+b)%10=x+b-10 := by omega
      rw [hFirst,hSecond]
      omega

private theorem small_head_zero (x u : Nat) (hx : x≤6) (hu : u≤1) :
    x%10=x ∧ (x+u)/10=0 := by
  constructor <;> omega

private theorem split_six_border (X F : List Nat)
    (h : 6::F=X++[16]) : X=6::X.tail ∧ F=X.tail++[16] := by
  cases X with
  | nil =>
    have hh : (6 : Nat)=16 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun Y : List Nat => Y.headD 0) h
    omega
  | cons x A =>
    have hh : (6 : Nat)=x := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun Y : List Nat => Y.headD 0) h
    have ht : F=A++[16] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h
    exact ⟨congrArg (fun k : Nat => k::A) hh.symm,ht⟩

/-- In the high14 arm, a positive phase43 following reverse0 port forces
the exact phase45 prefix [9,6], a literal following state0, and a zero
following reverse1 port. All parent maps remain; every required nonempty
word is derived from the complete map or literal terminal state. -/
theorem phase43_following_positive_phase45_zero
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hPositive : exitCarry S.tail.tail.reverse 0=1) :
    HighFourteenCompleteData W V P Z U T S L a ∧
    9≤S.tail.tail.headD 0 ∧ S.tail.tail.headD 0≤12 ∧
    exitCarry (aligned S.tail.tail 1 0).reverse 0=0 ∧
    L=9::6::L.tail.tail ∧
    Terminal16State (L.tail.tail++[16,16]) 0 ∧
    L.tail.tail≠[] ∧ L.tail.tail.headD 0≤6 ∧
    exitCarry L.tail.tail.reverse 1=0 ∧
    paddedScan (aligned S.tail.tail 1 0) 0 0 0 8=L.tail.tail++[16] := by
  let R := S.tail.tail
  let S0 := S.tail
  let Y := L.tail.tail
  let J := aligned R 1 0
  have hR : bounded R := fun n hn =>
    hData.later.bounded43 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hY : bounded Y := fun n hn =>
    hData.later.bounded45 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hROne : exitCarry R.reverse 0=1 := hPositive
  have hRBounds := phase43_following_head_bounds W V P Z U T S L a hData
  have hRNe : R≠[] := by
    intro hNil
    have hh : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hROne
    omega
  obtain ⟨x,A,hRWord⟩ := List.exists_cons_of_ne_nil hRNe
  have hx12 : x≤12 := by
    have hh := hRBounds.2
    change R.headD 0≤12 at hh
    simpa only [hRWord,List.headD_cons] using hh
  have hA : bounded A := fun n hn =>
    hR n (by rw [hRWord]; exact List.mem_cons_of_mem x hn)
  let b := exitCarry A.reverse 0
  have hb : b≤1 := exit_bound A.reverse 0 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hQuot : (x+b)/10=1 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,b] using hROne
  obtain ⟨hx9,hg6⟩ := positive_small_image x b hx12 hb hQuot
  let g := (x+1)%10+(x+b)%10
  let K := aligned A ((x+1)/10) 0
  have hJWord : J=g::K :=
    (congrArg (fun X : List Nat => aligned X 1 0) hRWord).trans
      (aligned_cons x A 1 0)
  have hS0Word : S0=9::R := by
    simpa only [List.tail_cons] using congrArg List.tail hData.word43
  have hSWord : S=12::S0 :=
    hData.word43.trans (congrArg (fun X : List Nat => 12::X) hS0Word.symm)
  have hS0Reverse : exitCarry S0.reverse 0=1 := by
    simp only [hS0Word,List.reverse_cons,exit_append,exitCarry,hROne,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImageS0 : aligned S0 1 0=0::J := by
    simpa only [hROne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J] using
      (congrArg (fun X : List Nat => aligned X 1 0) hS0Word).trans
        (aligned_cons 9 R 1 0)
  have hImageS : aligned S 1 0=6::aligned S0 1 0 := by
    simpa only [hS0Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 0) hSWord).trans
        (aligned_cons 12 S0 1 0)
  have hImageS0Bound : bounded (aligned S0 1 0) := fun n hn =>
    hData.later.image44_bounded n
      (by rw [hImageS]; exact List.mem_cons_of_mem 6 hn)
  have hJ : bounded J := fun n hn =>
    hImageS0Bound n (by rw [hImageS0]; exact List.mem_cons_of_mem 0 hn)
  have hK : bounded K := fun n hn =>
    hJ n (by rw [hJWord]; exact List.mem_cons_of_mem g hn)
  have hKBit : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hSmall := small_head_zero g (exitCarry K.reverse 0) hg6 hKBit
  have hJReverse : exitCarry J.reverse 0=0 := by
    simpa only [hJWord,List.reverse_cons,exit_append,exitCarry] using hSmall.2
  have hImageS0Reverse : exitCarry (aligned S0 1 0).reverse 0=0 := by
    simp only [hImageS0,List.reverse_cons,exit_append,exitCarry,hJReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hCons44 : 6::paddedScan J 0 0 0 8=L.tail++[16] := by
    have hh := hData.phase44_residual
    change paddedScan (aligned S0 1 0) 0 0
      (5+exitCarry S0.reverse 0+exitCarry (aligned S0 1 0).reverse 0) 8=
        L.tail++[16] at hh
    rw [hS0Reverse,hImageS0Reverse,hImageS0,padded_scan_cons] at hh
    simpa only [hJReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨hL0Shape,hMapY⟩ := split_six_border L.tail (paddedScan J 0 0 0 8) hCons44
  let L0 := L.tail
  have hL0Word : L0=6::Y := hL0Shape
  have hLWord : L=9::L0 := by
    have hh := hData.word45
    change L=(8+exitCarry S0.reverse 0)::L0 at hh
    simpa only [hS0Reverse,Nat.reduceAdd] using hh
  have hLFull : L=9::6::Y :=
    hLWord.trans (congrArg (fun X : List Nat => 9::X) hL0Word)
  have hStateL : Terminal16State (L++[16,16]) 3 := by
    have hh := padded_terminal16_state (aligned S 1 0) (L++[16]) 0 0
      (3+exitCarry (aligned S 1 0).reverse 0) 8 3
      hData.later.image44_bounded (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) hData.later.map44.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hStateY : Terminal16State (Y++[16,16]) 0 := by
    have hFirst : Terminal16State (9::(L0++[16,16])) 3 := by
      simpa only [hLWord,List.cons_append] using hStateL
    have hStateL0 : Terminal16State (L0++[16,16]) 6 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (L0++[16,16]) 3 9 hFirst (by decide) (by decide)
    have hSecond : Terminal16State (6::(Y++[16,16])) 6 := by
      simpa only [hL0Word,List.cons_append] using hStateL0
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (Y++[16,16]) 6 6 hSecond (by decide) (by decide)
  have hYNe : Y≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (Y++[16,16]) 0 hStateY).2
    simp only [hNil,List.nil_append,List.cons_append,List.headD_cons,Nat.zero_add] at hh
    omega
  obtain ⟨y,B,hYWord⟩ := List.exists_cons_of_ne_nil hYNe
  have hMapYExact : paddedScan J 0 0 0 8=Y++[16] := hMapY
  have hy : y=g := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMapYExact
    rw [hJWord,padded_scan_cons,hYWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hSmall.1] using hh.symm
  have hy6 : y≤6 := by simpa only [hy] using hg6
  have hYUpper : Y.headD 0≤6 := by
    simpa only [hYWord,List.headD_cons] using hy6
  have hB : bounded B := fun n hn =>
    hY n (by rw [hYWord]; exact List.mem_cons_of_mem y hn)
  have hBBit : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  have hYReverse : exitCarry Y.reverse 1=0 := by
    have hh := (small_head_zero y (exitCarry B.reverse 1) hy6 hBBit).2
    simpa only [hYWord,List.reverse_cons,exit_append,exitCarry] using hh
  have hRLower : 9≤S.tail.tail.headD 0 := by
    change 9≤R.headD 0
    simpa only [hRWord,List.headD_cons] using hx9
  exact ⟨hData,hRLower,hRBounds.2,hJReverse,hLFull,hStateY,hYNe,
    hYUpper,hYReverse,hMapYExact⟩

end B581DHighFourteenPhaseFortyFourPositive
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenPhaseFortyFourPositive.phase43_following_positive_phase45_zero
