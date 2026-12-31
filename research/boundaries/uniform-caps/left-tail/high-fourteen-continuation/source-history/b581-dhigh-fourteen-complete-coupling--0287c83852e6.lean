import P196.UniformCapLeftTailDynamics.RootEightB581DHighZeroZeroFollowing
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyOneFifteenSixteenCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyEightFortyFourSourcePartition

/-! The high14 arm forces the SAME phase43 prefix [12,9].
All earlier and later complete records remain, including the literal [4,10]
phase43 terminal border and the complete phase44 residual.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyOneFifteenSixteenCut
open B581DPhaseThirtyEightFortyFourSourcePartition B581DHighZeroZeroFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFourteenCompleteCoupling

private theorem nonzero_head_word (X : List Nat) (n : Nat)
    (hn : n≠0) (h : X.headD 0=n) : X=n::X.tail := by
  cases X with
  | nil => exact False.elim (hn h.symm)
  | cons x R => exact congrArg (fun k : Nat => k::R) h

private theorem split_border_word (X R : List Nat) (n p : Nat)
    (hDifferent : n≠p) (h : n::R=X++[p]) :
    X=n::X.tail ∧ R=X.tail++[p] := by
  cases X with
  | nil =>
    have hh : n=p := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun L : List Nat => L.headD 0) h
    exact False.elim (hDifferent hh)
  | cons x A =>
    have hh : n=x := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun L : List Nat => L.headD 0) h
    have ht : R=A++[p] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h
    exact ⟨congrArg (fun k : Nat => k::A) hh.symm,ht⟩

private theorem ten_decimal (u : Nat) (hu : u≤1) :
    (10+u)/10=1 ∧ (10+u)%10=u := by
  constructor <;> omega

private theorem small_decimal (x u : Nat) (hx : x≤8) (hu : u≤1) :
    x%10=x ∧ x/10=0 ∧ (x+u)%10=x+u ∧ (x+u)/10=0 := by
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem five_zero (u : Nat) (hu : u≤1) : (5+u)/10=0 := by omega

private theorem middle_one (x u : Nat)
    (hx10 : 10≤x) (hx18 : x≤18) (hu : u≤1) : (x+u)/10=1 := by omega

private theorem high_following_image (x b u : Nat)
    (hx15 : 15≤x) (hx17 : x≤17) (hb : b≤1) (hu : u≤1) :
    (((x+1)%10+(x+b)%10)+u)/10=1 := by
  have hFirst : (x+1)%10=x-9 := by omega
  have hSecond : (x+b)%10=x+b-10 := by omega
  rw [hFirst,hSecond]
  omega

private theorem pair_digit (e f : Nat) (he : e≤1) (hf : f≤1) (hef : e+f≤1) :
    (3+e)/10=0 ∧ (3+e)%10+(3+e+f)%10=6+2*e+f ∧
    6+2*e+f≤8 ∧ 15≤15+2*e+f ∧ 15+2*e+f≤17 := by
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem phase44_digit (s u : Nat) (hs : s≤1) (hu : u≤1) :
    (12+s)%10=2+s ∧ (5+s+u)/10=0 ∧
    (5+s)%10+3=8+s ∧ (5+s)/10=0 ∧
    (5+s+u)%10=5+s+u := by
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem final_zero_pair (s r : Nat) (hs : s≤1) (hr : r≤1)
    (h : (8+s+r)/10=0) : s+r≤1 := by omega

private theorem nine_bit (r : Nat) (hr : r≤1) : (9+r)/10=r := by omega

structure HighFourteenCompleteData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : FifteenSixteenSourceData W V P Z
  later : CompleteWordData Z U T S L a
  head35 : P.tail.headD 0=14
  following35_reverse : exitCarry P.tail.tail.reverse 1=1
  following35_state : Terminal16State (P.tail.tail++[10,13]) 8
  phase36_residual : paddedScan (aligned P.tail.tail 1 1) 1 0
    (exitCarry (aligned P.tail.tail 1 1).reverse 0) 2=Z.tail.tail++[4]
  word37 : Z=10::5::Z.tail.tail
  tail37_reverse : exitCarry Z.tail.reverse 0=0
  word39 : U=4::U.tail
  tail39_reverse : exitCarry U.tail.reverse 1=0
  image40_tail_reverse : exitCarry (aligned U.tail 0 1).reverse 1=0
  following38 : ∃ e f v F,
    e=exitCarry Z.tail.tail.reverse 0 ∧ f=exitCarry F.reverse 1 ∧
    v=exitCarry (aligned Z.tail.tail 0 0).reverse 0 ∧
    e≤1 ∧ f≤1 ∧ v≤1 ∧ e+f≤1 ∧
    U.tail=(3+e)::F ∧
    F=phase38Scan (aligned Z.tail.tail 0 0) 1 (1+e+v) ∧
    T.tail=(15+2*e+f)::T.tail.tail
  coefficient40 : a=3
  word41 : T=12::T.tail
  tail41_bounds : 15≤T.tail.headD 0 ∧ T.tail.headD 0≤17
  reverse41 : exitCarry T.reverse 1=1
  phase40_residual : paddedScan (aligned U.tail 0 1) 0 1 9 4=T.tail++[10]
  image42_word : aligned T 0 1=5::aligned T.tail 1 1
  image42_reverse : exitCarry (aligned T 0 1).reverse 0=0
  word43 : S=12::9::S.tail.tail
  phase42_residual : paddedScan (aligned T 0 1) 1 0 3 2=S.tail++[4]
  phase42_second_residual : paddedScan (aligned T.tail 1 1) 0 0 6 2=S.tail.tail++[4]
  state43 : Terminal16State (S++[4,10]) 8
  state43_second : Terminal16State (S.tail.tail++[4,10]) 5
  image44_reverse : exitCarry (aligned S 1 0).reverse 0=0
  word45 : L=(8+exitCarry S.tail.reverse 0)::L.tail
  phase44_residual : paddedScan (aligned S.tail 1 0) 0 0
    (5+exitCarry S.tail.reverse 0+exitCarry (aligned S.tail 1 0).reverse 0) 8=
      L.tail++[16]
  phase44_carry_pair :
    exitCarry S.tail.tail.reverse 0+exitCarry L.tail.reverse 1≤1

/-- The conditional high14 arm has source43 prefix [12,9], with every complete
earlier/later map retained. The literal phase43 state suffix is [4,10]. -/
theorem phase35_fourteen_phase43_twelve_nine
    (W V P Z U T S L : List Nat) (a : Nat)
    (hEarlier : FifteenSixteenSourceData W V P Z)
    (hLater : CompleteWordData Z U T S L a)
    (hFourteen : P.tail.headD 0=14)
    (hFollowing : exitCarry P.tail.tail.reverse 1=1) :
    HighFourteenCompleteData W V P Z U T S L a := by
  let C := P.tail.tail
  let D := Z.tail.tail
  let H := U.tail
  have hEarly := hEarlier.earlier
  have hVZero := hEarlier.target33_reverse
  have hC : bounded C := fun n hn =>
    hEarly.tail35_bounded n (List.mem_of_mem_tail hn)
  have hD : bounded D := fun n hn =>
    hEarly.tail37_bounded n (List.mem_of_mem_tail hn)
  have hH : bounded H := fun n hn =>
    hLater.bounded39 n (List.mem_of_mem_tail hn)
  have hCOne : exitCarry C.reverse 1=1 := hFollowing
  have hPWord : P.tail=14::C := nonzero_head_word P.tail 14 (by decide) hFourteen
  have hPReverse : exitCarry P.tail.reverse 1=1 := by
    simp only [hPWord,List.reverse_cons,exit_append,exitCarry,hCOne,
      Nat.reduceAdd,Nat.reduceDiv]
  have hStateC : Terminal16State (C++[10,13]) 8 := by
    have hh : Terminal16State (14::(C++[10,13])) 6 := by
      simpa only [hVZero,hPWord,List.cons_append,Nat.add_zero] using hEarly.tail35_state
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (C++[10,13]) 6 14 hh (by decide) (by decide)
  have hImage36 : aligned P.tail 1 1=10::aligned C 1 1 := by
    simpa only [hCOne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 1) hPWord).trans
        (aligned_cons 14 C 1 1)
  have hImageC : bounded (aligned C 1 1) := fun n hn =>
    hEarly.image36_tail_bounded n
      (by rw [hImage36]; exact List.mem_cons_of_mem 10 hn)
  let u := exitCarry (aligned C 1 1).reverse 0
  have hu : u≤1 := exit_bound (aligned C 1 1).reverse 0 (by decide)
    (fun n hn => hImageC n (List.mem_reverse.mp hn))
  obtain ⟨hTenQ,hTenR⟩ := ten_decimal u hu
  have hImage36Reverse : exitCarry (aligned P.tail 1 1).reverse 0=1 := by
    simpa only [hImage36,List.reverse_cons,exit_append,exitCarry,u] using hTenQ
  have hCons36 : 5::paddedScan (aligned C 1 1) 1 0 u 2=Z.tail++[4] := by
    have hh := hEarly.phase36_tail_map
    rw [hVZero,hPReverse,hImage36Reverse,hImage36,padded_scan_cons] at hh
    change (10%10+(3+2*0+1+1))::paddedScan (aligned C 1 1)
      (10/10) 0 ((10+u)%10) 2=Z.tail++[4] at hh
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hTenR] using hh
  obtain ⟨hZTailWord,hResidual36⟩ :=
    split_border_word Z.tail (paddedScan (aligned C 1 1) 1 0 u 2) 5 4
      (by decide) hCons36
  have hZFive : Z.tail=5::D := hZTailWord
  have hZ10 : Z=10::Z.tail := by
    simpa only [hPReverse,Nat.reduceAdd] using hEarlier.word37
  have hZWord : Z=10::5::D :=
    hZ10.trans (congrArg (fun X : List Nat => 10::X) hZFive)
  have hDBit : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  have hZTailReverse : exitCarry Z.tail.reverse 0=0 := by
    simpa only [hZFive,List.reverse_cons,exit_append,exitCarry] using
      five_zero (exitCarry D.reverse 0) hDBit
  have hZReverse : exitCarry Z.reverse 0=1 := by
    have hh : exitCarry Z.reverse 0=(10+exitCarry Z.tail.reverse 0)/10 := by
      rw [hZ10,List.reverse_cons,exit_append]
    simpa only [hZTailReverse,Nat.add_zero,Nat.reduceDiv] using hh
  have hImage38 : aligned Z 1 0=1::aligned (5::D) 1 0 := by
    have hh : aligned Z 1 0=1::aligned Z.tail 1 0 := by
      simpa only [hZTailReverse,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,Nat.add_zero] using
        (congrArg (fun X : List Nat => aligned X 1 0) hZ10).trans
          (aligned_cons 10 Z.tail 1 0)
    simpa only [hZFive] using hh
  have hImageFive : bounded (aligned (5::D) 1 0) := fun n hn =>
    hLater.image38_bounded n
      (by rw [hImage38]; exact List.mem_cons_of_mem 1 hn)
  let w := exitCarry (aligned (5::D) 1 0).reverse 0
  have hw : w≤1 := exit_bound (aligned (5::D) 1 0).reverse 0 (by decide)
    (fun n hn => hImageFive n (List.mem_reverse.mp hn))
  have hOne := small_decimal 1 w (by decide) hw
  have hImage38Reverse : exitCarry (aligned Z 1 0).reverse 0=0 := by
    simpa only [hImage38,List.reverse_cons,exit_append,exitCarry,w] using hOne.2.2.2
  have hCons38 : 4::phase38Scan (aligned (5::D) 1 0) 0 (1+w)=U := by
    have hh := hLater.map38
    rw [hZReverse,hImage38Reverse,hImage38,phase38_scan_cons] at hh
    change (1%10+(2+1+0))::phase38Scan (aligned (5::D) 1 0)
      (1/10) ((1+w)%10)=U at hh
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv,hOne.2.2.1] using hh
  have hResidual38 : phase38Scan (aligned (5::D) 1 0) 0 (1+w)=H := by
    simpa only [H,List.tail_cons] using congrArg List.tail hCons38
  have hUWord : U=4::H :=
    hCons38.symm.trans (congrArg (fun X : List Nat => 4::X) hResidual38)
  have hImage40Initial : aligned U 1 1=
      (5+(4+exitCarry H.reverse 1)%10)::aligned H 0 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 1) hUWord).trans
        (aligned_cons 4 H 1 1)
  have hImageH : bounded (aligned H 0 1) := fun n hn =>
    hLater.image40_bounded n (by rw [hImage40Initial]
      exact List.mem_cons_of_mem (5+(4+exitCarry H.reverse 1)%10) hn)
  obtain ⟨hHReverse,hImageHReverse,e,f,v,F,heDef,hfDef,hvDef,
      he,hf,hv,hef,hHWord,hFMap⟩ :=
    phase36_phase38_five_zero_image C D H hC hD hH hImageC hImageFive hImageH
      hStateC hCOne hResidual36 hResidual38
  have hUReverse : exitCarry U.reverse 1=0 := by
    simp only [hUWord,List.reverse_cons,exit_append,exitCarry,hHReverse,
      Nat.add_zero,Nat.reduceDiv]
  have ha : a=3 := by
    simpa only [hZReverse,hUReverse,Nat.reduceMul,Nat.reduceAdd] using hLater.coefficient40
  have hImage40 : aligned U 1 1=9::aligned H 0 1 := by
    simpa only [hHReverse,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hImage40Initial
  have hImage40Reverse : exitCarry (aligned U 1 1).reverse 1=0 := by
    simp only [hImage40,List.reverse_cons,exit_append,exitCarry,hImageHReverse,
      Nat.add_zero,Nat.reduceDiv]
  have hCons40 : 12::paddedScan (aligned H 0 1) 0 1 9 4=T++[10] := by
    have hh := hLater.map40
    rw [ha,hImage40Reverse,hImage40,padded_scan_cons] at hh
    change (9%10+(3+0))::paddedScan (aligned H 0 1) (9/10) 1
      ((9+exitCarry (aligned H 0 1).reverse 1)%10) 4=T++[10] at hh
    simpa only [hImageHReverse,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd,
      Nat.reduceDiv] using hh
  obtain ⟨hTShape,hResidual40⟩ :=
    split_border_word T (paddedScan (aligned H 0 1) 0 1 9 4) 12 10
      (by decide) hCons40
  let R := T.tail
  let N := T.tail.tail
  have hTWord : T=12::R := hTShape
  have hR : bounded R := fun n hn => hLater.bounded41 n (List.mem_of_mem_tail hn)
  have hN : bounded N := fun n hn => hR n (List.mem_of_mem_tail hn)
  obtain ⟨hPairQ,hPairHead,hPairBound,hHighLower,hHighUpper⟩ := pair_digit e f he hf hef
  have hImageHWord : aligned H 0 1=(6+2*e+f)::aligned F 0 1 := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hHWord).trans
      (aligned_cons (3+e) F 0 1)
    rw [←hfDef] at hh
    change aligned H 0 1=((3+e)%10+(3+e+f)%10)::aligned F ((3+e)/10) 1 at hh
    simpa only [hPairQ,hPairHead] using hh
  have hCons40Following :
      (15+2*e+f)::paddedScan (aligned F 0 1) 0 1
        ((6+2*e+f+exitCarry (aligned F 0 1).reverse 1)%10) 4=R++[10] := by
    have hh := hResidual40
    rw [hImageHWord,padded_scan_cons] at hh
    have hLow : (6+2*e+f)%10=6+2*e+f := by omega
    have hLowQ : (6+2*e+f)/10=0 := by omega
    have hAdd : (6+2*e+f)+9=15+2*e+f := by omega
    simpa only [Nat.add_zero,hLow,hLowQ,hAdd] using hh
  have hHighDifferent : 15+2*e+f≠10 := by omega
  obtain ⟨hRShape,_⟩ := split_border_word R
    (paddedScan (aligned F 0 1) 0 1
      ((6+2*e+f+exitCarry (aligned F 0 1).reverse 1)%10) 4)
    (15+2*e+f) 10 hHighDifferent hCons40Following
  have hRWord : R=(15+2*e+f)::N := hRShape
  have hRBounds : 15≤T.tail.headD 0 ∧ T.tail.headD 0≤17 := by
    change 15≤R.headD 0 ∧ R.headD 0≤17
    simpa only [hRWord,List.headD_cons] using And.intro hHighLower hHighUpper
  have hNBit : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun n hn => hN n (List.mem_reverse.mp hn))
  have hRReverse : exitCarry R.reverse 1=1 := by
    have hh := middle_one (15+2*e+f) (exitCarry N.reverse 1)
      (by omega) (by omega) hNBit
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry] using hh
  have hTReverse : exitCarry T.reverse 1=1 := by
    simp only [hTWord,List.reverse_cons,exit_append,exitCarry,hRReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImage42 : aligned T 0 1=5::aligned R 1 1 := by
    simpa only [hRReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using (congrArg (fun X : List Nat => aligned X 0 1) hTWord).trans
        (aligned_cons 12 R 0 1)
  have hImageR : bounded (aligned R 1 1) := fun n hn =>
    hLater.image42_bounded n (by rw [hImage42]; exact List.mem_cons_of_mem 5 hn)
  let g := (15+2*e+f+1)%10+(15+2*e+f+exitCarry N.reverse 1)%10
  let J := aligned N ((15+2*e+f+1)/10) 1
  have hImageRWord : aligned R 1 1=g::J :=
    (congrArg (fun X : List Nat => aligned X 1 1) hRWord).trans
      (aligned_cons (15+2*e+f) N 1 1)
  have hJ : bounded J := fun n hn =>
    hImageR n (by rw [hImageRWord]; exact List.mem_cons_of_mem g hn)
  have hJBit : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hImageRReverse : exitCarry (aligned R 1 1).reverse 0=1 := by
    have hh := high_following_image (15+2*e+f) (exitCarry N.reverse 1)
      (exitCarry J.reverse 0) hHighLower hHighUpper hNBit hJBit
    simpa only [hImageRWord,List.reverse_cons,exit_append,exitCarry,g] using hh
  have hImage42Reverse : exitCarry (aligned T 0 1).reverse 0=0 := by
    simp only [hImage42,List.reverse_cons,exit_append,exitCarry,hImageRReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  let K := aligned T 0 1
  have hPrefix42 : (2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1=13::K := by
    simpa only [ha,hTReverse,Nat.reduceAdd,Nat.reduceMul] using
      (rfl : ((2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1)=
        (2*(a+3)+exitCarry T.reverse 1)::K)
  have hPrefix42Reverse :
      exitCarry ((2*(a+3)+exitCarry T.reverse 1)::aligned T 0 1).reverse 0=1 := by
    have hKZero : exitCarry K.reverse 0=0 := hImage42Reverse
    simp only [hPrefix42,List.reverse_cons,exit_append,exitCarry,hKZero,
      Nat.add_zero,Nat.reduceDiv]
  have hCons42 : 12::paddedScan K 1 0 3 2=S++[4] := by
    have hh := hLater.map42
    rw [hPrefix42Reverse,hPrefix42,padded_scan_cons] at hh
    change (13%10+(8+1))::paddedScan K (13/10) 0
      ((13+exitCarry K.reverse 0)%10) 2=S++[4] at hh
    have hKZero : exitCarry K.reverse 0=0 := hImage42Reverse
    simpa only [hKZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨hSShape,hResidual42⟩ :=
    split_border_word S (paddedScan K 1 0 3 2) 12 4 (by decide) hCons42
  let S0 := S.tail
  let S1 := S.tail.tail
  have hSWord : S=12::S0 := hSShape
  have hCons42Following : 9::paddedScan (aligned R 1 1) 0 0 6 2=S0++[4] := by
    have hh := hResidual42
    change paddedScan (aligned T 0 1) 1 0 3 2=S0++[4] at hh
    rw [hImage42,padded_scan_cons] at hh
    simpa only [hImageRReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨hS0Shape,hResidual42Second⟩ :=
    split_border_word S0 (paddedScan (aligned R 1 1) 0 0 6 2) 9 4
      (by decide) hCons42Following
  have hS0Word : S0=9::S1 := hS0Shape
  have hSFull : S=12::9::S1 :=
    hSWord.trans (congrArg (fun X : List Nat => 12::X) hS0Word)
  have hK : bounded K := hLater.image42_bounded
  have hPrefixBound : bounded (13::K) := by
    intro n hn
    rcases List.mem_cons.mp hn with hHead | hTail
    · simpa only [hHead] using (by decide : (13 : Nat)≤18)
    · exact hK n hTail
  have hMap42 : paddedScan (13::K) 0 0 9 2=S++[4] := by
    have hh := hLater.map42
    rw [hPrefix42Reverse,hPrefix42] at hh
    simpa only [Nat.reduceAdd] using hh
  have hWholeReverse : exitCarry (13::K).reverse 0=1 := by
    simpa only [hPrefix42] using hPrefix42Reverse
  have hState43 : Terminal16State (S++[4,10]) 8 := by
    have hh := padded_terminal16_state (13::K) (S++[4]) 0 0 9 2 8
      hPrefixBound (by decide) (by decide) (by decide)
      (by simpa only [hWholeReverse,Nat.reduceAdd]) hMap42.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hState43Second : Terminal16State (S1++[4,10]) 5 := by
    have hh : Terminal16State (12::(S0++[4,10])) 8 := by
      simpa only [hSWord,List.cons_append] using hState43
    have hFirst : Terminal16State (S0++[4,10]) 4 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (S0++[4,10]) 8 12 hh (by decide) (by decide)
    have hSecond : Terminal16State (9::(S1++[4,10])) 4 := by
      simpa only [hS0Word,List.cons_append] using hFirst
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (S1++[4,10]) 4 9 hSecond (by decide) (by decide)
  have hS0 : bounded S0 := fun n hn => hLater.bounded43 n (List.mem_of_mem_tail hn)
  have hS1 : bounded S1 := fun n hn => hS0 n (List.mem_of_mem_tail hn)
  let sigma := exitCarry S0.reverse 0
  have hSigmaBit : sigma≤1 := exit_bound S0.reverse 0 (by decide)
    (fun n hn => hS0 n (List.mem_reverse.mp hn))
  have hRem12 : (12+sigma)%10=2+sigma := by omega
  have hAdd12 : 3+(2+sigma)=5+sigma := by omega
  have hImage44 : aligned S 1 0=(5+sigma)::aligned S0 1 0 := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hSWord).trans
      (aligned_cons 12 S0 1 0)
    change aligned S 1 0=(3+(12+sigma)%10)::aligned S0 1 0 at hh
    simpa only [hRem12,hAdd12] using hh
  have hImageS0 : bounded (aligned S0 1 0) := fun n hn =>
    hLater.image44_bounded n
      (by rw [hImage44]; exact List.mem_cons_of_mem (5+sigma) hn)
  let u44 := exitCarry (aligned S0 1 0).reverse 0
  have hu44 : u44≤1 := exit_bound (aligned S0 1 0).reverse 0 (by decide)
    (fun n hn => hImageS0 n (List.mem_reverse.mp hn))
  obtain ⟨_,hZero44,hHead44,hForward44,hPad44⟩ :=
    phase44_digit sigma u44 hSigmaBit hu44
  have hImage44Reverse : exitCarry (aligned S 1 0).reverse 0=0 := by
    simpa only [hImage44,List.reverse_cons,exit_append,exitCarry,u44] using hZero44
  have hCons44 : (8+sigma)::paddedScan (aligned S0 1 0) 0 0
      (5+sigma+u44) 8=L++[16] := by
    have hh := hLater.map44
    rw [hImage44Reverse,hImage44,padded_scan_cons] at hh
    change ((5+sigma)%10+(3+0))::paddedScan (aligned S0 1 0)
      ((5+sigma)/10) 0 ((5+sigma+u44)%10) 8=L++[16] at hh
    simpa only [Nat.add_zero,hHead44,hForward44,hPad44] using hh
  have hHeadDifferent44 : 8+sigma≠16 := by omega
  obtain ⟨hLShape,hResidual44⟩ :=
    split_border_word L (paddedScan (aligned S0 1 0) 0 0 (5+sigma+u44) 8)
      (8+sigma) 16 hHeadDifferent44 hCons44
  let L0 := L.tail
  have hLWord : L=(8+sigma)::L0 := hLShape
  have hL0 : bounded L0 := fun n hn => hLater.bounded45 n (List.mem_of_mem_tail hn)
  have hL0Bit : exitCarry L0.reverse 1≤1 := exit_bound L0.reverse 1 (by decide)
    (fun n hn => hL0 n (List.mem_reverse.mp hn))
  have hLZero : (8+sigma+exitCarry L0.reverse 1)/10=0 := by
    simpa only [hLWord,List.reverse_cons,exit_append,exitCarry] using hLater.target45_reverse
  have hPair44 := final_zero_pair sigma (exitCarry L0.reverse 1) hSigmaBit hL0Bit hLZero
  have hS1Bit : exitCarry S1.reverse 0≤1 := exit_bound S1.reverse 0 (by decide)
    (fun n hn => hS1 n (List.mem_reverse.mp hn))
  have hSigma : sigma=exitCarry S1.reverse 0 := by
    change exitCarry S0.reverse 0=exitCarry S1.reverse 0
    simpa only [hS0Word,List.reverse_cons,exit_append,exitCarry] using
      nine_bit (exitCarry S1.reverse 0) hS1Bit
  have hFinalPair : exitCarry S.tail.tail.reverse 0+exitCarry L.tail.reverse 1≤1 := by
    simpa only [hSigma] using hPair44
  exact {
    earlier := hEarlier
    later := hLater
    head35 := hFourteen
    following35_reverse := hFollowing
    following35_state := hStateC
    phase36_residual := hResidual36
    word37 := hZWord
    tail37_reverse := hZTailReverse
    word39 := hUWord
    tail39_reverse := hHReverse
    image40_tail_reverse := hImageHReverse
    following38 := ⟨e,f,v,F,heDef,hfDef,hvDef,he,hf,hv,hef,hHWord,hFMap,hRWord⟩
    coefficient40 := ha
    word41 := hTWord
    tail41_bounds := hRBounds
    reverse41 := hTReverse
    phase40_residual := hResidual40
    image42_word := hImage42
    image42_reverse := hImage42Reverse
    word43 := hSFull
    phase42_residual := hResidual42
    phase42_second_residual := hResidual42Second
    state43 := hState43
    state43_second := hState43Second
    image44_reverse := hImage44Reverse
    word45 := hLWord
    phase44_residual := hResidual44
    phase44_carry_pair := hFinalPair }

end B581DHighFourteenCompleteCoupling
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenCompleteCoupling.phase35_fourteen_phase43_twelve_nine
