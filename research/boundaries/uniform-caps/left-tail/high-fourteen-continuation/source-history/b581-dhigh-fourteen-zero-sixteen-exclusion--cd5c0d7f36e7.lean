import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenZeroPhaseFortyTwo
import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenPhaseFortyFourZero

/-! The complete phase38/40 maps exclude the high14 zero-port phase41 second16.
The remaining phase41 second15 fixes the actual phase44 image carry to1.
All complete parent records and arbitrary tails are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DHighFourteenCompleteCoupling B581DHighFourteenZeroPhaseFortyTwo
open B581DHighFourteenPhaseFortyFourZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFourteenZeroSixteenExclusion

private theorem phase40_nine_source_eleven
    (x c g u j : Nat) (hx : x≤12) (hc : c≤1) (hu : u≤1)
    (hSource : (x+c)/10=1)
    (hG : g=x%10+(x+c)%10) (hJ : j=(g+u)/10)
    (hOut : g%10+(7+j)=9) :
    x=11 ∧ c=0 ∧ j=0 := by
  have hx9 : 9≤x := by omega
  by_cases hNine : x=9
  · have hcOne : c=1 := by omega
    have hgNine : g=9 := by
      simpa only [hNine,hcOne,Nat.reduceAdd,Nat.reduceMod] using hG
    simp only [hgNine,Nat.reduceMod] at hOut
    omega
  · have hx10 : 10≤x := by omega
    have hFirst : x%10=x-10 := by omega
    have hSecond : (x+c)%10=x+c-10 := by omega
    have hg : g=2*x+c-20 := by
      rw [hFirst,hSecond] at hG
      omega
    have hg5 : g≤5 := by omega
    have hjZero : j=0 := by omega
    have hRem : g%10=g := by omega
    rw [hRem,hjZero] at hOut
    exact ⟨by omega,by omega,hjZero⟩

private theorem zero_reverse_ten_border_upper
    (A : List Nat) (hZero : exitCarry A.reverse 1=0) :
    (A++[10]).headD 0≤9 := by
  cases A with
  | nil =>
    have hh : (1 : Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hZero
    omega
  | cons x B =>
    have hh : (x+exitCarry B.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZero
    have hx : x≤9 := by omega
    simpa only [List.cons_append,List.headD_cons] using hx

private theorem phase40_state_nine_zero_output_impossible
    (y d g z k : Nat) (hy8 : 8≤y) (hd : d≤1) (hz : z≤1)
    (hSource : (y+d)/10=0)
    (hG : g=(y+1)%10+(y+d)%10) (hK : k=(g+z)/10)
    (hOut : g%10+(2+k)≤9) : False := by
  have hy9 : y≤9 := by omega
  by_cases hEight : y=8
  · have hRem : (8+d)%10=8+d := by omega
    have hg : g=17+d := by
      have hh := hG
      simp only [hEight,Nat.reduceAdd,Nat.reduceMod,hRem] at hh
      omega
    have hkOne : k=1 := by omega
    have hgRem : g%10=g-10 := by omega
    rw [hgRem,hkOne] at hOut
    omega
  · have hNine : y=9 := by omega
    have hdZero : d=0 := by omega
    have hgNine : g=9 := by
      simpa only [hNine,hdZero,Nat.reduceAdd,Nat.reduceMod] using hG
    simp only [hgNine,Nat.reduceMod] at hOut
    omega

/-- The complete phase38 terminal embedding and phase40 map contradict
the next zero reverse1 port forced by phase42 when the second coefficient is16.
No new nonempty premise or finite-tail restriction is used. -/
theorem phase41_sixteen_zero_following_impossible
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hZero : exitCarry S.tail.tail.reverse 0=0)
    (hSixteen : T.tail.headD 0=16) : False := by
  obtain ⟨hCut,hFOne,hTFull,hAZero,_,_,hMap40,_⟩ :=
    phase41_sixteen_forces_next_nine W V P Z U T S L a hData hZero hSixteen
  let E := Z.tail.tail
  let F := U.tail.tail
  let A := T.tail.tail.tail
  let I := aligned E 0 0
  have hFPort : exitCarry F.reverse 1=1 := hFOne
  have hEZero : exitCarry E.reverse 0=0 := hCut.following37_zero
  have hZWord : Z=10::5::E := hData.word37
  have hFiveZero : exitCarry (5::E).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hEZero,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImageFive : aligned (5::E) 1 0=11::I := by
    simpa only [hEZero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,I] using
      aligned_cons 5 E 1 0
  have hImageZ : aligned Z 1 0=1::11::I := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hZWord).trans
      (aligned_cons 10 (5::E) 1 0)
    simpa only [hFiveZero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hImageFive] using hh
  have hI : bounded I := fun n hn => hData.later.image38_bounded n
    (by rw [hImageZ]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 11 hn))
  let v := exitCarry I.reverse 0
  have hFMap : F=paddedScan I 1 0 (1+v) 8 := by
    change F=phase38Scan I 1 (1+v)
    exact hCut.map38
  have hStateF : Terminal16State (F++[16]) 2 := by
    have hh := padded_terminal16_state I F 1 0 (1+v) 8 2 hI
      (by decide) (by decide) (by decide) (by omega) hFMap
    simpa only [Nat.reduceAdd] using hh
  have hF : bounded F := fun n hn =>
    hData.later.bounded39 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hFNe : F≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (F++[16]) 2 hStateF).2
    simp only [hNil,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
    omega
  obtain ⟨x,B,hFWord⟩ := List.exists_cons_of_ne_nil hFNe
  have hx12 : x≤12 := by
    have hh := (terminal16_head_bounds (F++[16]) 2 hStateF).2
    simpa only [hFWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hB : bounded B := fun n hn =>
    hF n (by rw [hFWord]; exact List.mem_cons_of_mem x hn)
  let c := exitCarry B.reverse 1
  have hc : c≤1 := exit_bound B.reverse 1 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  have hSource : (x+c)/10=1 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry,c] using hFPort
  have hThreeZero : exitCarry (3::F).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hFPort,Nat.reduceAdd,Nat.reduceDiv]
  have hImageThree : aligned (3::F) 0 1=7::aligned F 0 1 := by
    simpa only [hFPort,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 3 F 0 1
  have hUWord : U=4::3::F := hCut.word39
  have hImageU : aligned U 1 1=9::7::aligned F 0 1 := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 1) hUWord).trans
      (aligned_cons 4 (3::F) 1 1)
    simpa only [hThreeZero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hImageThree] using hh
  have hImageF : bounded (aligned F 0 1) := fun n hn => hData.later.image40_bounded n
    (by rw [hImageU]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 7 hn))
  let g := x%10+(x+c)%10
  let K := aligned B (x/10) 1
  have hImageFWord : aligned F 0 1=g::K := by
    simpa only [Nat.add_zero] using
      (congrArg (fun X : List Nat => aligned X 0 1) hFWord).trans
        (aligned_cons x B 0 1)
  have hK : bounded K := fun n hn =>
    hImageF n (by rw [hImageFWord]; exact List.mem_cons_of_mem g hn)
  let u := exitCarry K.reverse 1
  have hu : u≤1 := exit_bound K.reverse 1 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  let j := exitCarry (aligned F 0 1).reverse 1
  have hJ : j=(g+u)/10 := by
    simp only [j,hImageFWord,List.reverse_cons,exit_append,exitCarry,u]
  have hGWord : T.tail.tail=9::A := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hTFull
  have hOut : g%10+(7+j)=9 := by
    have hFull : paddedScan (aligned F 0 1) 0 1 (7+j) 4=T.tail.tail++[10] := hMap40
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull
    rw [hImageFWord,padded_scan_cons,hGWord,List.cons_append] at hh
    simpa only [List.headD_cons,Nat.add_zero] using hh
  obtain ⟨hxEleven,hcZero,hjZero⟩ :=
    phase40_nine_source_eleven x c g u j hx12 hc hu hSource rfl hJ hOut
  have hFExact : F=11::B := by
    simpa only [hxEleven] using hFWord
  have hBZero : exitCarry B.reverse 1=0 := hcZero
  have hStateB : Terminal16State (B++[16]) 9 := by
    have hh : Terminal16State (11::(B++[16])) 2 := by
      simpa only [hFExact,List.cons_append] using hStateF
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (B++[16]) 2 11 hh (by decide) (by decide)
  have hBNe : B≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hBZero
    omega
  have hImageFExact : aligned F 0 1=2::aligned B 1 1 := by
    simpa only [hBZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 0 1) hFExact).trans
        (aligned_cons 11 B 0 1)
  have hImageB : bounded (aligned B 1 1) := fun n hn =>
    hImageF n (by rw [hImageFExact]; exact List.mem_cons_of_mem 2 hn)
  let k := exitCarry (aligned B 1 1).reverse 1
  have hk : k≤1 := exit_bound (aligned B 1 1).reverse 1 (by decide)
    (fun n hn => hImageB n (List.mem_reverse.mp hn))
  have hMapA : paddedScan (aligned B 1 1) 0 1 (2+k) 4=A++[10] := by
    have hh := hMap40
    change paddedScan (aligned F 0 1) 0 1 (7+j) 4=T.tail.tail++[10] at hh
    rw [hjZero,hImageFExact,padded_scan_cons,hGWord,List.cons_append] at hh
    have ht := congrArg List.tail hh
    change paddedScan (aligned B 1 1) 0 1 ((2+k)%10) 4=A++[10] at ht
    have hm : (2+k)%10=2+k := by omega
    simpa only [hm] using ht
  obtain ⟨y,D,hBWord⟩ := List.exists_cons_of_ne_nil hBNe
  have hy8 : 8≤y := by
    have hh := (terminal16_head_bounds (B++[16]) 9 hStateB).1
    simp only [hBWord,List.cons_append,List.headD_cons] at hh
    omega
  have hD : bounded D := fun n hn =>
    hB n (by rw [hBWord]; exact List.mem_cons_of_mem y hn)
  let d := exitCarry D.reverse 1
  have hd : d≤1 := exit_bound D.reverse 1 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  have hBSource : (y+d)/10=0 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry,d] using hBZero
  let gB := (y+1)%10+(y+d)%10
  let N := aligned D ((y+1)/10) 1
  have hImageBWord : aligned B 1 1=gB::N :=
    (congrArg (fun X : List Nat => aligned X 1 1) hBWord).trans
      (aligned_cons y D 1 1)
  have hN : bounded N := fun n hn =>
    hImageB n (by rw [hImageBWord]; exact List.mem_cons_of_mem gB hn)
  let z := exitCarry N.reverse 1
  have hz : z≤1 := exit_bound N.reverse 1 (by decide)
    (fun n hn => hN n (List.mem_reverse.mp hn))
  have hKExact : k=(gB+z)/10 := by
    simp only [k,hImageBWord,List.reverse_cons,exit_append,exitCarry,z]
  have hHeadA : gB%10+(2+k)=(A++[10]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMapA
    rw [hImageBWord,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero] using hh
  have hAUpper : gB%10+(2+k)≤9 := by
    rw [hHeadA]
    exact zero_reverse_ten_border_upper A hAZero
  exact phase40_state_nine_zero_output_impossible y d gB z k
    hy8 hd hz hBSource rfl hKExact hAUpper

/-- The SAME high14 zero following-port branch has phase41 second15.
Its complete prior record, zero phase38 following port, and full maps remain. -/
theorem phase43_zero_forces_phase41_fifteen
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hZero : exitCarry S.tail.tail.reverse 0=0) :
    ZeroFollowingData W V P Z U T S L a ∧
    exitCarry U.tail.tail.reverse 1=0 ∧
    T=12::15::T.tail.tail ∧
    S=12::9::(7+exitCarry T.tail.tail.reverse 1)::S.tail.tail.tail := by
  have hCut := phase43_zero_forces_phase37_following_zero
    W V P Z U T S L a hData hZero
  have hFifteen : T.tail.headD 0=15 := by
    rcases hCut.following41_cases with h15 | h16
    · exact h15
    · exact False.elim
        (phase41_sixteen_zero_following_impossible W V P Z U T S L a hData hZero h16)
  have hFZero : exitCarry U.tail.tail.reverse 1=0 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hCut.word41
    simp only [List.tail_cons,List.headD_cons] at hh
    rw [hFifteen] at hh
    omega
  refine ⟨hCut,hFZero,?_,?_⟩
  · simpa only [hFZero,Nat.add_zero] using hCut.word41
  · simpa only [hFZero,Nat.reduceMul,Nat.add_zero] using hCut.word43

/-- The now-forced phase43 third coefficient7/8 makes its actual phase44
aligned-image reverse0 carry1. The already-reviewed complete phase44
producer then fixes the phase45 prefix [8,15] and its zero following port. -/
theorem phase43_zero_forces_phase45_fifteen
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hZero : exitCarry S.tail.tail.reverse 0=0) :
    ZeroFollowingData W V P Z U T S L a ∧
    exitCarry U.tail.tail.reverse 1=0 ∧ T=12::15::T.tail.tail ∧
    exitCarry (aligned S.tail.tail 1 0).reverse 0=1 ∧
    L=8::15::L.tail.tail ∧
    exitCarry L.tail.tail.reverse 1=0 ∧ L.tail.tail≠[] ∧
    Terminal16State (L.tail++[16,16]) 5 ∧
    paddedScan (aligned S.tail.tail 1 0) 0 0 0 8=L.tail.tail++[16] := by
  obtain ⟨hCut,hFZero,hTWord,hSWord⟩ :=
    phase43_zero_forces_phase41_fifteen W V P Z U T S L a hData hZero
  obtain ⟨_,q,hqEq,hqBit,hLWord,hLReverse,hLState,hLMap,_,hIfOne⟩ :=
    phase43_following_zero_phase45_positive W V P Z U T S L a hData hZero
  let R := S.tail.tail
  let H := S.tail.tail.tail
  let b := exitCarry T.tail.tail.reverse 1
  let c := exitCarry H.reverse 0
  have hb : b≤1 := exit_bound T.tail.tail.reverse 1 (by decide)
    (fun n hn => hData.later.bounded41 n
      (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_reverse.mp hn))))
  have hc : c≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hData.later.bounded43 n
      (List.mem_of_mem_tail (List.mem_of_mem_tail
        (List.mem_of_mem_tail (List.mem_reverse.mp hn)))))
  have hRWord : R=(7+b)::H := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hSWord
  have hFirst : (7+b+1)%10=8+b := by omega
  have hSecond : (7+b+c)%10=7+b+c := by omega
  have hForward : (7+b+1)/10=0 := by omega
  have hImage : aligned R 1 0=(15+2*b+c)::aligned H 0 0 := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hRWord).trans
      (aligned_cons (7+b) H 1 0)
    change aligned R 1 0=((7+b+1)%10+(7+b+c)%10)::
      aligned H ((7+b+1)/10) 0 at hh
    rw [hFirst,hSecond,hForward] at hh
    have hSum : (8+b)+(7+b+c)=15+2*b+c := by omega
    simpa only [hSum] using hh
  have hQ : q=(15+2*b+c+exitCarry (aligned H 0 0).reverse 0)/10 := by
    change q=exitCarry (aligned R 1 0).reverse 0 at hqEq
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry] using hqEq
  have hqOne : q=1 := by omega
  obtain ⟨hYZero,hYNe⟩ := hIfOne hqOne
  refine ⟨hCut,hFZero,hTWord,hqEq.symm.trans hqOne,?_,hYZero,hYNe,hLState,?_⟩
  · simpa only [hqOne,Nat.reduceAdd] using hLWord
  · simpa only [hqOne,Nat.reduceAdd,Nat.reduceMod] using hLMap

end B581DHighFourteenZeroSixteenExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenZeroSixteenExclusion.phase41_sixteen_zero_following_impossible
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenZeroSixteenExclusion.phase43_zero_forces_phase41_fifteen
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenZeroSixteenExclusion.phase43_zero_forces_phase45_fifteen
