import P196.UniformCapLeftTailDynamics.RootEightB581DHighFifteenElevenFollowingZero
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveElevenTwelveFollowing

/-! The complete high14 zero branch through the existing phase50/52 supplier.
The phase47/49 following-port exclusion forces the SAME phase51 following
reverse carry to1, hence exact phase52/53 prefixes18/16.
All earlier maps and the literal terminal [10,13] remain retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581DHighFourteenPhaseFortySixFortyEightCut
open B581DHighFifteenElevenFollowingZero
open B581U9SevenTwelveElevenTwelveFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighElevenFollowingFiftyTwoCut

structure ZeroHighFiftyTwoData (Q : Nat → List Nat)
    (V J E : List Nat) : Prop where
  earlier : FifteenElevenLateData Q
  following : TwelveElevenTwelveTrace Q
  word51 : Q 51=[7,14,13,8]++V
  word52 : Q 52=[15,9,7,18]++J
  word53 : Q 53=[9,5,17,16]++E
  following51_nonempty : V≠[]
  following51_lower : 10≤V.headD 0
  following51_upper : V.headD 0≤13
  following51_reverse : exitCarry V.reverse 1=1
  image52 : J=aligned V 0 1
  image52_bound : bounded J
  phase52_residual :
    paddedScan J 1 1 (8+exitCarry J.reverse 1) 4=E++[10]
  following53_nonempty : E≠[]
  following53_state : Terminal16State (E++[10,13]) 9

abbrev ZeroHighFiftyTwoTrace (Q : Nat → List Nat) : Prop :=
  ∃ V J E, ZeroHighFiftyTwoData Q V J E

theorem phase49_eleven_full_following_sixteen
    (Q : Nat → List Nat) (hLate : FifteenElevenLateData Q)
    (hFollowing : TwelveElevenTwelveTrace Q) :
    ZeroHighFiftyTwoTrace Q := by
  have hKeep := hFollowing
  obtain ⟨a49,b50,c49,d51,a51,z51,S,G,A,I,C,hCut⟩ := hFollowing
  let K := ((Q 47).drop 3).tail.tail
  let H := ((Q 49).drop 3).tail.tail
  let k := exitCarry K.reverse 1
  let h := exitCarry H.reverse 0
  have hk : k≤1 := hLate.following47_bit
  have hH : bounded H := fun n hn =>
    hLate.earlier.target49_bounded n
      (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hh : h≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hKH : k+h≤1 := by
    by_cases hk0 : k=0
    · omega
    · have hk1 : k=1 := by omega
      have hOne := phase47_following_positive_forces_phase49_following_zero
        Q hLate hk1
      have hh0 : h=0 := hOne.following49_reverse
      omega
  have hQ49 : Q 49=[7,8,12,11,3+k]++H := by
    have hx := hLate.earlier.word49
    rw [hLate.word49] at hx
    simpa only [List.cons_append,List.nil_append] using hx
  have hSWord : S=(3+k)::H := by
    have hx := hCut.canonical_source
    rw [hQ49] at hx
    simpa only [List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hx
  have ha49 : a49=11 := by
    have hx := hCut.source_cell
    rw [hQ49] at hx
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] using hx
  have hc49 : c49=0 := by
    have hx := hCut.source_bit_actual
    rw [hSWord,List.reverse_cons,exit_append] at hx
    change c49=(3+k+h)/10 at hx
    omega
  have hb50 : b50=3 := by
    have hx := hCut.image_relation
    rw [ha49,hc49] at hx
    omega
  have ha51 : a51=8 := by
    have hx := hCut.target_relation
    rw [hb50] at hx
    omega
  have hz51 : z51=0 := by
    rcases hCut.head_cases with hEleven | hTwelve
    · exact hEleven.2.2.1.mpr (Or.inl hc49)
    · have hBad : (11 : Nat)=12 := ha49.symm.trans hTwelve.1
      omega
  have hGDef : G=aligned S 1 0 := by
    simpa only [ha49,aligned_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv] using
      (congrArg List.tail hCut.image_word).symm
  let g := 7+2*k+h
  let F := aligned H 0 0
  have hDiv : (3+k+1)/10=0 := by omega
  have hScalar : (3+k+1)%10+(3+k+h)%10=g := by
    dsimp only [g]
    omega
  have hGWord : G=g::F := by
    rw [hGDef,hSWord,aligned_cons]
    change ((3+k+1)%10+(3+k+h)%10)::
      aligned H ((3+k+1)/10) 0=g::F
    rw [hDiv,hScalar]
  have hGLower : 7≤g := by dsimp only [g]; omega
  have hGUpper : g≤9 := by dsimp only [g]; omega
  have hGMod : g%10=g := by omega
  let w := exitCarry G.reverse 0
  have hw : w≤1 := exit_bound G.reverse 0 (by decide)
    (fun n hn => hCut.image_bound n (List.mem_reverse.mp hn))
  obtain ⟨a,V,hAWord0⟩ := List.exists_cons_of_ne_nil hCut.target_nonempty
  have ha8 : a=8 := by
    have hx := hCut.target_cell
    have hCanonical : A=(Q 51).drop 3 := hCut.canonical_target
    have hAHead : A.headD 0=a51 :=
      (congrArg (fun X : List Nat => X.headD 0) hCanonical).trans hx.symm
    simpa only [hAWord0,List.headD_cons,ha51] using hAHead
  have hAWord : A=8::V := hAWord0.trans
    (congrArg (fun n : Nat => n::V) ha8)
  have hV : bounded V := fun n hn =>
    hCut.target_bound n (by rw [hAWord]; exact List.mem_cons_of_mem 8 hn)
  have hMap50 : paddedScan G 0 0 (3+w) 8=V++[16] := by
    simpa only [hb50,hAWord,List.tail_cons] using hCut.phase50_tail
  have hVNonempty : V≠[] := by
    intro hNil
    have hl := congrArg List.length hMap50
    simp only [padded_scan_length,hGWord,hNil,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨v,R,hVWord⟩ := List.exists_cons_of_ne_nil hVNonempty
  have hVHead : g+3+w=v := by
    have hx := congrArg (fun X : List Nat => X.headD 0) hMap50
    rw [hGWord,padded_scan_cons,hVWord] at hx
    have hEq : g+(3+w)=v := by
      simpa only [Nat.add_zero,hGMod,List.cons_append,List.headD_cons] using hx
    omega
  have hvLo : 10≤v := by omega
  have hvHi : v≤13 := by omega
  have hR : bounded R := fun n hn =>
    hV n (by rw [hVWord]; exact List.mem_cons_of_mem v hn)
  have hRBit : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (fun n hn => hR n (List.mem_reverse.mp hn))
  have hReverse : exitCarry V.reverse 1=1 := by
    rw [hVWord,List.reverse_cons,exit_append]
    change (v+exitCarry R.reverse 1)/10=1
    omega
  let J := aligned V 0 1
  have hIWord : I=18::J := by
    rw [hCut.next_image_word,hAWord,aligned_cons]
    change ((8+1)%10+(8+exitCarry V.reverse 1)%10)::
      aligned V ((8+1)/10) 1=18::J
    simp only [hReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJ : bounded J := fun n hn =>
    hCut.next_image_bound n
      (by rw [hIWord]; exact List.mem_cons_of_mem 18 hn)
  let q := exitCarry J.reverse 1
  have hq : q≤1 := exit_bound J.reverse 1 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hIReverse : exitCarry I.reverse 1=1 := by
    rw [hIWord,List.reverse_cons,exit_append]
    change (18+q)/10=1
    omega
  have hMap52 : paddedScan I 0 1 8 4=C++[10] := by
    simpa only [hz51,hIReverse,Nat.reduceAdd] using hCut.phase52_tail
  have hCNonempty : C≠[] := by
    intro hNil
    have hl := congrArg List.length hMap52
    simp only [padded_scan_length,hIWord,hNil,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨c,E,hCWord0⟩ := List.exists_cons_of_ne_nil hCNonempty
  have hc16 : c=16 := by
    have hx := congrArg (fun X : List Nat => X.headD 0) hMap52
    rw [hIWord,padded_scan_cons,hCWord0] at hx
    have hEq : (16 : Nat)=c := by
      simpa only [Nat.reduceAdd,Nat.reduceMod,List.cons_append,
        List.headD_cons] using hx
    exact hEq.symm
  have hCWord : C=16::E := hCWord0.trans
    (congrArg (fun n : Nat => n::E) hc16)
  have hTail52 : paddedScan J 1 1 (8+q) 4=E++[10] := by
    have hx := congrArg List.tail hMap52
    rw [hIWord,padded_scan_cons,hCWord] at hx
    simp only [List.cons_append,List.tail_cons] at hx
    change paddedScan J ((18+0)/10) 1 ((18+q)%10) 4=E++[10] at hx
    have hMod : (18+q)%10=8+q := by omega
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using hx
  have hCState : Terminal16State (C++[10,13]) 7 := by
    simpa only [hz51,Nat.add_zero] using hCut.next_target_state
  have hEState : Terminal16State (E++[10,13]) 9 := by
    have hx : Terminal16State (16::(E++[10,13])) 7 := by
      simpa only [hCWord,List.cons_append] using hCState
    have hy := terminal16_normal_step (E++[10,13]) 7 16 hx
      (by decide) (by decide)
    simpa only [Nat.reduceSub] using hy
  have hENonempty : E≠[] := by
    intro hNil
    have hNilState : Terminal16State [10,13] 9 := by
      simpa only [hNil,List.nil_append] using hEState
    have hThirteen := terminal16_normal_step [13] 9 10 hNilState
      (by decide) (by decide)
    have hOne : Terminal16State [13] 1 := by
      simpa only [Nat.reduceSub] using hThirteen
    have hBad := (terminal16_head_bounds [13] 1 hOne).2
    simp only [List.cons_append,List.headD_cons,Nat.reduceAdd] at hBad
    omega
  refine ⟨V,J,E,{
    earlier := hLate
    following := hKeep
    word51 := ?_
    word52 := ?_
    word53 := ?_
    following51_nonempty := hVNonempty
    following51_lower := ?_
    following51_upper := ?_
    following51_reverse := hReverse
    image52 := rfl
    image52_bound := hJ
    phase52_residual := hTail52
    following53_nonempty := hENonempty
    following53_state := hEState }⟩
  · simpa only [hAWord,List.cons_append,List.nil_append] using hCut.word51
  · simpa only [hz51,hIWord,Nat.add_zero,
      List.cons_append,List.nil_append] using hCut.word52
  · simpa only [hz51,hCWord,Nat.add_zero,
      List.cons_append,List.nil_append] using hCut.word53
  · simpa only [hVWord,List.headD_cons] using hvLo
  · simpa only [hVWord,List.headD_cons] using hvHi

end B581DHighElevenFollowingFiftyTwoCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighElevenFollowingFiftyTwoCut.phase49_eleven_full_following_sixteen
