import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The actual third12/fourth11-or12 words retain their complete phase50/52
tails. The low phase50 image port is zero, so its next pad is5.
No original orbit or following carry hypothesis is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenTwelveElevenTwelveFollowing

structure TwelveElevenTwelveCut
    (Q : Nat → List Nat) (S G A J C : List Nat)
    (k b c d a z : Nat) : Prop where
  word49 : Q 49=[7,8,12,k]++S
  word50 : Q 50=[15,17,5,b]++G
  word51 : Q 51=[7,14,13]++A
  word52 : Q 52=[15,9,7+z]++J
  word53 : Q 53=[9,5,17+z]++C
  canonical_source : S=(Q 49).drop 4
  canonical_image : G=(Q 50).drop 4
  canonical_target : A=(Q 51).drop 3
  canonical_next_image : J=(Q 52).drop 3
  canonical_next_target : C=(Q 53).drop 3
  source_cell : k=((Q 49).drop 3).headD 0
  image_cell : b=((Q 50).drop 3).headD 0
  target_cell : a=((Q 51).drop 3).headD 0
  source_bound : bounded S
  image_bound : bounded G
  target_bound : bounded A
  next_image_bound : bounded J
  next_target_bound : bounded C
  source_nonempty : S≠[]
  target_nonempty : A≠[]
  source_lower : 11≤k
  source_upper : k≤12
  source_bit : c≤1
  target_tail_bit : d≤1
  target_bit : z≤1
  source_bit_actual : c=exitCarry S.reverse 0
  target_tail_bit_actual : d=exitCarry A.tail.reverse 1
  target_bit_actual : z=exitCarry A.reverse 1
  source_forward : exitCarry S 1=0
  image_relation : b+19=2*k+c
  image_lower : 3≤b
  image_upper : b≤6
  target_relation : a=b+5
  image_word : aligned (k::S) 1 0=b::G
  next_image_word : J=aligned A 1 1
  source_reverse : exitCarry (k::S).reverse 0=1
  image_reverse : exitCarry (b::G).reverse 0=0
  phase50 : paddedScan (b::G) 0 0 5 8=A++[16]
  phase50_tail : paddedScan G 0 0
    (b+exitCarry G.reverse 0) 8=A.tail++[16]
  target_state : Terminal16State (A++[16,16]) 5
  target_tail_state : Terminal16State (A.tail++[16,16]) (a-5)
  phase52_tail : paddedScan J 0 1
    (7+z+exitCarry J.reverse 1) 4=C++[10]
  next_target_state : Terminal16State (C++[10,13]) (7+z)
  head_cases :
    (k=11 ∧ a=8+c ∧
      (z=0 ↔ c=0 ∨ d=0) ∧
      (z=1 ↔ c=1 ∧ d=1)) ∨
    (k=12 ∧ a=10+c ∧ z=1)

abbrev TwelveElevenTwelveTrace (Q : Nat → List Nat) : Prop :=
  ∃ (k b c d a z : Nat) (S G A J C : List Nat),
    TwelveElevenTwelveCut Q S G A J C k b c d a z

theorem seven_eight_twelve_eleven_twelve_following
    (Q : Nat → List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hTwelve : (Q 49).tail.tail.headD 0=12)
    (hLower : 11≤(Q 49).tail.tail.tail.headD 0)
    (hUpper : (Q 49).tail.tail.tail.headD 0≤12) :
    SevenEightLeadingTrace Q ∧ TwelveElevenTwelveTrace Q := by
  have hKeep := hLeading
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  clear hRows
  have hr12 : r=12 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hTwelve
  obtain ⟨k,S,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hklo : 11≤k := by
    simpa only [h49,hTword,List.tail_cons,List.headD_cons] using hLower
  have hkhi : k≤12 := by
    simpa only [h49,hTword,List.tail_cons,List.headD_cons] using hUpper
  have hS : bounded S := fun e he => hT e
    (by rw [hTword]; exact List.mem_cons_of_mem k he)
  let c := exitCarry S.reverse 0
  have hc : c≤1 := exit_bound S.reverse 0 (by decide)
    (fun e he => hS e (List.mem_reverse.mp he))
  have hKQuot : (k+1)/10=1 := by omega
  have hTr : exitCarry T.reverse 0=1 := by
    simp only [hTword,List.reverse_cons,exit_append,exitCarry]
    change (k+c)/10=1
    omega
  have hSf : exitCarry S 1=0 := by
    simpa only [hTword,exitCarry,hKQuot] using hTf
  have hSne : S≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by simpa only [hNil,exitCarry] using hSf
    exact (by decide : ¬(1 : Nat)=0) hBad
  have hx5 : x=5 := by
    simpa only [hr12,hTr,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hx
  have hU13 : U.headD 0=13 := by
    simpa only [hx5,Nat.reduceAdd] using hUhead
  let b := (k+1)%10+(k+c)%10
  let G := aligned S 1 0
  have hBeq : b+19=2*k+c := by
    dsimp only [b]
    omega
  have hBlo : 3≤b := by omega
  have hBhi : b≤6 := by omega
  have hBword : B=b::G := by
    have hh := hBdef.trans
      ((congrArg (fun L : List Nat => aligned L 1 0) hTword).trans
        (aligned_cons k S 1 0))
    simpa only [b,G,c,hKQuot] using hh
  have hG : bounded G := fun e he => hB e
    (by rw [hBword]; exact List.mem_cons_of_mem b he)
  let v := exitCarry G.reverse 0
  have hv : v≤1 := exit_bound G.reverse 0 (by decide)
    (fun e he => hG e (List.mem_reverse.mp he))
  have hBr : exitCarry B.reverse 0=0 := by
    simp only [hBword,List.reverse_cons,exit_append,exitCarry]
    change (b+v)/10=0
    omega
  obtain ⟨u,A,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hu13 : u=13 := by
    simpa only [hUword,List.headD_cons] using hU13
  subst u
  have hEr5 : exitCarry (5::B).reverse 0=0 := by
    simpa only [hx5] using hEr
  have hInner :
      eightPhase50Inner (5::B)=13::paddedScan B 0 0 5 8 := by
    change paddedScan (5::B) 1 0
      (7+exitCarry (5::B).reverse 0) 8=13::paddedScan B 0 0 5 8
    rw [hEr5,padded_scan_cons]
    simp only [hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hInnerMap :
      13::paddedScan B 0 0 5 8=13::(A++[16]) := by
    simpa only [hx5,hUword,hInner,List.cons_append] using hCut50
  have hCut : paddedScan B 0 0 5 8=A++[16] :=
    (List.cons.inj hInnerMap).2
  have hAne : A≠[] := by
    intro hNil
    have hl := congrArg List.length hCut
    simp only [padded_scan_length,hBword,hNil,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hA : bounded A := fun e he => hU e
    (by rw [hUword]; exact List.mem_cons_of_mem 13 he)
  obtain ⟨a,E,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hE : bounded E := fun e he => hA e
    (by rw [hAword]; exact List.mem_cons_of_mem a he)
  let d := exitCarry E.reverse 1
  have hd : d≤1 := exit_bound E.reverse 1 (by decide)
    (fun e he => hE e (List.mem_reverse.mp he))
  let z := exitCarry A.reverse 1
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun e he => hA e (List.mem_reverse.mp he))
  have hAr : z=(a+d)/10 := by
    simp only [z,hAword,List.reverse_cons,exit_append,exitCarry,d]
  have hBMod : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hAhead : b+5=a := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [hBword,padded_scan_cons,Nat.add_zero,hBMod,
      hAword,List.cons_append,List.headD_cons] using hh
  have hAeq : a=b+5 := hAhead.symm
  have hATail : A.tail=E := by simp only [hAword,List.tail_cons]
  have hDActual : d=exitCarry A.tail.reverse 1 := by
    simp only [hATail,d]
  have hTailCut : paddedScan G 0 0 (b+v) 8=E++[16] := by
    have hh := congrArg List.tail hCut
    have hDiv : b/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (b+v)%10=b+v := Nat.mod_eq_of_lt (by omega)
    simp only [hBword,hAword,padded_scan_cons,Nat.add_zero,
      List.cons_append,List.tail_cons] at hh
    change paddedScan G (b/10) 0 ((b+v)%10) 8=E++[16] at hh
    simpa only [hDiv,hMod] using hh
  have hEmbedded := padded_terminal16_state B (A++[16]) 0 0 5 8 5
    hB (by decide) (by decide) (by decide)
    (by simp only [hBr,Nat.add_zero]) hCut.symm
  have hAState : Terminal16State (A++[16,16]) 5 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbedded
  have hTailState : Terminal16State (E++[16,16]) (a-5) := by
    have hh : Terminal16State (a::(E++[16,16])) 5 := by
      simpa only [hAword,List.cons_append] using hAState
    exact terminal16_normal_step (E++[16,16]) 5 a hh
      (by omega) (by omega)
  let J := aligned A 1 1
  have h13Mod : (13+z)%10=3+z := by omega
  have hFword : F=(7+z)::J := by
    rw [hFdef,hUword,aligned_cons]
    change (4+(13+z)%10)::J=(7+z)::J
    rw [h13Mod]
    congr 1
    omega
  have hJ : bounded J := fun e he => hF e
    (by rw [hFword]; exact List.mem_cons_of_mem (7+z) he)
  let q := exitCarry J.reverse 1
  have hq : q≤1 := exit_bound J.reverse 1 (by decide)
    (fun e he => hJ e (List.mem_reverse.mp he))
  have hFCell : F.headD 0=7+z := by
    simp only [hFword,List.headD_cons]
  have hSmallMod : (7+z+1)%10=8+z := by omega
  have hVFollowing : V.headD 0=17+z := by
    rw [hFCell,hSmallMod] at hVhead
    omega
  obtain ⟨w,C,hVword⟩ := List.exists_cons_of_ne_nil hVne
  have hwEq : w=17+z := by
    simpa only [hVword,List.headD_cons] using hVFollowing
  have hVform : V=(17+z)::C :=
    hVword.trans (congrArg (fun e : Nat => e::C) hwEq)
  have hC : bounded C := fun e he => hV e
    (by rw [hVform]; exact List.mem_cons_of_mem (17+z) he)
  have h52Whole : paddedScan F 1 1 9 4=V++[10] := hCut52
  have h52Tail : paddedScan J 0 1 (7+z+q) 4=C++[10] := by
    have hh := congrArg List.tail h52Whole
    have hDiv : (7+z+1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (7+z+q)%10=7+z+q := Nat.mod_eq_of_lt (by omega)
    simp only [hFword,hVform,padded_scan_cons,
      List.cons_append,List.tail_cons] at hh
    change paddedScan J ((7+z+1)/10) 1 ((7+z+q)%10) 4=C++[10] at hh
    simpa only [hDiv,hMod] using hh
  have hNextEmbedded := padded_terminal16_state J (C++[10]) 0 1
    (7+z+q) 4 (7+z) hJ (by decide) (by decide) (by decide)
    (by simp only [Nat.add_zero,q]) h52Tail.symm
  have hCState : Terminal16State (C++[10,13]) (7+z) := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hNextEmbedded
  have hCases :
      (k=11 ∧ a=8+c ∧
        (z=0 ↔ c=0 ∨ d=0) ∧ (z=1 ↔ c=1 ∧ d=1)) ∨
      (k=12 ∧ a=10+c ∧ z=1) := by
    have hkCases : k=11 ∨ k=12 := by omega
    rcases hkCases with hk11|hk12
    · have ha8 : a=8+c := by omega
      have hZero : z=0 ↔ c=0 ∨ d=0 := by omega
      have hOne : z=1 ↔ c=1 ∧ d=1 := by omega
      exact Or.inl ⟨hk11,ha8,hZero,hOne⟩
    · have ha10 : a=10+c := by omega
      have hOne : z=1 := by omega
      exact Or.inr ⟨hk12,ha10,hOne⟩
  have h49word : Q 49=[7,8,12,k]++S := by
    simpa only [hr12,hTword,List.cons_append,List.nil_append] using h49
  have h50word : Q 50=[15,17,5,b]++G := by
    simpa only [hx5,hBword,List.cons_append,List.nil_append] using h50
  have h51word : Q 51=[7,14,13]++A := by
    simpa only [hUword,List.cons_append,List.nil_append] using h51
  have h52word : Q 52=[15,9,7+z]++J := by
    simpa only [hFword,List.cons_append,List.nil_append] using h52
  have h53word : Q 53=[9,5,17+z]++C := by
    simpa only [hVform,List.cons_append,List.nil_append] using h53
  have hKCanonical : k=((Q 49).drop 3).headD 0 :=
    (congrArg (fun L : List Nat => (L.drop 3).headD 0) h49word).symm
  have hBCanonical : b=((Q 50).drop 3).headD 0 :=
    (congrArg (fun L : List Nat => (L.drop 3).headD 0) h50word).symm
  have hACanonical : A=(Q 51).drop 3 :=
    (congrArg (fun L : List Nat => L.drop 3) h51word).symm
  have hACellCanonical : a=((Q 51).drop 3).headD 0 := by
    have hCell : A.headD 0=a := by simp only [hAword,List.headD_cons]
    exact hCell.symm.trans (congrArg (fun L : List Nat => L.headD 0) hACanonical)
  refine ⟨hKeep,k,b,c,d,a,z,S,G,A,J,C,{
    word49 := h49word
    word50 := h50word
    word51 := h51word
    word52 := h52word
    word53 := h53word
    canonical_source := ?_
    canonical_image := ?_
    canonical_target := hACanonical
    canonical_next_image := ?_
    canonical_next_target := ?_
    source_cell := hKCanonical
    image_cell := hBCanonical
    target_cell := hACellCanonical
    source_bound := hS
    image_bound := hG
    target_bound := hA
    next_image_bound := hJ
    next_target_bound := hC
    source_nonempty := hSne
    target_nonempty := hAne
    source_lower := hklo
    source_upper := hkhi
    source_bit := hc
    target_tail_bit := hd
    target_bit := hz
    source_bit_actual := rfl
    target_tail_bit_actual := hDActual
    target_bit_actual := rfl
    source_forward := hSf
    image_relation := hBeq
    image_lower := hBlo
    image_upper := hBhi
    target_relation := hAeq
    image_word := ?_
    next_image_word := rfl
    source_reverse := ?_
    image_reverse := ?_
    phase50 := ?_
    phase50_tail := ?_
    target_state := hAState
    target_tail_state := ?_
    phase52_tail := h52Tail
    next_target_state := hCState
    head_cases := hCases }⟩
  · exact (congrArg (fun L : List Nat => L.drop 4) h49word).symm
  · exact (congrArg (fun L : List Nat => L.drop 4) h50word).symm
  · exact (congrArg (fun L : List Nat => L.drop 3) h52word).symm
  · exact (congrArg (fun L : List Nat => L.drop 3) h53word).symm
  · simpa only [hTword,hBword] using hBdef.symm
  · simpa only [hTword] using hTr
  · simpa only [hBword] using hBr
  · simpa only [hBword] using hCut
  · simpa only [hATail] using hTailCut
  · simpa only [hATail] using hTailState

#print axioms seven_eight_twelve_eleven_twelve_following
end B581U9SevenTwelveElevenTwelveFollowing
end UniformCapLeftTailDynamics
