import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Follow the actual phase49 third12/fourth18 word through the complete
accepted phase50 map. The same phase51 tail has head13 or14 and reverse
inlet1 outlet1; the retained accepted rows then force phase53 third18.
The complete Leading trace survives. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenTwelveEighteenFollowing

theorem seven_eight_twelve_eighteen_following
    (Q : Nat → List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hTwelve : (Q 49).tail.tail.headD 0=12)
    (hEighteen : (Q 49).tail.tail.tail.headD 0=18) :
    SevenEightLeadingTrace Q ∧
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 ∧
      (Q 50).tail.tail.headD 0=5 ∧
      (Q 51).tail.tail.headD 0=13 ∧
      ((Q 51).tail.tail.tail.headD 0=13 ∨
        (Q 51).tail.tail.tail.headD 0=14) ∧
      exitCarry (Q 51).tail.tail.tail.reverse 1=1 ∧
      (Q 53).tail.tail.headD 0=18 := by
  have hKeep := hLeading
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  have hr12 : r=12 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hTwelve
  have hThead : T.headD 0=18 := by
    simpa only [h49,List.tail_cons] using hEighteen
  obtain ⟨e,S,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have he18 : e=18 := by
    simpa only [hTword,List.headD_cons] using hThead
  subst e
  have hS : bounded S := fun a ha => hT a
    (by rw [hTword]; exact List.mem_cons_of_mem 18 ha)
  let c := exitCarry S.reverse 0
  have hc : c≤1 := exit_bound S.reverse 0 (by decide)
    (fun a ha => hS a (List.mem_reverse.mp ha))
  have hTr : exitCarry T.reverse 0=1 := by
    simp only [hTword,List.reverse_cons,exit_append,exitCarry]
    change (18+c)/10=1
    omega
  have hx5 : x=5 := by
    simpa only [hr12,hTr,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hx
  have hU13 : U.headD 0=13 := by
    simpa only [hx5,Nat.reduceAdd] using hUhead
  let G := aligned S 1 0
  have hcmod : (18+c)%10=8+c := by omega
  have hBword : B=(17+c)::G := by
    rw [hBdef,hTword,aligned_cons]
    change (9+(18+c)%10)::G=(17+c)::G
    rw [hcmod]
    congr 1
    omega
  have hG : bounded G := fun a ha => hB a
    (by rw [hBword]; exact List.mem_cons_of_mem (17+c) ha)
  have hGr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hBr : exitCarry B.reverse 0=1 := by
    simp only [hBword,List.reverse_cons,exit_append,exitCarry]
    omega
  obtain ⟨u,A,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hu13 : u=13 := by
    simpa only [hUword,List.headD_cons] using hU13
  subst u
  have hEr5 : exitCarry (5::B).reverse 0=0 := by
    simpa only [hx5] using hEr
  have hInner :
      eightPhase50Inner (5::B)=13::paddedScan B 0 0 6 8 := by
    change paddedScan (5::B) 1 0
      (7+exitCarry (5::B).reverse 0) 8=13::paddedScan B 0 0 6 8
    rw [hEr5,padded_scan_cons]
    simp only [hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hInnerMap :
      13::paddedScan B 0 0 6 8=13::(A++[16]) := by
    simpa only [hx5,hUword,hInner,List.cons_append] using hCut50
  have hCut : paddedScan B 0 0 6 8=A++[16] :=
    (List.cons.inj hInnerMap).2
  have hAne : A≠[] := by
    intro hn
    have hl := congrArg List.length hCut
    simp only [padded_scan_length,hBword,hn,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hA : bounded A := fun a ha => hU a
    (by rw [hUword]; exact List.mem_cons_of_mem 13 ha)
  obtain ⟨a,C,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hC : bounded C := fun b hb => hA b
    (by rw [hAword]; exact List.mem_cons_of_mem a hb)
  have hCport : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun b hb => hC b (List.mem_reverse.mp hb))
  have hBmod : (17+c)%10=7+c := by omega
  have hAhead : 7+c+6=a := by
    have hh := congrArg (fun D : List Nat => D.headD 0) hCut
    simpa only [hBword,padded_scan_cons,Nat.add_zero,hBmod,
      hAword,List.cons_append,List.headD_cons] using hh
  have hAcases : a=13 ∨ a=14 := by omega
  have hAr : exitCarry A.reverse 1=1 := by
    simp only [hAword,List.reverse_cons,exit_append,exitCarry]
    omega
  have hUtail : exitCarry U.tail.reverse 1=1 := by
    simpa only [hUword,List.tail_cons] using hAr
  have hV18 : V.headD 0=18 := by
    rcases hRows with h10 | h11a | h11b | h11c | h11d |
      h12a | h12b | h12c | h12d | h13
    all_goals omega
  refine ⟨hKeep,?_,?_,?_,?_,?_,?_⟩
  · simpa only [h49,List.tail_cons] using hTr
  · simpa only [h50,List.tail_cons,List.headD_cons] using hx5
  · simpa only [h51,List.tail_cons] using hU13
  · simpa only [h51,hUword,hAword,List.tail_cons,List.headD_cons] using hAcases
  · simpa only [h51,List.tail_cons] using hUtail
  · simpa only [h53,List.tail_cons] using hV18

#print axioms seven_eight_twelve_eighteen_following
end B581U9SevenTwelveEighteenFollowing
end UniformCapLeftTailDynamics
