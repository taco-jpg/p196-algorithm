import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortyTwoPreimages

/-! Complete earlier preimages of the surviving head7 opening rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenPhaseFortyTwoPreimages
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenPreimages

def SevenSevenPhase42Rows (l c t n r : Nat) : Prop :=
  (l=9 ∧ c=6 ∧ t=0 ∧ n=12 ∧ r=1) ∨
  (l=10 ∧ c=6 ∧ t=1 ∧ n=13 ∧ r=1) ∨
  (l=11 ∧ c=7 ∧ t=0 ∧ n=14 ∧ r=1) ∨
  (l=14 ∧ c=4 ∧ t=0 ∧ n=8 ∧ r=0) ∨
  (l=14 ∧ c=8 ∧ t=1 ∧ n=17 ∧ r=1) ∨
  (l=15 ∧ c=9 ∧ t=0 ∧ n=18 ∧ r=1)

private theorem phase42_head7_scalar (l c t n v r : Nat)
    (hc4 : 4≤c) (ht : t≤1) (hv : v≤1)
    (hcr : (c+t)/10=0)
    (hn : n=c%10+(c+t)%10)
    (hr : r=(n+v)/10)
    (hhead : (n+1)%10+5+r=l)
    (hl : l=9 ∨ l=10 ∨ l=11 ∨ l=14 ∨ l=15) :
    SevenSevenPhase42Rows l c t n r := by
  have hct : c+t≤9 := by omega
  have hcm : c%10=c := by omega
  have hctm : (c+t)%10=c+t := by omega
  have hnlinear : n=c+c+t := by omega
  have hn8 : 8≤n := by omega
  have hn18 : n≤18 := by omega
  by_cases hnlow : n<9
  · have hnval : n=8 := by omega
    have hcval : c=4 := by omega
    have htval : t=0 := by omega
    have hrval : r=0 := by omega
    have hlval : l=14 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hlval,hcval,htval,hnval,hrval⟩)))
  · have hn10 : 10≤n := by
      by_cases hnot : 10≤n
      · exact hnot
      · have hn9 : n=9 := by omega
        have hr1 : r≤1 := by omega
        have hh : 5+r=l := by
          simpa only [hn9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hhead
        omega
    have hr1 : r=1 := by omega
    have hnm : (n+1)%10+10=n+1 := by omega
    have hlrel : l+3=n := by omega
    unfold SevenSevenPhase42Rows
    rcases hl with h9 | h10 | h11 | h14 | h15 <;> omega

abbrev SevenSevenPhase42PreimageTrace (C N L : List Nat) : Prop :=
  ∃ c D n A l R,
    C=c::D ∧ N=n::A ∧ L=l::R ∧
    bounded D ∧ bounded A ∧ bounded R ∧
    D≠[] ∧ A≠[] ∧ R≠[] ∧
    exitCarry D 0=1 ∧ A=aligned D 0 1 ∧
    A.length=D.length ∧ R.length=A.length ∧
    n=c+c+exitCarry D.reverse 1 ∧
    phase42AfterFifteen N=L++[4] ∧
    phase42AfterHead n A=R++[4] ∧
    SevenSevenPhase42Rows l c (exitCarry D.reverse 1) n (exitCarry N.reverse 0)

/-- The complete original equation and its same-word residual are both kept. -/
theorem phase42_head7_complete (C N L : List Nat)
    (hC : bounded C) (hN : bounded N) (hL : bounded L)
    (hCf : exitCarry C 0=1) (hCr : exitCarry C.reverse 1=0)
    (hNdef : N=aligned C 0 1)
    (hmap : phase42AfterFifteen N=L++[4])
    (hC4 : 4≤C.headD 0)
    (hheads : L.headD 0=9 ∨ L.headD 0=10 ∨ L.headD 0=11 ∨
      L.headD 0=14 ∨ L.headD 0=15) :
    SevenSevenPhase42PreimageTrace C N L := by
  cases C with
  | nil =>
    have hz : (0:Nat)=1 := by simpa only [exitCarry] using hCf
    omega
  | cons c D =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hc4 : 4≤c := by simpa only [List.headD_cons] using hC4
    have hD : bounded D := by
      intro x hx
      exact hC x (List.mem_cons_of_mem c hx)
    have ht : exitCarry D.reverse 1≤1 :=
      exit_bound D.reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    have hcr : (c+exitCarry D.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    have hc10 : c<10 := by omega
    have hcdiv : c/10=0 := by omega
    let n := c%10+(c+exitCarry D.reverse 1)%10
    let A := aligned D 0 1
    have hNword : N=n::A := by
      simpa only [Nat.add_zero,hcdiv,n,A] using
        hNdef.trans (aligned_cons c D 0 1)
    have hA : bounded A := by
      intro x hx
      apply hN x
      rw [hNword]
      exact List.mem_cons_of_mem n hx
    have hv : exitCarry A.reverse 0≤1 :=
      exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hNr : exitCarry N.reverse 0=
        (n+exitCarry A.reverse 0)/10 := by
      simp only [hNword,List.reverse_cons,exit_append,exitCarry]
    have hDf : exitCarry D 0=1 := by
      simpa only [exitCarry,Nat.add_zero,hcdiv] using hCf
    have hDne : D≠[] := by
      intro he
      have hz : (0:Nat)=1 := by simpa only [he,exitCarry] using hDf
      omega
    have hAlen : A.length=D.length := by
      simp only [A,N152CarrySeparation.NeutralRunInverse.aligned,List.length_zipWith,digits_length,
        List.length_reverse,Nat.min_self]
    have hAne : A≠[] := by
      intro he
      apply hDne
      apply List.length_eq_zero.mp
      simpa only [he,List.length_nil] using hAlen.symm
    have hnlinear : n=c+c+exitCarry D.reverse 1 := by
      dsimp only [n]
      omega
    cases L with
    | nil =>
      simp only [List.headD_nil] at hheads
      omega
    | cons l R =>
      have hR : bounded R := by
        intro x hx
        exact hL x (List.mem_cons_of_mem l hx)
      have hcons :
          ((n+1)%10+5+(n+exitCarry A.reverse 0)/10)::
              phase42AfterHead n A = l::(R++[4]) :=
        (phase42_after_fifteen_cons n A).symm.trans
          (by simpa only [hNword,List.cons_append] using hmap)
      have hhead : (n+1)%10+5+exitCarry N.reverse 0=l := by
        simpa only [hNr] using (List.cons.inj hcons).1
      have hres : phase42AfterHead n A=R++[4] := (List.cons.inj hcons).2
      have hRlen : R.length=A.length := by
        have hh := congrArg List.length hres
        simp only [phase42AfterHead,List.length_zipWith,List.length_append,
          List.length_cons,List.length_nil,digits_length,List.length_reverse,
          Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
        omega
      have hRne : R≠[] := by
        intro he
        apply hAne
        apply List.length_eq_zero.mp
        simpa only [he,List.length_nil] using hRlen.symm
      change l=9 ∨ l=10 ∨ l=11 ∨ l=14 ∨ l=15 at hheads
      have hrows := phase42_head7_scalar l c (exitCarry D.reverse 1) n
        (exitCarry A.reverse 0) (exitCarry N.reverse 0)
        hc4 ht hv hcr rfl hNr hhead hheads
      exact ⟨c,D,n,A,l,R,rfl,hNword,rfl,hD,hA,hR,hDne,hAne,hRne,
        hDf,rfl,hAlen,hRlen,hnlinear,hmap,hres,hrows⟩

/-- This joins the earlier records through literal Q41, Q42 and Q43 suffixes. -/
theorem seven_seven_actual_phase42_preimages
    (Q : Nat → List Nat) (hLower : SevenPhase42LowerTrace Q)
    (h40 : SevenPhase40Trace Q) (hOpening : SevenSevenOpeningFacts Q) :
    SevenSevenPhase42PreimageTrace
      (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail := by
  obtain ⟨C,N,L,h41,hCactual,hCne,hCf,hCr,hNdef,hN,hNne,
    h42,h43,hL,hLne,hFull42,hmap42,hNC,hLN,hLowL,hLowQ⟩ := hLower
  obtain ⟨A40,B40,C40,h39,hAactual,hA,hAne,hAr,h40word,hBdef,hB,hBne,
    h41word,hC40actual,hC40,hC40ne,hCf40,hCr40,hFull40,hmap40,
    hBC,hC4,hC14,hImp⟩ := h40
  have hCsame : C40=C := hC40actual.trans hCactual.symm
  have hC : bounded C := by simpa only [hCsame] using hC40
  have hC4actual : 4≤C.headD 0 := by simpa only [hCsame] using hC4
  have hheads : L.headD 0=9 ∨ L.headD 0=10 ∨ L.headD 0=11 ∨
      L.headD 0=14 ∨ L.headD 0=15 := by
    simpa only [h43,List.tail_cons] using hOpening.2.1
  have hnew := phase42_head7_complete C N L hC hN hL hCf hCr
    hNdef hmap42 hC4actual hheads
  simpa only [h41,h42,h43,List.tail_cons] using hnew

theorem returning_phase43_seven_seven_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail := by
  have hkeep := returning_phase43_seven_seven_opening Q h hsix hp hk7
  have h40 := (returning_phase43_seven_phase40_sources Q h hsix hp hk7).2
  exact ⟨hkeep,h40,seven_seven_actual_phase42_preimages Q hkeep.1.1.1.2.1 h40 hkeep.2⟩

theorem returning_phase12_two_second9_seven_seven_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail := by
  have hkeep := returning_phase12_two_second9_seven_seven_opening Q h P hrow12 h9 hk7
  have hSecond := hkeep.1.1.1.1
  have hsix : (Q 37).tail.headD 0=6 := hSecond.1.2.1.2.2.1
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 := hSecond.2.2.2.2.1
  have h40 := (returning_phase43_seven_phase40_sources Q h hsix hp hk7).2
  exact ⟨hkeep,h40,seven_seven_actual_phase42_preimages Q hkeep.1.1.1.2.2.1 h40 hkeep.2⟩

end PhaseFortyThreeSevenSevenPreimages
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenPreimages.phase42_head7_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenPreimages.seven_seven_actual_phase42_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenPreimages.returning_phase43_seven_seven_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenPreimages.returning_phase12_two_second9_seven_seven_preimages
