import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing

/-! Remove the phase42 head8 row by reusing the existing complete
phase52 terminal10 theorem. The same phase40 source with target head4
has exactly the phase52 residual after changing only its first cell.
No K3 physical premise, width bound, or new reverse bridge is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeFiveFollowing
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenNoEight

private theorem four_source_head (b r : Nat) (hb : b≤18)
    (hcell : (b+1)%10+4+r=4) : b=9 ∧ r=0 := by
  omega

/-- The entire terminal10 equation is retained. The new following outlet
comes from the existing raw phase52 theorem on the identical residual. -/
theorem phase40_four_tail_reverse_one
    (B R : List Nat) (hB : bounded B) (hR : bounded R)
    (hmap : phase40AfterFourteen B=(4::R)++[10]) :
    phase40AfterFourteen B=(4::R)++[10] ∧
      exitCarry R.reverse 1=1 := by
  cases B with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    simp only [phase40AfterFourteen,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceAdd] at hh
    omega
  | cons b D =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hcell : (b+1)%10+4+exitCarry (b::D).reverse 1=4 := by
      simpa only [phase40AfterFourteen,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
    obtain ⟨hb9,hrev⟩ := four_source_head b (exitCarry (b::D).reverse 1) hb hcell
    rcases hb9 with rfl
    have hD : bounded D := by
      intro x hx
      exact hB x (List.mem_cons_of_mem 9 hx)
    have hlow : digits (9::D) 1=0::digits D 1 := rfl
    have hforward : exitCarry (9::D) 1=exitCarry D 1 := rfl
    let F := List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
      ((digits (9::D).reverse 1).reverse)
    have hfactor40 : phase40AfterFourteen (9::D)=4::F := by
      simp only [phase40AfterFourteen,hlow,hforward,hrev,F,
        Nat.add_zero,Nat.zero_add,List.cons_append,List.zipWith_cons_cons]
    have hfactor52 : phase52FifteenResidual (9::D)=5::F := by
      simp only [phase52FifteenResidual,hlow,hforward,hrev,F,
        Nat.add_zero,Nat.zero_add,List.cons_append,List.zipWith_cons_cons]
    have hcat : 4::F=4::(R++[10]) := by
      simpa only [List.cons_append] using hfactor40.symm.trans hmap
    have hF : F=R++[10] := (List.cons.inj hcat).2
    have hmap52 : phase52FifteenResidual (9::D)=(5::R)++[10] := by
      simpa only [List.cons_append] using
        hfactor52.trans (congrArg (fun X : List Nat => 5::X) hF)
    have hraw := phase52_nine_five_following D R hD hR hmap52
    exact ⟨hmap,hraw.2.2⟩

def SevenSevenPhase42RefinedRows (l c t n r : Nat) : Prop :=
  (l=9 ∧ c=6 ∧ t=0 ∧ n=12 ∧ r=1) ∨
  (l=10 ∧ c=6 ∧ t=1 ∧ n=13 ∧ r=1) ∨
  (l=11 ∧ c=7 ∧ t=0 ∧ n=14 ∧ r=1) ∨
  (l=14 ∧ c=8 ∧ t=1 ∧ n=17 ∧ r=1) ∨
  (l=15 ∧ c=9 ∧ t=0 ∧ n=18 ∧ r=1)

private theorem phase42_four_following_zero (l c t n r : Nat)
    (hrows : SevenSevenPhase42Rows l c t n r) (hc : c=4) : t=0 := by
  unfold SevenSevenPhase42Rows at hrows
  rcases hrows with h | h | h | h | h | h <;> omega

private theorem phase42_remove_four (l c t n r : Nat)
    (hrows : SevenSevenPhase42Rows l c t n r) (hc : c≠4) :
    SevenSevenPhase42RefinedRows l c t n r := by
  unfold SevenSevenPhase42Rows at hrows
  unfold SevenSevenPhase42RefinedRows
  rcases hrows with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact False.elim (hc h.2.1)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem phase42_refined_bounds (l c t n r : Nat)
    (hrows : SevenSevenPhase42RefinedRows l c t n r) :
    6≤c ∧ 12≤n ∧ r=1 ∧ c≠4 ∧ n≠8 := by
  unfold SevenSevenPhase42RefinedRows at hrows
  rcases hrows with h | h | h | h | h <;> omega

abbrev SevenSevenNoEightFacts (C N L : List Nat) : Prop :=
  SevenSevenPhase42RefinedRows (L.headD 0) (C.headD 0)
    (exitCarry C.tail.reverse 1) (N.headD 0) (exitCarry N.reverse 0) ∧
    6≤C.headD 0 ∧ 12≤N.headD 0 ∧ exitCarry N.reverse 0=1 ∧
    C.headD 0≠4 ∧ N.headD 0≠8

/-- Join the SAME complete phase40 equation and phase42 preimage record.
The old preimage record, including both terminal4 equations, is retained. -/
theorem phase42_head7_no_eight
    (B C N L : List Nat) (hB : bounded B)
    (hmap40 : phase40AfterFourteen B=C++[10])
    (hpre : SevenSevenPhase42PreimageTrace C N L) :
    SevenSevenPhase42PreimageTrace C N L ∧ SevenSevenNoEightFacts C N L := by
  have hkeep := hpre
  obtain ⟨c,D,n,A,l,R,hC,hN,hL,hD,hA,hR,hDne,hAne,hRne,
    hDf,hAdef,hAD,hRA,hn,hFull42,hTail42,hrows⟩ := hpre
  have hc4 : c≠4 := by
    intro hc
    have hmap4 : phase40AfterFourteen B=(4::D)++[10] := by
      simpa only [hC,hc] using hmap40
    have hone := phase40_four_tail_reverse_one B D hB hD hmap4
    have hzero := phase42_four_following_zero l c (exitCarry D.reverse 1)
      n (exitCarry N.reverse 0) hrows hc
    have hbad : (1:Nat)=0 := hone.2.symm.trans hzero
    omega
  have hrefined := phase42_remove_four l c (exitCarry D.reverse 1)
    n (exitCarry N.reverse 0) hrows hc4
  have hbounds := phase42_refined_bounds l c (exitCarry D.reverse 1)
    n (exitCarry N.reverse 0) hrefined
  have hfacts : SevenSevenNoEightFacts C N L := by
    simpa only [SevenSevenNoEightFacts,hC,hN,hL,List.headD_cons,List.tail_cons]
      using And.intro hrefined hbounds
  exact ⟨hkeep,hfacts⟩

theorem seven_seven_actual_no_eight
    (Q : Nat → List Nat) (h40 : SevenPhase40Trace Q)
    (hpre : SevenSevenPhase42PreimageTrace
      (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) :
    SevenSevenNoEightFacts
      (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail := by
  obtain ⟨A40,B40,C40,h39,hAactual,hA,hAne,hAr,h40word,hBdef,hB,hBne,
    h41word,hC40actual,hC40,hC40ne,hCf40,hCr40,hFull40,hmap40,
    hBC,hC4,hC14,hImp⟩ := h40
  have hmapActual :
      phase40AfterFourteen B40=(Q 41).tail.tail++[10] :=
    hmap40.trans (congrArg (fun X : List Nat => X++[10]) hC40actual)
  exact (phase42_head7_no_eight B40 (Q 41).tail.tail
    (Q 42).tail.tail (Q 43).tail.tail hB hmapActual hpre).2

/-- Preserve the entire earlier producer before adding the five surviving
rows on its literal phase41, phase42 and phase43 double tails. -/
theorem returning_phase43_seven_seven_no_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail := by
  have hkeep := returning_phase43_seven_seven_preimages Q h hsix hp hk7
  exact ⟨hkeep,seven_seven_actual_no_eight Q hkeep.2.1 hkeep.2.2⟩

theorem returning_phase12_two_second9_seven_seven_no_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail := by
  have hkeep := returning_phase12_two_second9_seven_seven_preimages
    Q h P hrow12 h9 hk7
  exact ⟨hkeep,seven_seven_actual_no_eight Q hkeep.2.1 hkeep.2.2⟩

#print axioms phase40_four_tail_reverse_one
#print axioms phase42_head7_no_eight
#print axioms seven_seven_actual_no_eight
#print axioms returning_phase43_seven_seven_no_eight
#print axioms returning_phase12_two_second9_seven_seven_no_eight
end PhaseFortyThreeSevenSevenNoEight
end UniformCapLeftTailDynamics
