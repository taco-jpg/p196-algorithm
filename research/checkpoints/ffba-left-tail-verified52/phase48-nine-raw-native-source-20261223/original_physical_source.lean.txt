import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoPhaseFortySixNoNine

/-! Exclude the selected K2 branch by joining two complete same-word
obstructions. The phase46 neutral9 exclusion is reused unchanged.
The complementary phase48 branch forces the same E head to be18 and
at most17. Boundedness of its target suffix is recovered from the
original R witness, and every previous physical predicate is retained.
This source and its pending suppliers have not been natively checked. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSources PhaseFortyThreeSixLaterHeads
open PhaseFortyThreeTwoLaterHeads PhaseFortyThreeTwoSevenOpening
open PhaseFortyThreeTwoUniformFiltered PhaseFortyThreeTwoLateZero
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoTrailingSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeTwoZeroCarryHeads PhaseFortyThreeTwoPhaseFortyEightPullback
open PhaseFortyThreeTwoPhaseFortySix PhaseFortyThreeTwoPhaseFortySixNoNine
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoExclusion

private theorem phase48_nine_one_factor
    (E : List Nat) (hE1 : exitCarry E.reverse 0=1) :
    phase48ThirteenResidual (9::E)=
      4::List.zipWith (·+·) (digits E 1++[2+exitCarry E 1])
        (0::(digits E.reverse 0).reverse) := by
  have hrev : exitCarry (9::E).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hE1,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::E).reverse 0).reverse =
      0::(digits E.reverse 0).reverse := by
    simpa only [hE1,Nat.reduceAdd,Nat.reduceMod] using
      (ffba_twelve_nine_nine_reverse_digits_cons 9 E 0)
  simp only [phase48ThirteenResidual,hhi,hrev,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,
    Nat.reduceDiv,Nat.zero_add]

private theorem phase48_nine_head_eighteen
    (e a r s : Nat) (he : e≤18) (hr : r≤1) (hs : s≤1)
    (hEr : (e+r)/10=1) (hAr : (a+s)/10=1)
    (hhead : a=(e+1)%10) : e=18 := by
  have haBound : a≤9 := by omega
  have ha9 : a=9 := by omega
  have he9 : 9≤e := by omega
  have hmod : (e+1)%10=e-9 := by omega
  rw [hmod] at hhead
  omega

private theorem phase48_aligned_high_head_bound
    (f u : Nat) (hf : f≤18) (hu : u≤1)
    (hcarry : (f+u)/10=1) :
    f%10+(f+u)%10≤17 := by
  by_cases hsmall : f<10
  · have hfm : f%10=f := Nat.mod_eq_of_lt hsmall
    have hsum : f+u=10 := by omega
    rw [hfm,hsum]
    simp only [Nat.reduceMod,Nat.add_zero]
    omega
  · have hfm : f%10=f-10 := by omega
    have hsum : (f+u)%10=f+u-10 := by omega
    rw [hfm,hsum]
    omega

/-- The full terminal4 residual and the actual source/target reverse
outlets are incompatible with the same aligned word. No independent
suffix, extra width hypothesis, or shifted-zero inlet is introduced. -/
theorem phase48_nine_one_impossible
    (F E A : List Nat)
    (hF : bounded F) (hE : bounded E) (hA : bounded A)
    (hF1 : exitCarry F.reverse 1=1)
    (hE1 : exitCarry E.reverse 0=1)
    (hA1 : exitCarry A.reverse 0=1)
    (hEword : E=N152CarrySeparation.NeutralRunInverse.aligned F 0 1)
    (hmap : phase48ThirteenResidual (9::E)=(4::A)++[4]) : False := by
  have hEne : E≠[] := by
    intro hnil
    have hh := hE1
    rw [hnil] at hh
    change (0 : Nat)=1 at hh
    omega
  have hAne : A≠[] := by
    intro hnil
    have hh := hA1
    rw [hnil] at hh
    change (0 : Nat)=1 at hh
    omega
  have hFne : F≠[] := by
    intro hnil
    apply hEne
    simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hEword
  obtain ⟨e,D,hEc⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨a,K,hAc⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨f,J,hFc⟩ := List.exists_cons_of_ne_nil hFne
  have hD : bounded D := by
    intro x hx
    apply hE x
    rw [hEc]
    exact List.mem_cons_of_mem e hx
  have hK : bounded K := by
    intro x hx
    apply hA x
    rw [hAc]
    exact List.mem_cons_of_mem a hx
  have hJ : bounded J := by
    intro x hx
    apply hF x
    rw [hFc]
    exact List.mem_cons_of_mem f hx
  have he : e≤18 := hE e (by rw [hEc]; exact List.mem_cons_self)
  have hf : f≤18 := hF f (by rw [hFc]; exact List.mem_cons_self)
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hs : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hu : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hEr : (e+exitCarry D.reverse 0)/10=1 := by
    simpa only [hEc,List.reverse_cons,exit_append,exitCarry] using hE1
  have hAr : (a+exitCarry K.reverse 0)/10=1 := by
    simpa only [hAc,List.reverse_cons,exit_append,exitCarry] using hA1
  have hFr : (f+exitCarry J.reverse 1)/10=1 := by
    simpa only [hFc,List.reverse_cons,exit_append,exitCarry] using hF1
  have hcut :
      List.zipWith (·+·) (digits E 1++[2+exitCarry E 1])
        (0::(digits E.reverse 0).reverse)=A++[4] := by
    have hh := congrArg List.tail hmap
    rw [phase48_nine_one_factor E hE1] at hh
    simpa only [List.cons_append,List.tail_cons] using hh
  have hhead : a=(e+1)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simpa only [hEc,hAc,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh.symm
  have he18 := phase48_nine_head_eighteen e a
    (exitCarry D.reverse 0) (exitCarry K.reverse 0) he hr hs hEr hAr hhead
  have heAligned : e=f%10+(f+exitCarry J.reverse 1)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hEword
    simpa only [hEc,hFc,aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have he17 := phase48_aligned_high_head_bound f
    (exitCarry J.reverse 1) hf hu hFr
  omega

/-- Recover boundedness of the literal A in R=4::A from the SAME
ZeroCarryFirstWords witness. The actual phase48 high arm is therefore
impossible; the raw producer's omitted bounded-A field is not assumed. -/
theorem two_phase48_four_actual_impossible
    (Q : Nat → List Nat) (h48 : TwoPhase48ThirdTrace Q)
    (hfour : (Q 47).tail.tail.headD 0=4) : False := by
  obtain ⟨hports,h48old,R,X,J,Y,S,h49,h50,h51,h52,h53,hzero,hraw⟩ := h48
  obtain ⟨hrawPorts,hYfull,hmapfull,G,B,F,E,A,g,b,
    hZ,hY48,hG,hB,hR,hGb,hBb,hF,hE,hBal,hGzero,hres⟩ := hraw
  have hg4 : g=4 := by
    simpa only [hZ,hG,List.tail_cons,List.headD_cons] using hfour
  have hhigh :
      exitCarry F.reverse 1=1 ∧ b=9 ∧ exitCarry E.reverse 0=1 := by
    rcases hrawPorts.2 with hlo|hhi
    · have hg0 : g=0 := by
        simpa only [hZ,hG,List.tail_cons,List.headD_cons] using hlo.1
      omega
    · refine ⟨?_,?_,?_⟩
      · simpa only [hZ,hG,List.tail_cons] using hhi.2.1
      · simpa only [hY48,hB,List.tail_cons,List.headD_cons] using hhi.2.2.1
      · simpa only [hY48,hB,List.tail_cons] using hhi.2.2.2.1
  have hG4 : G=4::F := by simpa only [hg4] using hG
  have hB9 : B=9::E := by simpa only [hhigh.2.1] using hB
  have hEword : E=N152CarrySeparation.NeutralRunInverse.aligned F 0 1 := by
    have hh := congrArg List.tail hBal
    simpa only [hB9,hG4,aligned_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv] using hh
  have hA1 : exitCarry A.reverse 0=1 := by
    simpa only [h49,hR,List.tail_cons] using hports.2.1
  obtain ⟨r,x,j,y,s,A0,B0,C0,D0,E0,hRc,hXc,hJc,hYc,hSc,
    hA0,hB0,hC0,hD0,hE0,hrho,hsigma,htau,hups,halpha,hrows⟩ :=
      hzero.2.2.2.2.2.2
  have hAsame : A0=A := (List.cons.inj (hRc.symm.trans hR)).2
  have hA : bounded A := by simpa only [hAsame] using hA0
  have hmap : phase48ThirteenResidual (9::E)=(4::A)++[4] := by
    simpa only [hB9,hR] using hres
  exact phase48_nine_one_impossible F E A hF hE hA
    hhigh.1 hhigh.2.2 hA1 hEword hmap

/-- Join the actual Q47 third4 forced by the whole phase46 obstruction
with the same phase48 trace. Both full producer records remain premises. -/
theorem two_phase46_phase48_impossible
    (Q : Nat → List Nat) (h48 : TwoPhase48ThirdTrace Q)
    (h46 : TwoPhase46SurvivingPorts Q) : False := by
  exact two_phase48_four_actual_impossible Q h48 h46.1

/-- Preserve every one of the eleven prior physical predicates before
appending the selected-K2 contradiction on the unchanged hypotheses. -/
theorem returning_phase43_two_complete_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q ∧
      TwoPhase46EarlierTrace Q ∧ TwoPhase46SurvivingPorts Q ∧ False := by
  have hprior := returning_phase43_two_phase46_no_nine Q h hsix hp hk2
  have hfalse := two_phase46_phase48_impossible Q
    hprior.2.2.2.2.2.2.2.2.1 hprior.2.2.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.2.2,hfalse⟩

/-- The original Q12 terminal2 and Q33 second9 producer is kept whole.
Only its selected Q43 second2 branch is contradicted. -/
theorem returning_phase12_two_second9_two_complete_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q ∧
      TwoPhase46EarlierTrace Q ∧ TwoPhase46SurvivingPorts Q ∧ False := by
  have hprior := returning_phase12_two_second9_two_phase46_no_nine
    Q h P hrow12 h9 hk2
  have hfalse := two_phase46_phase48_impossible Q
    hprior.2.2.2.2.2.2.2.2.2.1 hprior.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2.2.2.2,hfalse⟩

/-- Selected K2 exclusion with the original phase37/39 hypotheses. -/
theorem returning_phase43_second_ne_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    (Q 43).tail.headD 0≠2 := by
  intro hk2
  have hh := returning_phase43_two_complete_impossible Q h hsix hp hk2
  exact hh.2.2.2.2.2.2.2.2.2.2.2

/-- Selected K2 exclusion on the original terminal2/second9 interface.
This does not drop either premise or claim a whole-cycle exclusion. -/
theorem returning_phase12_two_second9_second_ne_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    (Q 43).tail.headD 0≠2 := by
  intro hk2
  have hh := returning_phase12_two_second9_two_complete_impossible
    Q h P hrow12 h9 hk2
  exact hh.2.2.2.2.2.2.2.2.2.2.2.2

#print axioms phase48_nine_one_impossible
#print axioms two_phase48_four_actual_impossible
#print axioms two_phase46_phase48_impossible
#print axioms returning_phase43_two_complete_impossible
#print axioms returning_phase12_two_second9_two_complete_impossible
#print axioms returning_phase43_second_ne_two
#print axioms returning_phase12_two_second9_second_ne_two
end PhaseFortyThreeTwoExclusion
end UniformCapLeftTailDynamics
