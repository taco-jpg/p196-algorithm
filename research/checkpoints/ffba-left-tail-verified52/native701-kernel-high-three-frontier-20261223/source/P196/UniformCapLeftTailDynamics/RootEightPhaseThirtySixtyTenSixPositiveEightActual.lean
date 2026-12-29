import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiftyFourTenSixPositiveEightActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty

/-! The complete phase54 word and the accepted phase56--60 physical rows
select the SAME zero phase52 suffix carry. All earlier parents and the
entire phase54--60 physical return remain present. The surviving words
and all displayed suffix ports refer to the original Q.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseThirtyFiftyFourTenSixPositiveEightActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtySixtyTenSixPositiveEightActual

abbrev PositiveEightPhase54Trace (Q : Nat → List Nat) (R : List Nat) : Prop :=
  PositiveEightCoupledTrace Q R ∧
    ∃ M s F f,
      bounded M ∧ bounded F ∧ s=exitCarry M.reverse 1 ∧ s≤1 ∧
      f=exitCarry F.reverse 1 ∧ f≤1 ∧ Q 53=9::(5+s)::F ∧
      F++[10]=paddedScan M 1 1 ((9+s)%10) 4 ∧
      Q 54=(10+2*s+f)::(aligned F 0 1++[1+exitCarry F 0]) ∧
      (s=0 → f=1) ∧
      ((Q 54).headD 0=11 ∨ (Q 54).headD 0=12 ∨ (Q 54).headD 0=13)

abbrev CompleteSixtyPhysicalTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q

private theorem head11to13_scalar_bounds
    (s f : Nat) (hs : s≤1) (hf : f≤1) (hzero : s=0 → f=1) :
    11≤10+2*s+f ∧ 10+2*s+f≤13 ∧ (5+s)/10=0 := by
  have hlo : 11≤10+2*s+f := by
    by_cases hz : s=0
    · have hone := hzero hz
      omega
    · omega
  exact ⟨hlo,by omega,by omega⟩

theorem phase54_eleven_thirteen_factor
    (b : Nat) (A : List Nat) (hb0 : 11≤b) (hb1 : b≤13)
    (hA : bounded A) :
    phase54Prefix (b::A)=
      b::paddedScan A 1 0 (b-10+exitCarry A.reverse 0) 2 := by
  let r := exitCarry A.reverse 0
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hq : (b+1)/10=1 := by omega
  have hqr : (b+r)/10=1 := by omega
  have hm : (b+1)%10=b-9 := by omega
  have hmr : (b+r)%10=b-10+r := by omega
  have hh : b-9+9=b := by omega
  change paddedScan (b::A) 1 0
    (8+exitCarry (b::A).reverse 0) 2=_
  simp only [List.reverse_cons,exit_append,exitCarry,hqr,r,
    Nat.reduceAdd,padded_scan_cons,hq,hm,hmr,hh]

theorem phase55_eleven_thirteen_aligned_prefix
    (b : Nat) (A : List Nat) (hb0 : 11≤b) (hb1 : b≤13)
    (hA : bounded A) :
    aligned (b::A) 1 0=
      (2*b-19+exitCarry A.reverse 0)::aligned A 1 0 := by
  let r := exitCarry A.reverse 0
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hq : (b+1)/10=1 := by omega
  have hm : (b+1)%10=b-9 := by omega
  have hmr : (b+r)%10=b-10+r := by omega
  have hh : (b-9)+(b-10+r)=2*b-19+r := by omega
  simp only [aligned_cons,hq,hm,hmr,hh,r]

private theorem phase56_low_selected
    (s f t d r a q b c v e w : Nat)
    (hs : s≤1) (hf : f≤1) (ht : t≤1) (hzero : s=0 → f=1)
    (hd : d=2*(10+2*s+f)-19+t)
    (hRows : FiftySixSixtyRows d r a q b c v e w) :
    s=0 ∧ f=1 ∧ t=0 ∧ d=3 ∧ a=8 ∧ q=1 ∧
      b=17 ∧ c=14 ∧ v=1 ∧ e=9 ∧ w=0 := by
  have hbounds := head11to13_scalar_bounds s f hs hf hzero
  have hd0 : 3≤d := by omega
  have hd1 : d≤8 := by omega
  rcases hRows with hRow | hRow | hRow
  · omega
  · rcases hRow.1 with hdOne | hdTen
    · omega
    · omega
  · rcases hRow with ⟨hdChoice,ha,hq,hb,hc,hv,he,hw⟩
    rcases hdChoice with hdThree | hdTwelve
    · have hs0 : s=0 := by omega
      have hf1 : f=1 := hzero hs0
      have ht0 : t=0 := by omega
      exact ⟨hs0,hf1,ht0,hdThree,ha,hq,hb,hc,hv,he,hw⟩
    · omega

theorem returning_ten_six_positive_eight_zero_sixty_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    PositiveEightPhase54Trace Q R ∧ CompleteSixtyPhysicalTrace Q ∧
    ∃ M F Z W A,
      bounded M ∧ bounded F ∧ bounded Z ∧ bounded W ∧ bounded A ∧
      exitCarry M.reverse 1=0 ∧ exitCarry F.reverse 1=1 ∧
      exitCarry F 0=1 ∧ Q 53=9::5::F ∧
      F++[10]=paddedScan M 1 1 9 4 ∧
      Z=aligned F 0 1 ∧ Q 54=11::(Z++[2]) ∧
      W=paddedScan Z 1 0 (1+exitCarry Z.reverse 0) 2 ∧
      Q 55=11::W ∧ exitCarry W 1=0 ∧ exitCarry W.reverse 0=0 ∧
      A=aligned W 1 0 ∧ Q 56=3::A ∧
      (Q 57).headD 0=8 ∧ exitCarry (Q 57).tail.reverse 1=1 ∧
      (Q 58).headD 0=17 ∧ (Q 59).headD 0=14 ∧
      exitCarry (Q 59).tail.reverse 1=1 ∧
      (Q 60).headD 0=9 ∧ exitCarry (Q 60).tail.reverse 0=0 := by
  have hParent : PositiveEightPhase54Trace Q R :=
    returning_ten_six_positive_eight_phase54_words Q h R h29
  have hParentSaved := hParent
  have hPhysical : CompleteSixtyPhysicalTrace Q :=
    returning_phase56_sixty_head_rows Q h
  have hPhysicalSaved := hPhysical
  have hRows : FiftySixSixtyHeadRows Q := hPhysical.2.2.2.2.2
  have hFour : FiftyFourFiftyFiveTrace Q := hPhysical.2.2.2.1
  rcases hFour with
    ⟨hEdges,hQ54,hQ55,hQ56,hPhase54,h54f,h55f,h55r,h56word,
      T,V,h53T,hT,hTne,hTr,hTf,hVword,hV,hVne,hVlen,h54V,hVmap⟩
  rcases hParent.2 with
    ⟨M,s,F,f,hM,hF,hsdef,hs,hfdef,hf,h53,hFmap,h54,hZero,hHeads⟩
  have hBounds := head11to13_scalar_bounds s f hs hf hZero
  have hTword : T=(5+s)::F := (List.cons.inj (h53T.symm.trans h53)).2
  have hFf : exitCarry F 0=1 := by
    rw [hTword] at hTf
    simpa only [exitCarry,Nat.add_zero,hBounds.2.2] using hTf
  let b := 10+2*s+f
  let Z := aligned F 0 1
  have hb0 : 11≤b := hBounds.1
  have hb1 : b≤13 := hBounds.2.1
  have h54Z : Q 54=(b::Z)++[2] := by
    simpa only [hFf,Nat.reduceAdd,List.cons_append,b,Z] using h54
  have hVZ : V=b::Z :=
    (List.append_left_inj [2]).mp (h54V.symm.trans h54Z)
  have hZ : bounded Z := by
    intro x hx
    apply hV x
    rw [hVZ]
    exact List.mem_cons_of_mem b hx
  let W := paddedScan Z 1 0 (b-10+exitCarry Z.reverse 0) 2
  have h55 : Q 55=b::W := by
    rw [hVZ] at hVmap
    exact hVmap.symm.trans (phase54_eleven_thirteen_factor b Z hb0 hb1 hZ)
  have hW : bounded W := by
    intro x hx
    apply hQ55 x
    rw [h55]
    exact List.mem_cons_of_mem b hx
  let t := exitCarry W.reverse 0
  have ht : t≤1 := exit_bound W.reverse 0 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have h56 : Q 56=(2*b-19+t)::aligned W 1 0 := by
    rw [h55] at h56word
    exact h56word.trans (phase55_eleven_thirteen_aligned_prefix b W hb0 hb1 hW)
  have h56Head : (Q 56).headD 0=2*(10+2*s+f)-19+t := by
    simp only [h56,List.headD_cons,b]
  have hSelected :=
    phase56_low_selected s f t ((Q 56).headD 0)
      (exitCarry (Q 56).tail.reverse 0)
      ((Q 57).headD 0) (exitCarry (Q 57).tail.reverse 1)
      ((Q 58).headD 0) ((Q 59).headD 0)
      (exitCarry (Q 59).tail.reverse 1)
      ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0)
      hs hf ht hZero h56Head hRows
  rcases hSelected with ⟨hs0,hf1,ht0,hd3,ha8,hq1,hb17,hc14,hv1,he9,hw0⟩
  have hb11 : b=11 := by
    simp only [b,hs0,hf1,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd]
  have hMr0 : exitCarry M.reverse 1=0 := hsdef.symm.trans hs0
  have hFr1 : exitCarry F.reverse 1=1 := hfdef.symm.trans hf1
  have h53Final : Q 53=9::5::F := by
    simpa only [hs0,Nat.add_zero] using h53
  have hFmapFinal : F++[10]=paddedScan M 1 1 9 4 := by
    simpa only [hs0,Nat.add_zero,Nat.reduceMod] using hFmap
  have h54Final : Q 54=11::(Z++[2]) := by
    simpa only [hb11,List.cons_append] using h54Z
  have hWword : W=paddedScan Z 1 0 (1+exitCarry Z.reverse 0) 2 := by
    change paddedScan Z 1 0 (b-10+exitCarry Z.reverse 0) 2=_
    simp only [hb11,Nat.reduceSub]
  have h55Final : Q 55=11::W := by simpa only [hb11] using h55
  have hWf : exitCarry W 1=0 := by
    simpa only [h55Final,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h55f
  have hWr : exitCarry W.reverse 0=0 := ht0
  let A := aligned W 1 0
  have h56Final : Q 56=3::A := by
    simpa only [hb11,ht0,Nat.reduceMul,Nat.reduceSub,Nat.add_zero,A] using h56
  have hA : bounded A := by
    intro x hx
    apply hQ56 x
    rw [h56Final]
    exact List.mem_cons_of_mem 3 hx
  exact ⟨hParentSaved,hPhysicalSaved,M,F,Z,W,A,hM,hF,hZ,hW,hA,
    hMr0,hFr1,hFf,h53Final,hFmapFinal,rfl,h54Final,hWword,h55Final,
    hWf,hWr,rfl,h56Final,ha8,hq1,hb17,hc14,hv1,he9,hw0⟩

#print axioms head11to13_scalar_bounds
#print axioms phase54_eleven_thirteen_factor
#print axioms phase55_eleven_thirteen_aligned_prefix
#print axioms phase56_low_selected
#print axioms returning_ten_six_positive_eight_zero_sixty_words
end PhaseThirtySixtyTenSixPositiveEightActual
end UniformCapLeftTailDynamics
