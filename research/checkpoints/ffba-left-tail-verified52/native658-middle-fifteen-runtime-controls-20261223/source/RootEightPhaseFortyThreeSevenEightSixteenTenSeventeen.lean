import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenEarlierPreimages
import Lean.PrivateName

/-! A same-word phase38/40/42 obstruction inside the selected t16/o13/t5 branch.
Every earlier producer and complete terminal equation is retained. This
source is uncompiled and excludes only the actual phase39 prefix11,6,10,17. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenSevenNoEight PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightSixteenEarlierPreimages

macro "t16_seventeen_scan_excess" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_excess_ten_step))

namespace PhaseFortyThreeSevenEightSixteenTenSeventeen


private theorem digit_upper_nine (a : Nat) : a%10≤9 := by omega

private theorem seventeen_phase40_arithmetic
    (q r : Nat) (hq : q≤1) (hr : r≤1) :
    (17+1)%10+(17+q)%10=15+q ∧
    (15+q)/10=1 ∧ (15+q)%10=5+q ∧
    (15+q+r)/10=1 ∧ (15+q+r)%10=5+q+r ∧
    (5+q)+2=7+q := by
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem seven_plus_ne_ten (q : Nat) (hq : q≤1) : 7+q≠10 := by omega

private theorem nine_reverse_port (r : Nat) (hr : r≤1)
    (h : (9+r)/10=1) : r=1 := by omega

private theorem three_aligned_high_source (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=1)
    (hhead : a%10+(a+r)%10=3) : a=11 ∧ r=1 := by
  constructor <;> omega

private theorem phase42_selected_arithmetic
    (q s e : Nat) (hq : q≤1) (hs : s≤1) (he : e≤1) :
    (7+q+s)/10=0 ∧
    (7+q)%10+(7+q+s)%10=14+2*q+s ∧
    (7+q)/10=0 ∧
    (14+2*q+s+e)/10=1 ∧
    (14+2*q+s+1)%10+3=8+2*q+s := by
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem phase42_selected_ports (q s : Nat)
    (hq : q≤1) (hs : s≤1) (h : 8+2*q+s=11) :
    q=1 ∧ s=1 := by
  constructor <;> omega

private theorem small_high_head (a r : Nat)
    (ha : a≤9) (hr : r≤1) (h : (a+r)/10=1) :
    a=9 ∧ r=1 := by
  constructor <;> omega

private theorem zero_head_quotient (r : Nat) (hr : r≤1) :
    (0+r)/10=0 := by omega

private theorem seven_head_no_high (r : Nat) (hr : r≤1) :
    (7+r)/10≠1 := by omega

private theorem earlier_ten_select (a b c t n l : Nat)
    (h : SixteenEarlierRows a b c t n l) (ha : a=10) :
    b=1 ∧ c=6 ∧ l=9 := by
  rcases h with h | h
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.2.2⟩
  · omega

/-- The empty scan has the actual final border8. -/
private theorem zero_scan_head_upper (A : List Nat) :
    (phase38Scan A 0 0).headD 0≤9 := by
  cases A with
  | nil => exact (by decide : (8:Nat)≤9)
  | cons a B =>
    simpa only [phase38_scan_cons,List.headD_cons,Nat.add_zero]
      using digit_upper_nine a

/-- Three old normal transitions and the old exceptional transition
are reused. The remaining target must be nonempty at the exceptional cut. -/
theorem phase38_ten_seventeen_following_upper
    (R P : List Nat) (hR : bounded R) (hPne : P≠[])
    (hmap : phase8Prefix R 8=11::6::10::17::P) :
    phase8Prefix R 8=11::6::10::17::P ∧ P.headD 0≤9 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    t16_phase38_start_state (exitCarry R.reverse 0)
  have hm0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::17::P := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    t16_phase38_normal_step R (6::10::17::P) 1 (7+exitCarry R.reverse 0) 8 11
      hR (by decide) (by intro hz; cases hz) hstart (by decide) (by decide) hm0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    t16_phase38_normal_step A0 (10::17::P) i1 p1 3 6 hA0 hi1
      (by intro hz; cases hz) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    t16_phase38_normal_step A1 (17::P) i2 p2 3 10 hA1 hi2
      (by intro hz; cases hz) hs2 (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨A3,hA3,hA3r,hcut4⟩ :=
    t16_seventeen_scan_excess A2 P i3 p3 7 hA2 hi3 hPne hs3 hcut3.symm
  exact ⟨hmap,by simpa only [hcut4] using zero_scan_head_upper A3⟩

/-- This is the full residual after the selected source17. -/
def seventeenPhase40Tail (q : Nat) (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
    ((5+q+exitCarry F.reverse 1)::(digits F.reverse 1).reverse)

theorem phase40_seventeen_complete_factor
    (q : Nat) (F : List Nat) (hq : q≤1) (hF : bounded F) :
    phase40FourteenTail 1 ((15+q)::F)=
      (7+q)::seventeenPhase40Tail q F := by
  have hr : exitCarry F.reverse 1≤1 :=
    exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
  have hs := seventeen_phase40_arithmetic q (exitCarry F.reverse 1) hq hr
  simp only [phase40FourteenTail,seventeenPhase40Tail,digits,exitCarry,
    List.cons_append,phase39_prefix_reverse_digits,List.zipWith_cons_cons,
    List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
    hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,Nat.reduceMod,
    hs.2.2.2.2.2]

/-- The full terminal10 border proves P is nonempty. In the nil case
the left word is exactly [8,12], whose last cell cannot be10. -/
theorem phase40_seventeen_complete_sources
    (P D R : List Nat) (hP : bounded P) (hD : bounded D) (hR : bounded R)
    (hDword : D=aligned (17::P) 1 1)
    (hmap : phase40FourteenTail 1 D=R++[10]) :
    ∃ F X : List Nat,
      P≠[] ∧ bounded F ∧ bounded X ∧
      D=(15+exitCarry P.reverse 1)::F ∧ F=aligned P 1 1 ∧
      R=(7+exitCarry P.reverse 1)::X ∧
      seventeenPhase40Tail (exitCarry P.reverse 1) F=X++[10] := by
  have hPne : P≠[] := by
    intro hz
    have hh := hmap
    rw [hDword,hz] at hh
    change [8,12]=R++[10] at hh
    have hl := congrArg (fun A : List Nat => A.getLastD 0) hh
    change (12:Nat)=(R++[10]).getLastD 0 at hl
    have hbad : (12:Nat)=10 := by simpa only [List.getLastD_concat] using hl
    exact (by decide : (12:Nat)≠10) hbad
  let q := exitCarry P.reverse 1
  have hq : q≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  let F := aligned P 1 1
  have hDshape : D=(15+q)::F := by
    have hh : (17+1)%10+(17+q)%10=15+q :=
      (seventeen_phase40_arithmetic q 0 hq (by decide)).1
    rw [hDword,aligned_cons]
    change ((17+1)%10+(17+q)%10)::F=(15+q)::F
    rw [hh]
  have hF : bounded F := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem (15+q) hx
  have hfull : (7+q)::seventeenPhase40Tail q F=R++[10] :=
    (phase40_seventeen_complete_factor q F hq hF).symm.trans
      (by simpa only [hDshape] using hmap)
  cases R with
  | nil =>
    have hh : 7+q=10 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) hfull
    exact False.elim (seven_plus_ne_ten q hq hh)
  | cons r X =>
    have hc : (7+q)::seventeenPhase40Tail q F=r::(X++[10]) := by
      simpa only [List.cons_append] using hfull
    have hX : bounded X := fun x hx => hR x (List.mem_cons_of_mem r hx)
    have hRshape : r::X=(7+q)::X := by rw [(List.cons.inj hc).1]
    exact ⟨F,X,hPne,hF,hX,hDshape,rfl,hRshape,(List.cons.inj hc).2⟩

/-- The actual M44 second3 is joined to the same L43 reverse outlet. -/
theorem aligned_nine_three_sources
    (L M B : List Nat) (hL : bounded L)
    (hHead : L.headD 0=9) (hLr : exitCarry L.reverse 0=1)
    (hMword : M=aligned L 0 0) (hMshape : M=9::3::B) :
    ∃ K : List Nat, L=9::11::K ∧ bounded K ∧ exitCarry K.reverse 0=1 := by
  cases L with
  | nil =>
    have hh : (0:Nat)=9 := by simpa only [List.headD_nil] using hHead
    exact False.elim ((by decide : (0:Nat)≠9) hh)
  | cons l A =>
    have hl : l=9 := by simpa only [List.headD_cons] using hHead
    subst l
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem 9 hx)
    have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hquot : (9+exitCarry A.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
    have hr1 : exitCarry A.reverse 0=1 :=
      nine_reverse_port (exitCarry A.reverse 0) hr hquot
    have hM : M=9::aligned A 0 0 := by
      simpa only [aligned_cons,hr1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv] using hMword
    have hAword : aligned A 0 0=3::B :=
      (List.cons.inj (hM.symm.trans hMshape)).2
    cases A with
    | nil =>
      have hh : ([] : List Nat)=3::B := hAword
      cases hh
    | cons a K =>
      have ha : a≤18 := hA a List.mem_cons_self
      have hK : bounded K := fun x hx => hA x (List.mem_cons_of_mem a hx)
      have hs : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
      have hqa : (a+exitCarry K.reverse 0)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hr1
      have hh : a%10+(a+exitCarry K.reverse 0)%10=3 := by
        simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using
          congrArg (fun A : List Nat => A.headD 0) hAword
      have hv := three_aligned_high_source a (exitCarry K.reverse 0) ha hs hqa hh
      exact ⟨K,by rw [hv.1],hK,hv.2⟩

/-- The complete phase42 equation, not an isolated head premise, fixes
both actual reflected outlets. The aligned tail still uses low0/high1. -/
theorem phase42_ten_seventeen_ports
    (q : Nat) (X N K : List Nat) (hq : q≤1) (hX : bounded X) (hN : bounded N)
    (hNword : N=aligned (6::(7+q)::X) 0 1)
    (hmap : phase42AfterFifteen N=(9::11::K)++[4]) :
    q=1 ∧ exitCarry X.reverse 1=1 := by
  let s := exitCarry X.reverse 1
  have hs : s≤1 := exit_bound X.reverse 1 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hbase := phase42_selected_arithmetic q s 0 hq hs (by decide)
  have hRr : exitCarry ((7+q)::X).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hbase.1
  let n := 14+2*q+s
  let Y := aligned X 0 1
  have hNfirst : N=12::aligned ((7+q)::X) 0 1 := by
    simpa only [aligned_cons,hRr,Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,
      Nat.reduceAdd] using hNword
  have hNshape : N=12::n::Y := by
    rw [hNfirst,aligned_cons]
    change 12::((7+q)%10+(7+q+s)%10)::aligned X ((7+q)/10) 1=12::n::Y
    rw [hbase.2.1,hbase.2.2.1]
  have hY : bounded Y := by
    intro x hx
    apply hN x
    rw [hNshape]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem n hx)
  have he : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have harith := phase42_selected_arithmetic q s (exitCarry Y.reverse 0) hq hs he
  have hnr : (n+exitCarry Y.reverse 0)/10=1 := harith.2.2.2.1
  have hsecond : (n+1)%10+3=11 := by
    have hh := congrArg (fun A : List Nat => A.tail.headD 0) hmap
    simpa only [hNshape,phase42AfterFifteen,digits,exitCarry,
      phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,List.reverse_cons,exit_append,hnr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hlinear : 8+2*q+s=11 := harith.2.2.2.2.symm.trans hsecond
  exact phase42_selected_ports q s hq hs hlinear

/-- Both possible empty targets are explicit. A zero first coefficient
in F makes the actual reflected outlet0 and the output head7. -/
theorem seventeen_phase40_small_high_impossible
    (P F X : List Nat) (hP : bounded P) (hPne : P≠[])
    (hF : bounded F) (hX : bounded X)
    (hPsmall : P.headD 0≤9) (hPr : exitCarry P.reverse 1=1)
    (hFword : F=aligned P 1 1)
    (hcut : seventeenPhase40Tail 1 F=X++[10])
    (hXr : exitCarry X.reverse 1=1) : False := by
  obtain ⟨p,A,hPword⟩ := List.exists_cons_of_ne_nil hPne
  have hA : bounded A := by
    intro x hx
    apply hP x
    rw [hPword]
    exact List.mem_cons_of_mem p hx
  have hp : p≤9 := by simpa only [hPword,List.headD_cons] using hPsmall
  have ha : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hq : (p+exitCarry A.reverse 1)/10=1 := by
    simpa only [hPword,List.reverse_cons,exit_append,exitCarry] using hPr
  have hval := small_high_head p (exitCarry A.reverse 1) hp ha hq
  let G := aligned A 1 1
  have hFshape : F=0::G := by
    simpa only [hPword,hval.1,aligned_cons,hval.2,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] using hFword
  have hG : bounded G := by
    intro x hx
    apply hF x
    rw [hFshape]
    exact List.mem_cons_of_mem 0 hx
  have hg : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hFr : exitCarry F.reverse 1=0 := by
    simpa only [hFshape,List.reverse_cons,exit_append,exitCarry] using
      zero_head_quotient (exitCarry G.reverse 1) hg
  have hheadFormula : (seventeenPhase40Tail 1 F).headD 0=
      (0+1)%10+(5+1+exitCarry F.reverse 1) := by
    simp only [hFshape,seventeenPhase40Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons]
  have hfirst : (seventeenPhase40Tail 1 F).headD 0=7 := by
    simpa only [hFr,Nat.reduceAdd,Nat.reduceMod] using hheadFormula
  cases X with
  | nil =>
    have hh : (7:Nat)=10 := hfirst.symm.trans
      (by simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) hcut)
    exact (by decide : (7:Nat)≠10) hh
  | cons x Z =>
    have hx : (7:Nat)=x := hfirst.symm.trans
      (by simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) hcut)
    have hZ : bounded Z := fun y hy => hX y (List.mem_cons_of_mem x hy)
    have hz : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
      (fun y hy => hZ y (List.mem_reverse.mp hy))
    have hbad : (7+exitCarry Z.reverse 1)/10=1 := by
      simpa only [←hx,List.reverse_cons,exit_append,exitCarry] using hXr
    exact seven_head_no_high (exitCarry Z.reverse 1) hz hbad

/-- The same phase38 word supplies the upper bound used in the complete
phase40/42 contradiction. No physical or K2/K3 premise is invented. -/
theorem phase38_phase40_phase42_seventeen_impossible
    (R38 P D R N L M B : List Nat)
    (hR38 : bounded R38) (hP : bounded P) (hD : bounded D)
    (hR : bounded R) (hN : bounded N) (hL : bounded L)
    (h38 : phase8Prefix R38 8=11::6::10::17::P)
    (hDword : D=aligned (17::P) 1 1)
    (h40 : phase40FourteenTail 1 D=R++[10])
    (hNword : N=aligned (6::R) 0 1)
    (h42 : phase42AfterFifteen N=L++[4])
    (hLhead : L.headD 0=9) (hLr : exitCarry L.reverse 0=1)
    (hMword : M=aligned L 0 0) (hMshape : M=9::3::B) : False := by
  obtain ⟨F,X,hPne,hF,hX,hDshape,hFword,hRshape,hcut⟩ :=
    phase40_seventeen_complete_sources P D R hP hD hR hDword h40
  obtain ⟨K,hLshape,hK,hKr⟩ :=
    aligned_nine_three_sources L M B hL hLhead hLr hMword hMshape
  let q := exitCarry P.reverse 1
  have hq : q≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hNselected : N=aligned (6::(7+q)::X) 0 1 := by
    simpa only [hRshape] using hNword
  have h42selected : phase42AfterFifteen N=(9::11::K)++[4] := by
    simpa only [hLshape] using h42
  have hports := phase42_ten_seventeen_ports q X N K hq hX hN
    hNselected h42selected
  have hsmall : P.headD 0≤9 :=
    (phase38_ten_seventeen_following_upper R38 P hR38 hPne h38).2
  have hcut1 : seventeenPhase40Tail 1 F=X++[10] := by
    have hPr1 : exitCarry P.reverse 1=1 := hports.1
    simpa only [hPr1] using hcut
  exact seventeen_phase40_small_high_impossible P F X hP hPne hF hX
    hsmall hports.1 hFword hcut1 hports.2

/-- All arguments are existing whole records on the identical Q.
The source17 subcase is rejected without selecting a finite inverse. -/
theorem sixteen_thirteen_ten_seventeen_impossible
    (Q : Nat → List Nat)
    (hNew : SixteenThirteenPhase38Trace Q)
    (h40 : SevenPhase40Trace Q) (hLower : SevenPhase42LowerTrace Q)
    (hEarly : SevenSevenEarlierTrace Q) (h44 : SixteenPhase44Trace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (h13 : (Q 45).tail.tail.tail.headD 0=13)
    (h10 : (Q 39).tail.tail.headD 0=10)
    (h17 : (Q 39).tail.tail.tail.headD 0=17) : False := by
  have hselected := earlier_ten_select
    ((Q 39).tail.tail.headD 0) ((Q 40).tail.tail.headD 0)
    ((Q 41).tail.tail.headD 0) (exitCarry (Q 41).tail.tail.tail.reverse 1)
    ((Q 42).tail.tail.headD 0) ((Q 43).tail.tail.headD 0) hNew.2 h10
  obtain ⟨a,b,c,P,D,R,hAshape,hBshape,hCshape,hP,hD,hR,
    hDword,hPr,hMap40,hCut40,hRows40⟩ := hNew.1
  have ha : a=10 := by simpa only [hAshape,List.headD_cons] using h10
  have hb : b=1 := by simpa only [hBshape,List.headD_cons] using hselected.1
  have hc : c=6 := by simpa only [hCshape,List.headD_cons] using hselected.2.1
  have hPhead : P.headD 0=17 := by
    simpa only [hAshape,List.tail_cons] using h17
  have hPne : P≠[] := by
    intro hz
    have hh : (0:Nat)=17 := by simpa only [hz,List.headD_nil] using hPhead
    exact (by decide : (0:Nat)≠17) hh
  obtain ⟨p,U,hPword⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p=17 := by simpa only [hPword,List.headD_cons] using hPhead
  have hP17 : P=17::U := by simpa only [hp] using hPword
  have hU : bounded U := by
    intro x hx
    apply hP x
    rw [hP17]
    exact List.mem_cons_of_mem 17 hx
  have hDselected : D=aligned (17::U) 1 1 := by
    simpa only [hP17] using hDword
  have h40selected : phase40FourteenTail 1 D=R++[10] := by
    simpa only [hb] using hCut40
  obtain ⟨A40,B40,C40,hQ39,hAactual,hRest40⟩ := h40
  have hA40word : A40=10::17::U :=
    hAactual.trans (by simpa only [ha,hP17] using hAshape)
  have hQ39word : Q 39=11::6::10::17::U :=
    hQ39.trans (congrArg (fun A : List Nat => 11::6::A) hA40word)
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have h38 : phase8Prefix R38 8=11::6::10::17::U :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39word)
  obtain ⟨C42,N42,L42,hQ41,hCactual,hC42ne,hC42f,hC42r,hN42word,
    hN42,hN42ne,hQ42,hQ43,hL42,hL42ne,hFull42,hCut42,hNC,hLN,hLow,hLowQ⟩ := hLower
  have hC42word : C42=6::R :=
    hCactual.trans (by simpa only [hc] using hCshape)
  have hNselected : N42=aligned (6::R) 0 1 := by
    simpa only [hC42word] using hN42word
  have hLhead : L42.headD 0=9 := by
    simpa only [hQ43,List.tail_cons] using hselected.2.2
  obtain ⟨LE,ME,W,N,Z,Y,H,hQ43E,hQ44E,hQ45E,hQ46E,hQ47E,hQ48E,hQ49E,
    hLE,hME,hW,hN,hZ,hY,hH,hLEne,hMEne,hWne,hNne,hZlen,hYlen,hHlen,
    hLEf,hLEr,hWf,hWr,hZf,hZr,hHf,hHr,hMEword,hNEword,hYEword,hRestEarly⟩ := hEarly
  have hLsame : LE=L42 :=
    (List.cons.inj (List.cons.inj (hQ43E.symm.trans hQ43)).2).2
  obtain ⟨M44,B44,V45,hQ44,hQ45,hM44,hB44,hM44shape,hMap44,hCut44⟩ := h44.2 h13
  have hMsame : ME=M44 :=
    (List.cons.inj (List.cons.inj (hQ44E.symm.trans hQ44)).2).2
  have hMword : M44=aligned L42 0 0 := by
    simpa only [hMsame,hLsame] using hMEword
  have hLr : exitCarry L42.reverse 0=1 := by
    simpa only [hLsame] using hLEr
  exact phase38_phase40_phase42_seventeen_impossible
    R38 U D R N42 L42 M44 B44 hR38 hU hD hR hN42 hL42
    h38 hDselected h40selected hNselected hCut42 hLhead hLr hMword hM44shape

/-- The entire preceding physical producer is a literal first conjunct. -/
theorem returning_phase43_seven_eight_sixteen_ten_ne_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((  (((((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      PhaseFortyThreeSevenEightElevenOneSixteen.ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (Q 39).tail.tail.tail.headD 0≠17) := by
  have hKeep := returning_phase43_seven_eight_sixteen_earlier_preimages Q h hsix hp hk7 h8
  have hEarly := returning_phase43_seven_seven_earlier Q h hsix hp hk7
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht16 ho13 h10 h17
  have hPhase44 : SixteenPhase44Trace Q := (hKeep.1.2 h11 hc1 ht16).2.2
  have hNew : SixteenThirteenPhase38Trace Q :=
    hKeep.2.2.2 h11 hc1 ht16 ho13
  exact sixteen_thirteen_ten_seventeen_impossible Q hNew
    hKeep.2.1.1.2.1 hEarly.1.1.2.1 hEarly.2 hPhase44
    hKeep.2.2.1.2 ho13 h10 h17

/-- The entire preceding physical producer is a literal first conjunct. -/
theorem returning_phase12_two_second9_seven_eight_sixteen_ten_ne_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((  (((((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      PhaseFortyThreeSevenEightElevenOneSixteen.ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (Q 39).tail.tail.tail.headD 0≠17) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_earlier_preimages Q h P hrow12 h9 hk7 h8
  have hEarly := returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht16 ho13 h10 h17
  have hPhase44 : SixteenPhase44Trace Q := (hKeep.1.2 h11 hc1 ht16).2.2
  have hNew : SixteenThirteenPhase38Trace Q :=
    hKeep.2.2.2 h11 hc1 ht16 ho13
  exact sixteen_thirteen_ten_seventeen_impossible Q hNew
    hKeep.2.1.1.2.1 hEarly.1.1.2.2.1 hEarly.2 hPhase44
    hKeep.2.2.1.2 ho13 h10 h17

end PhaseFortyThreeSevenEightSixteenTenSeventeen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.phase38_ten_seventeen_following_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.phase40_seventeen_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.phase40_seventeen_complete_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.aligned_nine_three_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.phase42_ten_seventeen_ports
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.seventeen_phase40_small_high_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.phase38_phase40_phase42_seventeen_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.sixteen_thirteen_ten_seventeen_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.returning_phase43_seven_eight_sixteen_ten_ne_seventeen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenSeventeen.returning_phase12_two_second9_seven_eight_sixteen_ten_ne_seventeen
