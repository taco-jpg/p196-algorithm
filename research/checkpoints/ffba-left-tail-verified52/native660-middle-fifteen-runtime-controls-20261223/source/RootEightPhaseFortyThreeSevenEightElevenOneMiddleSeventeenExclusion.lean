import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing
import Lean.PrivateName

/-! Complete same-word exclusion of the middle17 branch. Source-only until strict Lean compilation and the official same-object checker accept this exact source. All previous physical producers remain literal. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages



open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources
open PhaseFortyThreeSevenEightElevenOneTenSeventeen
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion


open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenSevenPreimages PhaseThirtyEightFortyPrefix
open PhaseThirtyNinePrefixFilters

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining


open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseThirtyEightZeroScanReverseObstruction
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseEightSixteenPrefix

macro "o17_following_low_one" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.following_low_one))
macro "o17_three_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.phase40_three_head_upper))
macro "o17_three_add_mod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.three_add_mod))

namespace PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion

def SeventeenFollowingRows (p q d e : Nat) : Prop :=
  (p=14 ∧ q=0 ∧ d=9 ∧ e=0) ∨
  (p=18 ∧ q=1 ∧ d=18)

/-- The complete phase42 residual after the actual source17,5. -/
def seventeenFollowingPhase42 (Y : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 0++[2+exitCarry Y 0])
    ((5+exitCarry Y.reverse 0)::(digits Y.reverse 0).reverse)

private theorem phase42_thirteen_scalar (r s n e : Nat)
    (hr : r≤13) (hs : s≤1) (he : e≤1)
    (hport : (r+s)/10=1)
    (hn : n=r%10+(r+s)%10)
    (hhead : (n+1)%10+(17+(n+e)/10)%10=13) :
    r=12 ∧ s=1 ∧ n=5 := by
  have hrCases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨
      r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have heCases : e=0 ∨ e=1 := by omega
  rcases hrCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    subst n <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hport hhead ⊢ <;>
    first | decide | omega

private theorem phase40_following_twelve_scalar (p q d e : Nat)
    (hp : p≤18) (hq : q≤1) (he : e≤1)
    (hport : (p+q)/10=1)
    (hd : d=(p+1)%10+(p+q)%10)
    (hhead : d%10+3+(d+e)/10=12) :
    SeventeenFollowingRows p q d e := by
  have hpCases : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨
      p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨
      p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  have heCases : e=0 ∨ e=1 := by omega
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    rcases hqCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    subst d <;>
    simp only [SeventeenFollowingRows,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      at hport hhead ⊢ <;>
    first | decide | omega

private theorem reverse_zero_large_head_scalar (u q f : Nat)
    (hu : u≤18) (hq : q≤1) (hport : (u+q)/10=0)
    (hf : f=(u+1)%10+(u+q)%10) (hf9 : f≤9) (h5 : 5≤u) :
    u=9 ∧ q=0 ∧ f=9 := by
  constructor
  · omega
  · constructor <;> omega

/-- Both complete terminal maps select the actual phase41 following12
and its two possible phase39 ancestors, with the same remaining words. -/
theorem seventeen_phase40_phase42_following_sources
    (P D R N K : List Nat)
    (hP : bounded P) (hD : bounded D) (hR : bounded R) (hN : bounded N)
    (hPr : exitCarry P.reverse 1=1) (hRr : exitCarry R.reverse 1=1)
    (hDword : D=aligned P 1 1)
    (h40 : phase40FourteenTail 3 D=R++[10])
    (hNword : N=aligned (8::R) 0 1)
    (h42 : phase42AfterFifteen N=(14::13::K)++[4]) :
    ∃ (p d : Nat) (U F X Y : List Nat),
      P=p::U ∧ D=d::F ∧ R=12::X ∧ N=17::5::Y ∧
      bounded U ∧ bounded F ∧ bounded X ∧ bounded Y ∧
      F=aligned U 1 1 ∧ Y=aligned X 1 1 ∧
      exitCarry X.reverse 1=1 ∧
      SeventeenFollowingRows p (exitCarry U.reverse 1) d (exitCarry F.reverse 1) ∧
      elevenFollowingPhase40 d F=X++[10] ∧
      seventeenFollowingPhase42 Y=K++[4] := by
  cases P with
  | nil =>
    have hh := h40
    rw [hDword] at hh
    change [8]=R++[10] at hh
    have hl := congrArg (fun Z : List Nat => Z.getLastD 0) hh
    change (8:Nat)=(R++[10]).getLastD 0 at hl
    have hbad : (8:Nat)=10 := by simpa only [List.getLastD_concat] using hl
    exact False.elim ((by decide : (8:Nat)≠10) hbad)
  | cons p U =>
    have hp : p≤18 := hP p List.mem_cons_self
    have hU : bounded U := fun x hx => hP x (List.mem_cons_of_mem p hx)
    let q := exitCarry U.reverse 1
    have hq : q≤1 := exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hPport : (p+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hPr
    have hplow : (p+1)/10=1 := o17_following_low_one p q hp hq hPport
    let d := (p+1)%10+(p+q)%10
    let F := aligned U 1 1
    have hDshape : D=d::F := by
      rw [hDword,aligned_cons]
      change d::aligned U ((p+1)/10) 1=d::F
      rw [hplow]
    have hF : bounded F := by
      intro x hx
      apply hD x
      rw [hDshape]
      exact List.mem_cons_of_mem d hx
    let e := exitCarry F.reverse 1
    have he : e≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hDr : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hDreverse : exitCarry D.reverse 1=(d+e)/10 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,e]
    cases R with
    | nil =>
      have hNshape : N=[17] := hNword
      have hh := congrArg (fun Z : List Nat => Z.tail.headD 0) h42
      rw [hNshape] at hh
      change (10:Nat)=13 at hh
      exact False.elim ((by decide : (10:Nat)≠13) hh)
    | cons r X =>
      have hX : bounded X := fun x hx => hR x (List.mem_cons_of_mem r hx)
      let s := exitCarry X.reverse 1
      have hs : s≤1 := exit_bound X.reverse 1 (by decide)
        (fun x hx => hX x (List.mem_reverse.mp hx))
      have hRport : (r+s)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hRr
      have hhead0 : d%10+(3+(d+e)/10)%10=r := by
        simpa only [hDshape,phase40FourteenTail,digits,exitCarry,
          phase39_prefix_reverse_digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,List.reverse_cons,exit_append,Nat.reduceAdd,
          Nat.reduceDiv,Nat.add_zero] using
            congrArg (fun Z : List Nat => Z.headD 0) h40
      have hhead40 : d%10+(3+exitCarry D.reverse 1)%10=r := by
        simpa only [hDreverse] using hhead0
      have hr13 : r≤13 := by
        rw [←hhead40]
        exact o17_three_head_upper d (exitCarry D.reverse 1) hDr
      let n := r%10+(r+s)%10
      let Y := aligned X (r/10) 1
      have hNfirst : N=17::aligned (r::X) 0 1 := by
        simpa only [aligned_cons,hRr,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv] using hNword
      have hNshape : N=17::n::Y := by
        simpa only [hNfirst,aligned_cons,Nat.add_zero,n,Y,s]
      have hY : bounded Y := by
        intro x hx
        apply hN x
        rw [hNshape]
        exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem n hx)
      have hYr : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
      have hsecond : (n+1)%10+(17+(n+exitCarry Y.reverse 0)/10)%10=13 := by
        simpa only [hNshape,phase42AfterFifteen,digits,exitCarry,
          phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,List.reverse_cons,exit_append,
          Nat.reduceAdd,Nat.reduceDiv] using
            congrArg (fun Z : List Nat => Z.tail.headD 0) h42
      have hselected := phase42_thirteen_scalar r s n (exitCarry Y.reverse 0)
        hr13 hs hYr hRport rfl hsecond
      have hr12 : r=12 := hselected.1
      have hs1 : s=1 := hselected.2.1
      have hn5 : n=5 := hselected.2.2
      have hRshape : r::X=12::X := by rw [hr12]
      have hNshape5 : N=17::5::Y := by simpa only [hn5] using hNshape
      have hYword : Y=aligned X 1 1 := by
        change aligned X (r/10) 1=aligned X 1 1
        rw [hr12]
      have hXr : exitCarry X.reverse 1=1 := hs1
      have hforty : d%10+3+(d+e)/10=12 := by
        have hh : d%10+(3+(d+e)/10)%10=12 := by
          simpa only [hr12] using hhead0
        have hdquot : (d+e)/10≤1 := by simpa only [hDreverse] using hDr
        rw [o17_three_add_mod ((d+e)/10) hdquot] at hh
        omega
      have hrows : SeventeenFollowingRows p (exitCarry U.reverse 1) d
          (exitCarry F.reverse 1) :=
        phase40_following_twelve_scalar p q d e hp hq he hPport rfl hforty
      have hcut40 : elevenFollowingPhase40 d F=X++[10] := by
        simpa only [hDshape,phase40FourteenTail,elevenFollowingPhase40,
          digits,exitCarry,phase39_prefix_reverse_digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.add_zero] using congrArg List.tail h40
      have hmod : (5+exitCarry Y.reverse 0)%10=5+exitCarry Y.reverse 0 := by omega
      have hcut42 : seventeenFollowingPhase42 Y=K++[4] := by
        simpa only [hNshape5,phase42AfterFifteen,seventeenFollowingPhase42,
          digits,exitCarry,phase39_prefix_reverse_digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,
          hmod] using congrArg (fun Z : List Nat => Z.tail.tail) h42
      exact ⟨p,d,U,F,X,Y,rfl,hDshape,hRshape,hNshape5,
        hU,hF,hX,hY,rfl,hYword,hXr,hrows,hcut40,hcut42⟩

/-- In the actual source14 branch, the two remaining full maps and
the genuine reverse-zero target force the same next source head at most4. -/
theorem seventeen_fourteen_following_upper
    (U F X Y K : List Nat)
    (hU : bounded U) (hX : bounded X) (hY : bounded Y)
    (hUr : exitCarry U.reverse 1=0) (hFr : exitCarry F.reverse 1=0)
    (hFword : F=aligned U 1 1) (hYword : Y=aligned X 1 1)
    (h40 : elevenFollowingPhase40 9 F=X++[10])
    (h42 : seventeenFollowingPhase42 Y=K++[4])
    (hKr : exitCarry K.reverse 0=0) (hKne : K≠[]) :
    U.headD 0≤4 := by
  cases U with
  | nil => exact (by decide : (0:Nat)≤4)
  | cons u V =>
    have hu : u≤18 := hU u List.mem_cons_self
    have hV : bounded V := fun x hx => hU x (List.mem_cons_of_mem u hx)
    let q := exitCarry V.reverse 1
    have hq : q≤1 := exit_bound V.reverse 1 (by decide)
      (fun x hx => hV x (List.mem_reverse.mp hx))
    have hport : (u+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hUr
    let f := (u+1)%10+(u+q)%10
    let G := aligned V ((u+1)/10) 1
    have hFshape : F=f::G := by
      simpa only [aligned_cons] using hFword
    have hFout : (f+exitCarry G.reverse 1)/10=0 := by
      simpa only [hFshape,List.reverse_cons,exit_append,exitCarry] using hFr
    have hf9 : f≤9 := by omega
    by_cases hu4 : u≤4
    · simpa only [List.headD_cons] using hu4
    · have hu5 : 5≤u := by omega
      have hv := reverse_zero_large_head_scalar u q f hu hq hport rfl hf9 hu5
      have hFshape9 : F=9::G := by simpa only [hv.2.2] using hFshape
      have hhead40 : (18:Nat)=(X++[10]).headD 0 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) h40
        rw [elevenFollowingPhase40,hFr] at hh
        simpa only [hFshape9,digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hh
      cases X with
      | nil =>
        have hbad : (18:Nat)=10 := by
          simpa only [List.nil_append,List.headD_cons] using hhead40
        exact False.elim ((by decide : (18:Nat)≠10) hbad)
      | cons x A =>
        have hx18 : x=18 := by
          have hh : (18:Nat)=x := by
            simpa only [List.cons_append,List.headD_cons] using hhead40
          exact hh.symm
        have hA : bounded A := fun z hz => hX z (List.mem_cons_of_mem x hz)
        let s := exitCarry A.reverse 1
        have hs : s≤1 := exit_bound A.reverse 1 (by decide)
          (fun z hz => hA z (List.mem_reverse.mp hz))
        let y := (18+1)%10+(18+s)%10
        let B := aligned A 1 1
        have hYshape : Y=y::B := by
          simpa only [hx18,aligned_cons,Nat.reduceAdd,Nat.reduceDiv] using hYword
        have hy : 17≤y ∧ y≤18 := by
          dsimp [y]
          omega
        have hYr : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
          (fun z hz => hY z (List.mem_reverse.mp hz))
        have hYport : exitCarry Y.reverse 0=(y+exitCarry B.reverse 0)/10 := by
          simp only [hYshape,List.reverse_cons,exit_append,exitCarry]
        have hYr1 : exitCarry Y.reverse 0=1 := by omega
        obtain ⟨k,VK,hKshape⟩ := List.exists_cons_of_ne_nil hKne
        have hKport : (k+exitCarry VK.reverse 0)/10=0 := by
          simpa only [hKshape,List.reverse_cons,exit_append,exitCarry] using hKr
        have hk9 : k≤9 := by omega
        have hhead42 : y%10+6=k := by
          have hh := congrArg (fun W : List Nat => W.headD 0) h42
          rw [seventeenFollowingPhase42,hYr1] at hh
          simpa only [hYshape,hKshape,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,Nat.reduceAdd] using hh
        have hbad : False := by omega
        exact False.elim hbad

/-- The complete phase38 map excludes both remaining ancestors:
the14 branch has incompatible next-head bounds, and the18 branch
violates the finite-list scan induction. -/
theorem seventeen_complete_earlier_maps_impossible
    (R38 P D R N K : List Nat)
    (h38 : bounded R38) (hP : bounded P) (hD : bounded D)
    (hR : bounded R) (hN : bounded N)
    (hPr : exitCarry P.reverse 1=1) (hRr : exitCarry R.reverse 1=1)
    (hDword : D=aligned P 1 1)
    (h40 : phase40FourteenTail 3 D=R++[10])
    (hNword : N=aligned (8::R) 0 1)
    (h42 : phase42AfterFifteen N=(14::13::K)++[4])
    (hKr : exitCarry K.reverse 0=0) (hKne : K≠[])
    (hMap38 : phase8Prefix R38 8=11::6::11::P) : False := by
  obtain ⟨p,d,U,F,X,Y,hPshape,hDshape,hRshape,hNshape,
    hU,hF,hX,hY,hFword,hYword,hXr,hRows,hCut40,hCut42⟩ :=
    seventeen_phase40_phase42_following_sources P D R N K
      hP hD hR hN hPr hRr hDword h40 hNword h42
  rcases hRows with h14 | h18
  · have hUr : exitCarry U.reverse 1=0 := h14.2.1
    have hFr : exitCarry F.reverse 1=0 := h14.2.2.2
    have hUne : U≠[] := by
      intro hz
      have hbad : (1:Nat)=0 := by
        simpa only [hz,List.reverse_nil,exitCarry] using hUr
      exact (by decide : (1:Nat)≠0) hbad
    have h38selected : phase8Prefix R38 8=11::6::11::14::U := by
      simpa only [hPshape,h14.1] using hMap38
    have hLower : 5≤U.headD 0 :=
      phase38_prefix_eleven_fourteen_following_lower R38 U h38 hUne h38selected
    have h40selected : elevenFollowingPhase40 9 F=X++[10] := by
      simpa only [h14.2.2.1] using hCut40
    have hUpper : U.headD 0≤4 :=
      seventeen_fourteen_following_upper U F X Y K hU hX hY hUr hFr
        hFword hYword h40selected hCut42 hKr hKne
    omega
  · have h38selected : phase8Prefix R38 8=11::6::11::18::U := by
      simpa only [hPshape,h18.1] using hMap38
    exact phase38_prefix_eleven_eighteen_reverse_impossible R38 U h38 hU
      h18.2.1 h38selected

/-- All witnesses come from the same actual Q. The complete joined
phase42 trace, original phase40 trace and terminal phase37–40 trace
supply the two full cuts and the exact phase38 scan used above. -/
theorem middle_seventeen_same_Q_impossible
    (Q : Nat → List Nat) (hJoined : MiddleSeventeenPhase42JoinedTrace Q)
    (h40 : SevenPhase40Trace Q) (h37 : PhaseThirtySevenFortyTerminalTrace Q) :
    False := by
  have hPhase44 := hJoined.1.1
  have hNew := hJoined.1.2.1
  have hLower := hJoined.1.2.2
  obtain ⟨h14,hKactual0,h11,h3,h8,hRactual1,h17⟩ := hJoined.2
  obtain ⟨a,b,c,P,D,R,hAshape,hBshape,hCshape,hP,hD,hR,
    hDword,hPr,hMap40,hCut40,hRows40⟩ := hNew.1
  have ha : a=11 := by simpa only [hAshape,List.headD_cons] using h11
  have hb : b=3 := by simpa only [hBshape,List.headD_cons] using h3
  have hc : c=8 := by simpa only [hCshape,List.headD_cons] using h8
  have hRr : exitCarry R.reverse 1=1 := by
    simpa only [hCshape,List.tail_cons] using hRactual1
  have h40selected : phase40FourteenTail 3 D=R++[10] := by
    simpa only [hb] using hCut40
  obtain ⟨A40,B40,C40,hQ39,hAactual,hRest40⟩ := h40
  have hA40shape : A40=11::P :=
    hAactual.trans (by simpa only [ha] using hAshape)
  have hQ39word : Q 39=11::6::11::P :=
    hQ39.trans (congrArg (fun A : List Nat => 11::6::A) hA40shape)
  obtain ⟨C42,N42,L42,hQ41,hCactual,hC42ne,hC42f,hC42r,hN42word,
    hN42,hN42ne,hQ42,hQ43,hL42,hL42ne,hFull42,hCut42,hNC,hLN,hLow,hLowQ⟩ := hLower
  have hC42shape : C42=8::R :=
    hCactual.trans (by simpa only [hc] using hCshape)
  have hNselected : N42=aligned (8::R) 0 1 := by
    simpa only [hC42shape] using hN42word
  obtain ⟨l,K,M,A,S,hQ43phase44,hQ44,hQ45,hK,hM,hA,hS,hKne,hRest44⟩ := hPhase44
  have hl14 : l=14 := by
    simpa only [hQ43phase44,List.tail_cons,List.headD_cons] using h14
  have hKr : exitCarry K.reverse 0=0 := by
    simpa only [hQ43phase44,List.tail_cons] using hKactual0
  have hLshape : L42=14::13::K := by
    have hsame := (List.cons.inj (List.cons.inj (hQ43.symm.trans hQ43phase44)).2).2
    simpa only [hl14] using hsame
  have h42selected : phase42AfterFifteen N42=(14::13::K)++[4] := by
    simpa only [hLshape] using hCut42
  obtain ⟨T38,R38,L38,hQ37,hT38,hT38ne,hTf,hTr,hR38word,hR38,hQ38,
    hL38word,hL38,hQ39L,hRest37⟩ := h37
  have hMap38 : phase8Prefix R38 8=11::6::11::P :=
    hL38word.symm.trans (hQ39L.symm.trans hQ39word)
  exact seventeen_complete_earlier_maps_impossible R38 P D R N42 K
    hR38 hP hD hR hN42 hPr hRr hDword h40selected hNselected
    h42selected hKr hKne hMap38

theorem returning_phase43_seven_eight_eleven_one_middle_seventeen_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenActualFifthRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase44Trace Q)) ∧ ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase42JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠17) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_seventeen_phase42 Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  have hJoined : MiddleSeventeenPhase42JoinedTrace Q :=
    hKeep.2.2.2 h11 hone hTargets ho
  exact middle_seventeen_same_Q_impossible Q hJoined
    hKeep.2.1.1.2.1 hKeep.2.2.1.2

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenActualFifthRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase44Trace Q)) ∧ ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase42JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠17) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_phase42 Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  have hJoined : MiddleSeventeenPhase42JoinedTrace Q :=
    hKeep.2.2.2 h11 hone hTargets ho
  exact middle_seventeen_same_Q_impossible Q hJoined
    hKeep.2.1.1.2.1 hKeep.2.2.1.2

end PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion.seventeen_phase40_phase42_following_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion.seventeen_fourteen_following_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion.seventeen_complete_earlier_maps_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion.middle_seventeen_same_Q_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion.returning_phase43_seven_eight_eleven_one_middle_seventeen_exclusion
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion.returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_exclusion
