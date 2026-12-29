import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor

/-! The same phase40/42 maps exclude the correlated X-head4/K-head10 arm.
Every earlier producer, actual carry and complete terminal map is retained.
This source is uncompiled. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters

macro "ffba_middle_four_reverse_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.reverse_head))

macro "ffba_middle_four_tail_reverse_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.tail_reverse_bound))

macro "ffba_middle_four_eleven_arithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor.eleven_boundary_arithmetic))

private theorem small_pad_arithmetic (q : Nat) (hq : q≤1) :
    (1+q)%10=1+q ∧ (8+q)%10=8+q ∧ (12+q)%10=2+q ∧
      (4+q)/10=0 ∧ 4%10+(4+q)%10=8+q := by
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem four_first_rows (d r : Nat)
    (hd : d≤18) (hr : r≤1)
    (h : d%10+1+(d+r)/10=4) : d=3 ∨ d=12 := by
  have hdChoices : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨
      d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨
      d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 := by omega
  have hrChoices : r=0 ∨ r=1 := by omega
  rcases hdChoices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrChoices with rfl | rfl <;> omega

private theorem twelve_five_rows (b r : Nat)
    (hb : b≤18) (hr : r≤1)
    (h : (b+1)%10+2+(b+r)/10=5) : b=2 ∨ b=11 := by
  have hbChoices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨
      b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨
      b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hrChoices : r=0 ∨ r=1 := by omega
  rcases hbChoices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrChoices with rfl | rfl <;> omega

private theorem four_five_rows (d b r : Nat)
    (hd : d=3 ∨ d=12) (hb : b≤18) (hr : r≤1)
    (h : (b+d/10)%10+(d+(b+r)/10)%10=5) : b=2 ∨ b=11 := by
  rcases hd with rfl | rfl
  · apply ffba_middle_thirteen_five_source_heads b r hb hr
    omega
  · apply twelve_five_rows b r hb hr
    omega

private theorem four_following_pad_lower (d r n : Nat)
    (hd : d=3 ∨ d=12) (hr : r≤1) :
    2≤n+(d+r)%10 := by
  rcases hd with rfl | rfl <;> omega

private theorem four_five_pad_bounds (d b r : Nat)
    (hd : d=3 ∨ d=12) (hb : b=2 ∨ b=11) (hr : r≤1) :
    (b+d/10)/10≤1 ∧ (b+r)%10≤3 := by
  rcases hd with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals exact ⟨by decide,by omega⟩

private theorem four_empty_bound (i p : Nat) (hi : i≤1) (hp : p≤3) :
    (4+i)+p≤12 := by
  omega

private theorem four_second_zero (q e : Nat) (hq : q≤1) (he : e≤1)
    (h : (8+q+1)%10+2+(8+q+e)/10=11) : q=0 := by
  omega

private theorem eight_ten_source_rows (m e : Nat)
    (hm : m≤18) (he : e≤1)
    (h : m%10+8+(m+e)/10=10) : m=2 ∨ m=11 := by
  apply ffba_middle_thirteen_five_source_heads m e hm he
  omega

private theorem zero_aligned_rows (y z m : Nat)
    (hy : y≤18) (hz : z≤1) (hquot : (y+z)/10=0)
    (hm : m=y%10+(y+z)%10) (hset : m=2 ∨ m=11) :
    y/10=0 ∧ ((y=1 ∧ z=0 ∧ m=2) ∨ (y=5 ∧ z=1 ∧ m=11)) := by
  have hy9 : y≤9 := by omega
  refine ⟨by omega,?_⟩
  rcases hset with h2 | h11
  · exact Or.inl ⟨by omega,by omega,h2⟩
  · exact Or.inr ⟨by omega,by omega,h11⟩

private theorem zero_source_inlet (y z : Nat) (h : (y+z)/10=0) :
    y/10=0 := by
  omega

private theorem small_high_aligned_head (z u e m : Nat)
    (hz : z≤12) (hu : u≤1) (he : e≤1)
    (hquot : (z+u)/10=1) (hm : m=z%10+(z+u)%10) :
    (m+1)%10+1+(m+e)/10≤7 := by
  omega

private theorem small_reverse_impossible (a r : Nat)
    (ha : a≤7) (hr : r≤1) (h : (a+r)/10=1) : False := by
  omega

def phase40FourRemainder (B : List Nat) (i p : Nat) : List Nat :=
  List.zipWith (·+·) (digits B i++[4+exitCarry B i])
    (p::(digits B.reverse 1).reverse)

def phase42FourRemainder (H : List Nat) : List Nat :=
  List.zipWith (·+·) (digits H 1++[2+exitCarry H 1])
    ((1+exitCarry H.reverse 0)::(digits H.reverse 0).reverse)

theorem phase40_four_remainder_cons
    (a : Nat) (A : List Nat) (i p : Nat) :
    phase40FourRemainder (a::A) i p=
      ((a+i)%10+p)::phase40FourRemainder A ((a+i)/10)
        ((a+exitCarry A.reverse 1)%10) := by
  simp only [phase40FourRemainder,digits,exitCarry,List.cons_append,
    phase39_prefix_reverse_digits,List.zipWith_cons_cons]

private theorem four_remainder_head_upper
    (B : List Nat) (i p : Nat) (hi : i≤1) (hp : p≤3) :
    (phase40FourRemainder B i p).headD 0≤12 := by
  cases B with
  | nil =>
    change (4+i)+p≤12
    exact four_empty_bound i p hi hp
  | cons b F =>
    change (b+i)%10+p≤12
    have hm : (b+i)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact Nat.add_le_add hm hp

/-- The full phase40 target4 fixes source3/12 and the actual next residual. -/
theorem phase40_four_sources
    (D Y : List Nat) (hD : bounded D)
    (hmap : phase40FourteenTail 1 D=(4::Y)++[10]) :
    ∃ d B, D=d::B ∧ d≤18 ∧ bounded B ∧ (d=3 ∨ d=12) ∧
      phase40FourRemainder B (d/10)
        ((d+exitCarry B.reverse 1)%10)=Y++[10] := by
  cases D with
  | nil =>
    have hh : (6:Nat)=4 := congrArg (fun X : List Nat => X.headD 0) hmap
    exact False.elim ((by decide : (6:Nat)≠4) hh)
  | cons d B =>
    have hd : d≤18 := hD d List.mem_cons_self
    have hB : bounded B := fun x hx => hD x (List.mem_cons_of_mem d hx)
    have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hDr : exitCarry (d::B).reverse 1≤1 :=
      exit_bound (d::B).reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    have hp := (small_pad_arithmetic (exitCarry (d::B).reverse 1) hDr).1
    have hm : phase40FourRemainder (d::B) 0
        (1+exitCarry (d::B).reverse 1)=(4::Y)++[10] := by
      simpa only [phase40FourteenTail,phase40FourRemainder,hp,
        Nat.reduceAdd,Nat.reduceDiv] using hmap
    have he := List.cons.inj
      ((phase40_four_remainder_cons d B 0 (1+exitCarry (d::B).reverse 1)).symm.trans hm)
    have hh : d%10+1+(d+exitCarry B.reverse 1)/10=4 := by
      simpa only [Nat.add_zero,Nat.add_assoc,List.reverse_cons,exit_append,exitCarry] using he.1
    have hrows := four_first_rows d (exitCarry B.reverse 1) hd hr hh
    exact ⟨d,B,rfl,hd,hB,hrows,by simpa only [Nat.add_zero] using he.2⟩

theorem phase40_four_following_lower
    (D Y : List Nat) (hD : bounded D) (hYne : Y≠[])
    (hmap : phase40FourteenTail 1 D=(4::Y)++[10]) :
    2≤Y.headD 0 := by
  obtain ⟨d,B,hDshape,hd,hB,hrows,hcut⟩ := phase40_four_sources D Y hD hmap
  have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hu : 2≤(phase40FourRemainder B (d/10)
      ((d+exitCarry B.reverse 1)%10)).headD 0 := by
    cases B with
    | nil =>
      change 2≤(4+d/10)+(d+1)%10
      exact four_following_pad_lower d 1 (4+d/10) hrows (by decide)
    | cons b F =>
      change 2≤(b+d/10)%10+(d+exitCarry (b::F).reverse 1)%10
      exact four_following_pad_lower d (exitCarry (b::F).reverse 1)
        ((b+d/10)%10) hrows hr
  obtain ⟨y,Z,hYshape⟩ := List.exists_cons_of_ne_nil hYne
  have hh : (phase40FourRemainder B (d/10)
      ((d+exitCarry B.reverse 1)%10)).headD 0=y := by
    simpa only [hYshape,List.cons_append,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hcut
  simpa only [hYshape,List.headD_cons,hh] using hu

/-- Target4,5 bounds the SAME following head, retaining the terminal10 map.
The empty output suffix has default head0; empty intermediate sources are
checked against their actual border cells. -/
theorem phase40_four_five_following_upper
    (D Z : List Nat) (hD : bounded D)
    (hmap : phase40FourteenTail 1 D=(4::5::Z)++[10]) :
    Z.headD 0≤12 := by
  cases Z with
  | nil => decide
  | cons z T =>
    obtain ⟨d,B,hDshape,hd,hB,hrows,hcut⟩ :=
      phase40_four_sources D (5::z::T) hD hmap
    cases B with
    | nil =>
      rcases hrows with rfl | rfl
      all_goals
        have hh : (8:Nat)=5 := by
          simpa only [phase40FourRemainder,digits,exitCarry,List.reverse_nil,
            List.nil_append,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
            Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd] using
            congrArg (fun X : List Nat => X.headD 0) hcut
        exact False.elim ((by decide : (8:Nat)≠5) hh)
    | cons b F =>
      have hb : b≤18 := hB b List.mem_cons_self
      have hF : bounded F := fun x hx => hB x (List.mem_cons_of_mem b hx)
      have hr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun x hx => hF x (List.mem_reverse.mp hx))
      have he := List.cons.inj
        ((phase40_four_remainder_cons b F (d/10)
          ((d+exitCarry (b::F).reverse 1)%10)).symm.trans hcut)
      have hh : (b+d/10)%10+(d+(b+exitCarry F.reverse 1)/10)%10=5 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using he.1
      have hbrows := four_five_rows d b (exitCarry F.reverse 1) hrows hb hr hh
      have hbounds := four_five_pad_bounds d b (exitCarry F.reverse 1) hrows hbrows hr
      have hu := four_remainder_head_upper F ((b+d/10)/10)
        ((b+exitCarry F.reverse 1)%10) hbounds.1 hbounds.2
      have hz : (phase40FourRemainder F ((b+d/10)/10)
          ((b+exitCarry F.reverse 1)%10)).headD 0=z := by
        simpa only [List.cons_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) he.2
      exact hz ▸ hu

theorem phase42_four_five_complete
    (H : List Nat) (hH : bounded H) :
    phase42AfterFifteen (12::8::11::H)=
      9::11::10::phase42FourRemainder H := by
  have hr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have ha := ffba_middle_four_eleven_arithmetic (exitCarry H.reverse 0) hr
  simp only [phase42AfterFifteen,phase42FourRemainder,digits,exitCarry,
    phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
    List.reverse_cons,exit_append,ha.1,ha.2,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

/-- The source high1 port and its actual small head bound constrain the
complete phase42 residual, including its empty-source border4. -/
theorem phase42_small_high_following_upper
    (Z H : List Nat) (hZ : bounded Z) (hH : bounded H)
    (hZr : exitCarry Z.reverse 1=1) (hHead : Z.headD 0≤12)
    (hHword : H=aligned Z 0 1) :
    (phase42FourRemainder H).headD 0≤7 := by
  cases Z with
  | nil =>
    have hh : H=[] := hHword
    rw [hh]
    decide
  | cons z U =>
    have hz : z≤12 := by simpa only [List.headD_cons] using hHead
    have hU : bounded U := fun x hx => hZ x (List.mem_cons_of_mem z hx)
    have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hquot : (z+exitCarry U.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
    let m := z%10+(z+exitCarry U.reverse 1)%10
    let E := aligned U (z/10) 1
    have hHshape : H=m::E := by
      simpa only [aligned_cons,Nat.add_zero,m,E] using hHword
    have hE : bounded E := by
      intro x hx
      exact hH x (by rw [hHshape]; exact List.mem_cons_of_mem m hx)
    have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hsmall := small_high_aligned_head z (exitCarry U.reverse 1)
      (exitCarry E.reverse 0) m hz hu he hquot rfl
    simpa only [hHshape,phase42FourRemainder,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_assoc] using hsmall

/-- This excludes only the correlated source4/target10 arm on identical
whole phase40/42 words. Both terminal maps remain in the hypotheses. -/
theorem phase40_phase42_four_ten_impossible
    (D X N R : List Nat)
    (hD : bounded D) (hX : bounded X) (hN : bounded N) (hR : bounded R)
    (h40 : phase40FourteenTail 1 D=X++[10])
    (hNword : N=aligned (6::X) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::10::R)++[4])
    (hXhead : X.headD 0=4) (hRr : exitCarry R.reverse 0=1) : False := by
  have hXne : X≠[] := by
    intro hn
    have hh : (0:Nat)=4 := by simpa only [hn,List.headD_nil] using hXhead
    exact (by decide : (0:Nat)≠4) hh
  obtain ⟨x,Y,hXshape⟩ := List.exists_cons_of_ne_nil hXne
  have hx : x=4 := by simpa only [hXshape,List.headD_cons] using hXhead
  have hXfour : X=4::Y := by simpa only [hx] using hXshape
  have hY : bounded Y := by
    intro a ha
    exact hX a (by rw [hXfour]; exact List.mem_cons_of_mem 4 ha)
  let q := exitCarry Y.reverse 1
  have hq : q≤1 := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hArith := small_pad_arithmetic q hq
  have hXr : exitCarry (4::Y).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hArith.2.2.2.1
  let G := aligned Y 0 1
  have hNfirst : N=12::aligned (4::Y) 0 1 := by
    simpa only [hXfour,aligned_cons,hXr,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_zero] using hNword
  have hNshape : N=12::(8+q)::G := by
    rw [hNfirst,aligned_cons]
    change 12::(4%10+(4+q)%10)::aligned Y (4/10) 1=12::(8+q)::G
    rw [hArith.2.2.2.2] <;> rfl
  have hG : bounded G := by
    intro a ha
    exact hN a (by
      rw [hNshape]
      exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem (8+q) ha))
  have hTail : bounded ((8+q)::G) := by
    intro a ha
    exact hN a (by rw [hNshape]; exact List.mem_cons_of_mem 12 ha)
  have hTailr : exitCarry ((8+q)::G).reverse 0≤1 :=
    exit_bound ((8+q)::G).reverse 0 (by decide)
      (fun a ha => hTail a (List.mem_reverse.mp ha))
  have hGr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hLead := (small_pad_arithmetic (exitCarry ((8+q)::G).reverse 0)
    hTailr).2.2.1
  have hSecond0 : (8+q+1)%10+2+exitCarry ((8+q)::G).reverse 0=11 := by
    have hh := congrArg (fun A : List Nat => A.tail.headD 0) h42
    simpa only [hNshape,phase42AfterFifteen,digits,phase39_prefix_reverse_digits,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      hLead,Nat.reduceAdd,Nat.reduceDiv,Nat.add_assoc] using hh
  have hSecond : (8+q+1)%10+2+(8+q+exitCarry G.reverse 0)/10=11 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSecond0
  have hq0 : q=0 := four_second_zero q (exitCarry G.reverse 0) hq hGr hSecond
  have hYzero : exitCarry Y.reverse 1=0 := hq0
  have hNzero : N=12::8::G := by simpa only [hq0,Nat.add_zero] using hNshape
  have hYne : Y≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hYzero
    exact (by decide : (1:Nat)≠0) hh
  obtain ⟨y,Z,hYshape⟩ := List.exists_cons_of_ne_nil hYne
  have hy : y≤18 := hY y (by rw [hYshape]; exact List.mem_cons_self)
  have hZ : bounded Z := by
    intro a ha
    exact hY a (by rw [hYshape]; exact List.mem_cons_of_mem y ha)
  have hz : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
    (fun a ha => hZ a (List.mem_reverse.mp ha))
  have hYquot : (y+exitCarry Z.reverse 1)/10=0 := by
    simpa only [hYshape,List.reverse_cons,exit_append,exitCarry] using hYzero
  have hy0 := zero_source_inlet y (exitCarry Z.reverse 1) hYquot
  let m := y%10+(y+exitCarry Z.reverse 1)%10
  let H := aligned Z 0 1
  have hGshape : G=m::H := by
    dsimp only [G]
    rw [hYshape,aligned_cons]
    simpa only [Nat.add_zero,hy0,m,H]
  have hm : m≤18 := hG m (by rw [hGshape]; exact List.mem_cons_self)
  have hH : bounded H := by
    intro a ha
    exact hG a (by rw [hGshape]; exact List.mem_cons_of_mem m ha)
  have he : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hH a (List.mem_reverse.mp ha))
  have hmquot : (m+exitCarry H.reverse 0)/10≤1 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hGr
  have hEight := (small_pad_arithmetic ((m+exitCarry H.reverse 0)/10) hmquot).2.1
  have hThird : m%10+8+(m+exitCarry H.reverse 0)/10=10 := by
    have hh := congrArg (fun A : List Nat => A.tail.tail.headD 0) h42
    simpa only [hNzero,hGshape,phase42AfterFifteen,digits,
      phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,List.reverse_cons,exit_append,exitCarry,
      hEight,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.add_assoc] using hh
  have hmrows := eight_ten_source_rows m (exitCarry H.reverse 0) hm he hThird
  have hrows := (zero_aligned_rows y (exitCarry Z.reverse 1) m hy hz hYquot rfl hmrows).2
  have hLow : 2≤Y.headD 0 := phase40_four_following_lower D Y hD hYne
    (by simpa only [hXfour] using h40)
  rcases hrows with hone | hfive
  · have hh : (2:Nat)≤1 := by
      simpa only [hYshape,List.headD_cons,hone.1] using hLow
    exact (by decide : ¬((2:Nat)≤1)) hh
  · have hYfive : Y=5::Z := by simpa only [hfive.1] using hYshape
    have hXfull : X=4::5::Z := by simpa only [hYfive] using hXfour
    have hZr : exitCarry Z.reverse 1=1 := hfive.2.1
    have hGfull : G=11::H := by simpa only [hfive.2.2] using hGshape
    have hNfull : N=12::8::11::H := by simpa only [hGfull] using hNzero
    have hMap42 : phase42AfterFifteen (12::8::11::H)=(9::11::10::R)++[4] := by
      simpa only [hNfull] using h42
    have hCut : phase42FourRemainder H=R++[4] := by
      have hh := congrArg (fun A : List Nat => A.tail.tail.tail)
        ((phase42_four_five_complete H hH).symm.trans hMap42)
      simpa only [List.cons_append,List.tail_cons] using hh
    have hUpper : Z.headD 0≤12 := phase40_four_five_following_upper D Z hD
      (by simpa only [hXfull] using h40)
    have hSmall := phase42_small_high_following_upper Z H hZ hH hZr hUpper rfl
    have hRne : R≠[] := by
      intro hn
      have hh : (0:Nat)=1 := by simpa only [hn,List.reverse_nil,exitCarry] using hRr
      exact (by decide : (0:Nat)≠1) hh
    obtain ⟨r,R0,hRshape⟩ := List.exists_cons_of_ne_nil hRne
    have hh : (phase42FourRemainder H).headD 0=R.headD 0 := by
      simpa only [hRshape,List.cons_append,List.headD_cons] using
        congrArg (fun A : List Nat => A.headD 0) hCut
    have hRsmall : R.headD 0≤7 := hh ▸ hSmall
    have hBit := ffba_middle_four_tail_reverse_bound R 0 hR (by decide)
    have hQuot : (R.headD 0+exitCarry R.tail.reverse 0)/10=1 :=
      (ffba_middle_four_reverse_head R 0 hRne).symm.trans hRr
    exact small_reverse_impossible (R.headD 0) (exitCarry R.tail.reverse 0)
      hRsmall hBit hQuot

abbrev MiddleThirteenTenFourFacts (Q : Nat → List Nat) : Prop :=
  (Q 41).tail.tail.tail.headD 0=4 →
    (Q 43).tail.tail.tail.tail.headD 0=15 ∧
    exitCarry (Q 43).tail.tail.tail.tail.tail.reverse 0=0 ∧
    (Q 44).tail.tail.tail.tail.headD 0=11

/-- Keep the entire old joined producer and eliminate only its correlated
X-head4/K-head10 row. All conclusions concern the same Q. -/
theorem middle_thirteen_ten_four_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenTenJoinedTrace Q) :
    MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q := by
  refine ⟨hKeep,?_⟩
  intro hFour
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ :=
      hKeep.2.2.2.2.2.1
  have hXhead : X.headD 0=4 := by
    simpa only [hQ41,List.tail_cons,List.headD_cons] using hFour
  rcases hRows with hTen | hFifteen
  · have hKten : K=10::R := by simpa only [hTen.1] using hKshape
    have hMap : phase42AfterFifteen N=(9::11::10::R)++[4] := by
      simpa only [hKten] using h42
    exact False.elim (phase40_phase42_four_ten_impossible D X N R
      hD hX hN hR h40 hNword hMap hXhead hTen.2.1)
  · refine ⟨?_,?_,?_⟩
    · simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hFifteen.1
    · simpa only [hQ43,hKshape,List.tail_cons] using hFifteen.2.1
    · simpa only [hQ44,hAshape,List.tail_cons,List.headD_cons] using hFifteen.2.2

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
(
(
(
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10
  exact middle_thirteen_ten_four_sources Q (hKeep.2 h11 hone hTargets ho h10)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
(
(
(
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10
  exact middle_thirteen_ten_four_sources Q (hKeep.2 h11 hone hTargets ho h10)

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase40_four_remainder_cons
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase40_four_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase40_four_following_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase40_four_five_following_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase42_four_five_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase42_small_high_following_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.phase40_phase42_four_ten_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.middle_thirteen_ten_four_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four
