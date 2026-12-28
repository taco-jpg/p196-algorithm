import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources

/-! A complete phase38/40/42 pullback excludes the same actual X-prefix4,3.
Every old producer, actual carry and full terminal map remains attached.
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree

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

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources

macro "ffba_middle_four_three_scan_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_normal_step))

macro "ffba_middle_four_three_scan_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_upper))

macro "ffba_middle_four_three_scan_start" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.start_state))

private theorem three_alignment_arithmetic (q : Nat) (hq : q≤1) :
    (3+q)/10=0 ∧ (3+q)%10=3+q ∧ 3+(3+q)=6+q := by
  exact ⟨by omega,by omega,by omega⟩

private theorem four_three_phase42_arithmetic
    (q e : Nat) (hq : q≤1) (he : e≤1) :
    (6+q)/10=0 ∧ (6+q)%10=6+q ∧
    (6+q+e)/10=0 ∧ (6+q+e)%10=6+q+e ∧
    (6+q)+8=14+q := by
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem four_three_source_rows (d b r : Nat)
    (hd : d=3 ∨ d=12) (hb : b≤18) (hr : r≤1)
    (h : (b+d/10)%10+(d+(b+r)/10)%10=3) :
    b=0 ∨ (d=12 ∧ b=9 ∧ r=1) := by
  rcases hd with rfl | rfl
  · exact Or.inl (by omega)
  · by_cases hz : b=0
    · exact Or.inl hz
    · exact Or.inr ⟨rfl,by omega,by omega⟩

private theorem four_three_pad_bounds (d b r : Nat)
    (hd : d=3 ∨ d=12) (hr : r≤1)
    (hrows : b=0 ∨ (d=12 ∧ b=9 ∧ r=1)) :
    (b+d/10)/10≤1 ∧ (b+r)%10≤1 := by
  rcases hrows with rfl | ⟨rfl,rfl,rfl⟩
  · rcases hd with rfl | rfl
    all_goals exact ⟨by decide,by omega⟩
  · decide

private theorem low_border_nine (i : Nat) (hi : i≤1) : 4+i≤9 := by
  omega

private theorem bit_remainder (r : Nat) (hr : r≤1) : r%10=r := by
  omega

private theorem zero_pad_ten_source (b r : Nat)
    (hb : b≤18) (hr : r≤1) (h : b%10+r=10) :
    b=9 ∧ r=1 := by
  constructor <;> omega

private theorem three_reverse_zero_source_ten (z u m e r c : Nat)
    (hz : z≤10) (hu : u≤1) (he : e≤1) (hc : c≤1)
    (hquot : (z+u)/10=1)
    (hm : m=z%10+(z+u)%10)
    (hr : r=m%10+7+(m+e)/10)
    (hout : (r+c)/10=0) : z=10 := by
  omega

private theorem high_three_twelve_sources (p q d : Nat)
    (hp : p≤18) (hq : q≤1) (hquot : (p+q)/10=1)
    (hd : d=(p+1)%10+(p+q)%10) (hset : d=3 ∨ d=12) :
    (p+1)/10=1 ∧
      ((p=11 ∧ q=0 ∧ d=3) ∨ (p=15 ∧ q=1 ∧ d=12)) := by
  rcases hset with rfl | rfl
  · exact ⟨by omega,Or.inl ⟨by omega,by omega,rfl⟩⟩
  · exact ⟨by omega,Or.inr ⟨by omega,by omega,rfl⟩⟩

private theorem aligned_one_zero_source (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : (a+1)%10+(a+r)%10=0) : a=9 ∧ r=1 := by
  constructor <;> omega

private theorem aligned_high_nine_source (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=1)
    (h : (a+1)%10+(a+r)%10=9) : a=14 ∧ r=0 := by
  constructor <;> omega

def phase42FourThreeRemainder (q : Nat) (H : List Nat) : List Nat :=
  List.zipWith (·+·) (digits H 0++[2+exitCarry H 0])
    ((6+q+exitCarry H.reverse 0)::(digits H.reverse 0).reverse)

/-- The existing complete scan steps, with their real border, bound the
sixth target after the actual prefix11,6,10,15,9. -/
theorem phase38_prefix_ten_fifteen_nine_upper
    (R Z : List Nat) (z : Nat) (hR : bounded R)
    (hmap : PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::15::9::z::Z) :
    PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::15::9::z::Z ∧ z≤11 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    ffba_middle_four_three_scan_start (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::15::9::z::Z := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    ffba_middle_four_three_scan_step R (6::10::15::9::z::Z)
      1 (7+exitCarry R.reverse 0) 8 11 hR (by decide)
      (by intro hz; cases hz) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    ffba_middle_four_three_scan_step A0 (10::15::9::z::Z)
      i1 p1 3 6 hA0 hi1 (by intro hz; cases hz) hs1
      (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    ffba_middle_four_three_scan_step A1 (15::9::z::Z)
      i2 p2 3 10 hA1 hi2 (by intro hz; cases hz) hs2
      (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    ffba_middle_four_three_scan_step A2 (9::z::Z)
      i3 p3 7 15 hA2 hi3 (by intro hz; cases hz) hs3
      (by decide) (by decide) hcut3.symm
  let i4 := (a3+i3)/10
  let p4 := (a3+exitCarry A3.reverse 0)%10
  have hs4 : p4+i4=8+exitCarry A3.reverse 0 := hstate4
  obtain ⟨a4,A4,hR4,hA4,hi5,hcut5,hstate5⟩ :=
    ffba_middle_four_three_scan_step A3 (z::Z)
      i4 p4 8 9 hA3 hi4 (by intro hz; cases hz) hs4
      (by decide) (by decide) hcut4.symm
  have hs5 : (a4+exitCarry A4.reverse 0)%10+(a4+i4)/10=
      1+exitCarry A4.reverse 0 := hstate5
  have hu := ffba_middle_four_three_scan_upper A4 ((a4+i4)/10)
    ((a4+exitCarry A4.reverse 0)%10) 1 hA4 hs5
  have hz : z≤11 := by
    simpa only [←hcut5,List.headD_cons,Nat.reduceAdd] using hu
  exact ⟨hmap,hz⟩

private theorem phase40_remainder_head_le
    (B : List Nat) (i p : Nat) (hi : i≤1) :
    (phase40FourRemainder B i p).headD 0≤9+p := by
  cases B with
  | nil =>
    change (4+i)+p≤9+p
    exact Nat.add_le_add (low_border_nine i hi) (Nat.le_refl p)
  | cons b F =>
    change (b+i)%10+p≤9+p
    have hm : (b+i)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact Nat.add_le_add hm (Nat.le_refl p)

/-- The SAME full target4,3 retains its next low inlet, actual reflected
pad and terminal10 while selecting the complete two-cell source rows. -/
theorem phase40_four_three_sources
    (D Z : List Nat) (hD : bounded D)
    (hmap : phase40FourteenTail 1 D=(4::3::Z)++[10]) :
    ∃ (d b : Nat) (F : List Nat),
      D=d::b::F ∧ d≤18 ∧ b≤18 ∧ bounded F ∧ (d=3 ∨ d=12) ∧
      (b=0 ∨ (d=12 ∧ b=9 ∧ exitCarry F.reverse 1=1)) ∧
      phase40FourRemainder F ((b+d/10)/10)
        ((b+exitCarry F.reverse 1)%10)=Z++[10] := by
  obtain ⟨d,B,hDshape,hd,hB,hrows,hcut⟩ :=
    phase40_four_sources D (3::Z) hD hmap
  cases B with
  | nil =>
    rcases hrows with rfl | rfl
    all_goals
      have hh : (8:Nat)=3 := by
        simpa only [phase40FourRemainder,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
          Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) hcut
      exact False.elim ((by decide : (8:Nat)≠3) hh)
  | cons b F =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hF : bounded F := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have he := List.cons.inj
      ((phase40_four_remainder_cons b F (d/10)
        ((d+exitCarry (b::F).reverse 1)%10)).symm.trans hcut)
    have hh : (b+d/10)%10+(d+(b+exitCarry F.reverse 1)/10)%10=3 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using he.1
    have hselected := four_three_source_rows d b (exitCarry F.reverse 1)
      hrows hb hr hh
    exact ⟨d,b,F,hDshape,hd,hb,hF,hrows,hselected,he.2⟩

theorem phase40_four_three_following_upper
    (D Z : List Nat) (hD : bounded D)
    (hmap : phase40FourteenTail 1 D=(4::3::Z)++[10]) :
    Z.headD 0≤10 := by
  cases Z with
  | nil => decide
  | cons z T =>
    obtain ⟨d,b,F,hDshape,hd,hb,hF,hrows,hselected,hcut⟩ :=
      phase40_four_three_sources D (z::T) hD hmap
    have hr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hbounds := four_three_pad_bounds d b (exitCarry F.reverse 1)
      hrows hr hselected
    have hu := phase40_remainder_head_le F ((b+d/10)/10)
      ((b+exitCarry F.reverse 1)%10) hbounds.1
    have h10 : (phase40FourRemainder F ((b+d/10)/10)
        ((b+exitCarry F.reverse 1)%10)).headD 0≤10 :=
      Nat.le_trans hu (Nat.add_le_add (Nat.le_refl 9) hbounds.2)
    have hh : (phase40FourRemainder F ((b+d/10)/10)
        ((b+exitCarry F.reverse 1)%10)).headD 0=z := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hcut
    exact hh ▸ h10

/-- Equality at the upper bound10 selects the actual source d,0,9.
The complete remaining map and its actual reverse-one outlet are retained. -/
theorem phase40_four_three_ten_sources
    (D Z : List Nat) (hD : bounded D)
    (hmap : phase40FourteenTail 1 D=(4::3::Z)++[10])
    (hHead : Z.headD 0=10) :
    ∃ (d : Nat) (F : List Nat),
      D=d::0::9::F ∧ bounded F ∧ (d=3 ∨ d=12) ∧
      exitCarry (9::F).reverse 1=1 ∧
      phase40FourRemainder (9::F) 0 1=Z++[10] := by
  have hZne : Z≠[] := by
    intro hn
    have hh : (0:Nat)=10 := by simpa only [hn,List.headD_nil] using hHead
    exact (by decide : (0:Nat)≠10) hh
  obtain ⟨z,T,hZshape⟩ := List.exists_cons_of_ne_nil hZne
  have hz : z=10 := by simpa only [hZshape,List.headD_cons] using hHead
  obtain ⟨d,b,B,hDshape,hd,hb,hB,hrows,hselected,hcut⟩ :=
    phase40_four_three_sources D Z hD hmap
  have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hRem : (phase40FourRemainder B ((b+d/10)/10)
      ((b+exitCarry B.reverse 1)%10)).headD 0=10 := by
    simpa only [hZshape,List.cons_append,List.headD_cons,hz] using
      congrArg (fun X : List Nat => X.headD 0) hcut
  rcases hselected with rfl | ⟨rfl,rfl,hBr⟩
  · have hi : (d/10)/10=0 := by
      rcases hrows with rfl | rfl <;> decide
    have hp := bit_remainder (exitCarry B.reverse 1) hr
    have hRem0 : (phase40FourRemainder B 0 (exitCarry B.reverse 1)).headD 0=10 := by
      simpa only [Nat.zero_add,hi,hp] using hRem
    cases B with
    | nil =>
      have hh : (5:Nat)=10 := hRem0
      exact False.elim ((by decide : (5:Nat)≠10) hh)
    | cons b F =>
      have hb : b≤18 := hB b List.mem_cons_self
      have hF : bounded F := fun x hx => hB x (List.mem_cons_of_mem b hx)
      have heq : b%10+exitCarry (b::F).reverse 1=10 := hRem0
      have hchoice := zero_pad_ten_source b (exitCarry (b::F).reverse 1) hb hr heq
      have hshape : D=d::0::9::F := by simpa only [hchoice.1] using hDshape
      have hFr : exitCarry (9::F).reverse 1=1 := by
        simpa only [hchoice.1] using hchoice.2
      have hcut9 : phase40FourRemainder (9::F) 0 1=Z++[10] := by
        simpa only [hchoice.1,Nat.zero_add,hi,hFr,Nat.reduceMod] using hcut
      exact ⟨d,F,hshape,hF,hrows,hFr,hcut9⟩
  · have hh : (phase40FourRemainder B 1 0).headD 0=10 := by
      simpa only [hBr,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hRem
    have hu := phase40_remainder_head_le B 1 0 (by decide)
    have hbad : (10:Nat)≤9 := by simpa only [hh,Nat.add_zero] using hu
    exact False.elim ((by decide : ¬((10:Nat)≤9)) hbad)

theorem aligned_six_four_three
    (Z : List Nat) (hZ : bounded Z) :
    aligned (6::4::3::Z) 0 1=
      12::8::(6+exitCarry Z.reverse 1)::aligned Z 0 1 := by
  have hq : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have ha := three_alignment_arithmetic (exitCarry Z.reverse 1) hq
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    ha.1,ha.2.1,ha.2.2,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

theorem phase42_four_three_prefix_factor
    (q : Nat) (H : List Nat) (hq : q≤1) (hH : bounded H) :
    phase42AfterFifteen (12::8::(6+q)::H)=
      9::11::(14+q)::phase42FourThreeRemainder q H := by
  have he : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have ha := four_three_phase42_arithmetic q (exitCarry H.reverse 0) hq he
  simp only [phase42AfterFifteen,phase42FourThreeRemainder,digits,exitCarry,
    phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
    List.reverse_cons,exit_append,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- Under the actual target15 reverse-zero row, the same bounded phase40
head bound selects Z.head10. The true aligned tail inlet z/10 is retained. -/
theorem phase42_four_three_zero_sources
    (Z N R : List Nat) (hZ : bounded Z) (hN : bounded N) (hR : bounded R)
    (hRne : R≠[]) (hRr : exitCarry R.reverse 0=0)
    (hNword : N=aligned (6::4::3::Z) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::15::R)++[4])
    (hUpper : Z.headD 0≤10) :
    ∃ H, H=aligned Z 0 1 ∧ bounded H ∧ Z≠[] ∧
      exitCarry Z.reverse 1=1 ∧ Z.headD 0=10 ∧
      N=12::8::7::H ∧ phase42FourThreeRemainder 1 H=R++[4] := by
  let q := exitCarry Z.reverse 1
  let H := aligned Z 0 1
  have hq : q≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hNshape : N=12::8::(6+q)::H :=
    hNword.trans (aligned_six_four_three Z hZ)
  have hH : bounded H := by
    intro x hx
    exact hN x (by rw [hNshape]; exact List.mem_cons_of_mem 12
      (List.mem_cons_of_mem 8 (List.mem_cons_of_mem (6+q) hx)))
  have hMap : (9::11::(14+q)::phase42FourThreeRemainder q H)=
      (9::11::15::R)++[4] :=
    (phase42_four_three_prefix_factor q H hq hH).symm.trans
      (by simpa only [hNshape] using h42)
  have hThird : 14+q=15 := by
    simpa only [List.cons_append,List.tail_cons,List.headD_cons] using
      congrArg (fun A : List Nat => A.tail.tail.headD 0) hMap
  have hq1 : q=1 := Nat.add_left_cancel hThird
  have hZr : exitCarry Z.reverse 1=1 := hq1
  have hCut : phase42FourThreeRemainder 1 H=R++[4] := by
    simpa only [hq1,List.cons_append,List.tail_cons] using
      congrArg (fun A : List Nat => A.tail.tail.tail) hMap
  obtain ⟨r,R0,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hZne : Z≠[] := by
    intro hn
    have hHword : H=aligned Z 0 1 := rfl
    have hHnil : H=[] := by
      simpa only [hn,aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hHword
    have hs : ([9] : List Nat)=R++[4] := by
      simpa only [hHnil,phase42FourThreeRemainder,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,Nat.reduceAdd] using hCut
    have ht : ([] : List Nat)=R0++[4] := by
      simpa only [hRshape,List.cons_append,List.tail_cons,List.tail_nil] using
        congrArg List.tail hs
    have hn0 : (0:Nat)=R0.length+1 := by
      simpa only [List.length_nil,List.length_append,List.length_cons,
        Nat.add_zero,Nat.reduceAdd] using congrArg List.length ht
    exact Nat.zero_ne_add_one R0.length hn0
  obtain ⟨z,U,hZshape⟩ := List.exists_cons_of_ne_nil hZne
  have hz : z≤10 := by simpa only [hZshape,List.headD_cons] using hUpper
  have hU : bounded U := by
    intro x hx
    exact hZ x (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
  have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hquot : (z+exitCarry U.reverse 1)/10=1 := by
    simpa only [hZshape,List.reverse_cons,exit_append,exitCarry] using hZr
  let m := z%10+(z+exitCarry U.reverse 1)%10
  let E := aligned U (z/10) 1
  have hHshape : H=m::E := by
    dsimp only [H]
    rw [hZshape,aligned_cons] <;> rfl
  have hE : bounded E := by
    intro x hx
    exact hH x (by rw [hHshape]; exact List.mem_cons_of_mem m hx)
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hc := ffba_middle_four_tail_reverse_bound R 0 hR (by decide)
  have hOut : (R.headD 0+exitCarry R.tail.reverse 0)/10=0 :=
    (ffba_middle_four_reverse_head R 0 hRne).symm.trans hRr
  have hHead : m%10+7+(m+exitCarry E.reverse 0)/10=R.headD 0 := by
    simpa only [hHshape,phase42FourThreeRemainder,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      List.reverse_cons,exit_append,hRshape,Nat.reduceAdd,Nat.add_zero,
      Nat.add_assoc] using congrArg (fun A : List Nat => A.headD 0) hCut
  have hz10 := three_reverse_zero_source_ten z (exitCarry U.reverse 1) m
    (exitCarry E.reverse 0) (R.headD 0) (exitCarry R.tail.reverse 0)
      hz hu he hc hquot rfl hHead.symm hOut
  have hActual : Z.headD 0=10 := by
    simpa only [hZshape,List.headD_cons] using hz10
  have hNfull : N=12::8::7::H := by
    simpa only [hq1,Nat.reduceAdd] using hNshape
  exact ⟨H,rfl,hH,hZne,hZr,hActual,hNfull,hCut⟩

/-- Actual high1 alignment of the full d,0,9 preimage forces the same
P prefix15,9,14 and retains its following reverse port and aligned tail. -/
theorem aligned_three_zero_nine_sources
    (P D F : List Nat) (d : Nat) (hP : bounded P)
    (hPr : exitCarry P.reverse 1=1)
    (hDword : D=aligned P 1 1) (hDshape : D=d::0::9::F)
    (hset : d=3 ∨ d=12) :
    ∃ U, P=15::9::14::U ∧ bounded U ∧
      exitCarry U.reverse 1=0 ∧ F=aligned U 1 1 := by
  have hAligned : aligned P 1 1=d::0::9::F := hDword.symm.trans hDshape
  cases P with
  | nil =>
    have hh : ([] : List Nat)=d::0::9::F := hAligned
    cases hh
  | cons p U =>
    have hp : p≤18 := hP p List.mem_cons_self
    have hU : bounded U := fun x hx => hP x (List.mem_cons_of_mem p hx)
    have hUr : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hPq : (p+exitCarry U.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hPr
    have he := List.cons.inj ((aligned_cons p U 1 1).symm.trans hAligned)
    have hrows := high_three_twelve_sources p (exitCarry U.reverse 1) d
      hp hUr hPq he.1.symm hset
    have hUword : aligned U 1 1=0::9::F := by
      simpa only [hrows.1] using he.2
    cases U with
    | nil =>
      have hh : ([] : List Nat)=0::9::F := hUword
      cases hh
    | cons u V =>
      have hu : u≤18 := hU u List.mem_cons_self
      have hV : bounded V := fun x hx => hU x (List.mem_cons_of_mem u hx)
      have hVrBit : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have heU := List.cons.inj ((aligned_cons u V 1 1).symm.trans hUword)
      have hZero := aligned_one_zero_source u (exitCarry V.reverse 1) hu hVrBit heU.1
      have hUq : exitCarry (u::V).reverse 1=1 := by
        simp only [List.reverse_cons,exit_append,exitCarry,hZero.1,hZero.2,
          Nat.reduceAdd,Nat.reduceDiv]
      have hp15 : p=15 := by
        rcases hrows.2 with h11 | h15
        · exact False.elim ((by decide : (0:Nat)≠1) (h11.2.1.symm.trans hUq))
        · exact h15.1
      have hVword : aligned V 1 1=9::F := by
        simpa only [hZero.1,Nat.reduceAdd,Nat.reduceDiv] using heU.2
      have hVr : exitCarry V.reverse 1=1 := hZero.2
      cases V with
      | nil =>
        have hh : ([] : List Nat)=9::F := hVword
        cases hh
      | cons v T =>
        have hv : v≤18 := hV v List.mem_cons_self
        have hT : bounded T := fun x hx => hV x (List.mem_cons_of_mem v hx)
        have hTr : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
        have hVq : (v+exitCarry T.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hVr
        have heV := List.cons.inj ((aligned_cons v T 1 1).symm.trans hVword)
        have hChoice := aligned_high_nine_source v (exitCarry T.reverse 1)
          hv hTr hVq heV.1
        have hFword : F=aligned T 1 1 := by
          simpa only [hChoice.1,Nat.reduceAdd,Nat.reduceDiv] using heV.2.symm
        refine ⟨T,?_,hT,hChoice.2,hFword⟩
        rw [hp15,hZero.1,hChoice.1]

/-- Complete phase38,40,42 maps on the SAME words rule out X-prefix4,3
in the target15/reverse-zero row. No phase38 word is chosen independently. -/
theorem phase38_phase40_phase42_four_three_impossible
    (R38 P D Z N R : List Nat)
    (hR38 : bounded R38) (hP : bounded P) (hD : bounded D)
    (hZ : bounded Z) (hN : bounded N) (hR : bounded R)
    (hRne : R≠[]) (hRr : exitCarry R.reverse 0=0)
    (hPr : exitCarry P.reverse 1=1) (hDword : D=aligned P 1 1)
    (h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P)
    (h40 : phase40FourteenTail 1 D=(4::3::Z)++[10])
    (hNword : N=aligned (6::4::3::Z) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::15::R)++[4]) : False := by
  have hUpper := phase40_four_three_following_upper D Z hD h40
  obtain ⟨H,hHword,hH,hZne,hZr,hHead,hNshape,hCut42⟩ :=
    phase42_four_three_zero_sources Z N R hZ hN hR hRne hRr hNword h42 hUpper
  obtain ⟨d,F,hDshape,hF,hset,hFr,hCut40⟩ :=
    phase40_four_three_ten_sources D Z hD h40 hHead
  obtain ⟨U,hPshape,hU,hUr,hFword⟩ :=
    aligned_three_zero_nine_sources P D F d hP hPr hDword hDshape hset
  have h38full : PhaseEightSixteenPrefix.phase8Prefix R38 8=
      11::6::10::15::9::14::U := by
    simpa only [hPshape] using h38
  have hbad := (phase38_prefix_ten_fifteen_nine_upper R38 U 14 hR38 h38full).2
  exact (by decide : ¬((14:Nat)≤11)) hbad

abbrev MiddleThirteenTenFourThreeFacts (Q : Nat → List Nat) : Prop :=
  (Q 41).tail.tail.tail.headD 0=4 →
    (Q 41).tail.tail.tail.tail.headD 0≠3

/-- Preserve both complete preceding producers. The same phase38 source,
phase40 residual and phase42 target exclude only the actual X-prefix4,3. -/
theorem middle_thirteen_ten_four_three_sources
    (Q : Nat → List Nat)
    (hKeep : MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) :
    (MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
      MiddleThirteenTenFourThreeFacts Q := by
  refine ⟨hKeep,?_⟩
  intro hFour hThree
  have hSelected := hKeep.2 hFour
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ :=
      hKeep.1.2.2.2.2.2.1
  have hk : k=15 := by
    simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hSelected.1
  have hRzero : exitCarry R.reverse 0=0 := by
    simpa only [hQ43,hKshape,List.tail_cons] using hSelected.2.1
  have hXhead : X.headD 0=4 := by
    simpa only [hQ41,List.tail_cons,List.headD_cons] using hFour
  have hXne : X≠[] := by
    intro hn
    have hh : (0:Nat)=4 := by simpa only [hn,List.headD_nil] using hXhead
    exact (by decide : (0:Nat)≠4) hh
  obtain ⟨x,Y,hXsplit⟩ := List.exists_cons_of_ne_nil hXne
  have hx : x=4 := by simpa only [hXsplit,List.headD_cons] using hXhead
  have hXfour : X=4::Y := by simpa only [hx] using hXsplit
  have hYhead : Y.headD 0=3 := by
    simpa only [hQ41,hXfour,List.tail_cons,List.headD_cons] using hThree
  have hYne : Y≠[] := by
    intro hn
    have hh : (0:Nat)=3 := by simpa only [hn,List.headD_nil] using hYhead
    exact (by decide : (0:Nat)≠3) hh
  obtain ⟨y,Z,hYsplit⟩ := List.exists_cons_of_ne_nil hYne
  have hy : y=3 := by simpa only [hYsplit,List.headD_cons] using hYhead
  have hXshape : X=4::3::Z := by simpa only [hYsplit,hy] using hXfour
  have hZ : bounded Z := by
    intro z hz
    exact hX z (by rw [hXshape]; exact List.mem_cons_of_mem 4
      (List.mem_cons_of_mem 3 hz))
  have h40full : phase40FourteenTail 1 D=(4::3::Z)++[10] := by
    simpa only [hXshape] using h40
  have hNfull : N=aligned (6::4::3::Z) 0 1 := by
    simpa only [hXshape] using hNword
  have h42full : phase42AfterFifteen N=(9::11::15::R)++[4] := by
    simpa only [hKshape,hk] using h42
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ :=
      hKeep.1.2.2.2.2.1
  have h38full : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39)
  exact phase38_phase40_phase42_four_three_impossible
    R38 P D Z N R hR38 hP hD hZ hN hR hRne hRzero hPr hDword
      h38full h40full hNfull h42full

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_three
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
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
        MiddleThirteenTenFourThreeFacts Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10
  exact middle_thirteen_ten_four_three_sources Q
    (hKeep.2 h11 hone hTargets ho h10)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_three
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
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q) ∧
        MiddleThirteenTenFourThreeFacts Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10
  exact middle_thirteen_ten_four_three_sources Q
    (hKeep.2 h11 hone hTargets ho h10)

#print axioms phase38_prefix_ten_fifteen_nine_upper
#print axioms phase40_four_three_sources
#print axioms phase40_four_three_following_upper
#print axioms phase40_four_three_ten_sources
#print axioms aligned_six_four_three
#print axioms phase42_four_three_prefix_factor
#print axioms phase42_four_three_zero_sources
#print axioms aligned_three_zero_nine_sources
#print axioms phase38_phase40_phase42_four_three_impossible
#print axioms middle_thirteen_ten_four_three_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four_three
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_four_three
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree
end UniformCapLeftTailDynamics
