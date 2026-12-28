import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenSeventeen

/-! Necessary correlated following sources in the actual t16/o13/t5,
phase39-third11 branch. Both original physical producers and the complete
phase40/42/44 equations are preserved. Source-only; no realization or
whole-branch exclusion is asserted. -/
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
open PhaseFortyThreeSevenEightSixteenTenSeventeen

namespace PhaseFortyThreeSevenEightSixteenElevenFollowing

/-- The two remaining actual source/carry profiles at phase39 fourth. -/
def ElevenFollowingRows (p q d r : Nat) : Prop :=
  (p=13 ∧ q=1 ∧ d=8 ∧ r=0) ∨
  (p=18 ∧ q=0 ∧ d=17 ∧ r=1)

/-- Full phase40 residual after its actual following source d. -/
def elevenFollowingPhase40 (d : Nat) (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F (d/10)++[4+exitCarry F (d/10)])
    (((d+exitCarry F.reverse 1)%10)::(digits F.reverse 1).reverse)

/-- Full phase42 residual after the actual source prefix17,3. -/
def elevenFollowingPhase42 (Y : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 0++[2+exitCarry Y 0])
    ((3+exitCarry Y.reverse 0)::(digits Y.reverse 0).reverse)

private theorem fourteen_head_port (r : Nat) (hr : r≤1)
    (h : 14%10+(14+r)%10=9) : r=1 := by omega

private theorem three_from_one_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=1)
    (hhead : (a+1)%10+(a+r)%10=3) : a=11 ∧ r=0 := by
  by_cases ha10 : a<10
  · exfalso
    omega
  · constructor <;> omega

private theorem phase40_three_head_upper (d r : Nat) (hr : r≤1) :
    d%10+(3+r)%10≤13 := by omega

private theorem following_low_one (p q : Nat)
    (hp : p≤18) (hq : q≤1) (hport : (p+q)/10=1) :
    (p+1)/10=1 := by omega

private theorem phase40_three_head_eq (d r : Nat) (hr : r≤1)
    (h : d%10+(3+r)%10=11) : d%10+3+r=11 := by omega

private theorem three_add_mod (r : Nat) (hr : r≤1) :
    (3+r)%10=3+r := by omega

private theorem phase42_eleven_scalar (r s n e : Nat)
    (hr : r≤13) (hs : s≤1) (he : e≤1)
    (hport : (r+s)/10=1)
    (hn : n=r%10+(r+s)%10)
    (hhead : (n+1)%10+(17+(n+e)/10)%10=11) :
    r=11 ∧ s=1 ∧ n=3 := by
  have hrcases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 := by omega
  have hscases : s=0 ∨ s=1 := by omega
  have hecases : e=0 ∨ e=1 := by omega
  subst n
  rcases hrcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hscases with rfl | rfl <;>
    rcases hecases with rfl | rfl <;>
    simp_all

private theorem phase40_following_scalar (p q d e : Nat)
    (hp : p≤18) (hq : q≤1) (he : e≤1)
    (hport : (p+q)/10=1)
    (hd : d=(p+1)%10+(p+q)%10)
    (hhead : d%10+3+(d+e)/10=11) :
    ElevenFollowingRows p q d ((d+e)/10) := by
  have hpcases : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by omega
  have hqcases : q=0 ∨ q=1 := by omega
  have hecases : e=0 ∨ e=1 := by omega
  subst d
  rcases hpcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hqcases with rfl | rfl <;>
    rcases hecases with rfl | rfl <;>
    simp_all [ElevenFollowingRows]

private theorem earlier_eleven_select (a b c t n l : Nat)
    (h : SixteenEarlierRows a b c t n l) (ha : a=11) :
    b=3 ∧ c=8 ∧ t=1 ∧ n=17 ∧ l=14 := by
  rcases h with h | h
  · omega
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

/-- The complete actual aligned image9,3 selects the next source11
and its genuine reverse-zero outlet. No source-head terminal inference is used. -/
theorem aligned_fourteen_nine_three_sources
    (L M B : List Nat) (hL : bounded L)
    (hHead : L.headD 0=14)
    (hMword : M=aligned L 0 0) (hMshape : M=9::3::B) :
    ∃ K : List Nat,
      L=14::11::K ∧ bounded K ∧ exitCarry K.reverse 0=0 ∧
      B=aligned K 1 0 := by
  cases L with
  | nil =>
    have hh : (0:Nat)=14 := by simpa only [List.headD_nil] using hHead
    exact False.elim ((by decide : (0:Nat)≠14) hh)
  | cons l A =>
    have hl : l=14 := by simpa only [List.headD_cons] using hHead
    subst l
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem 14 hx)
    have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hh : 14%10+(14+exitCarry A.reverse 0)%10=9 := by
      simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using
        congrArg (fun Z : List Nat => Z.headD 0) (hMword.symm.trans hMshape)
    have hr1 : exitCarry A.reverse 0=1 :=
      fourteen_head_port (exitCarry A.reverse 0) hr hh
    have hM : M=9::aligned A 1 0 := by
      simpa only [aligned_cons,hr1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv] using hMword
    have hAword : aligned A 1 0=3::B :=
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
      have hh : (a+1)%10+(a+exitCarry K.reverse 0)%10=3 := by
        simpa only [aligned_cons,List.headD_cons] using
          congrArg (fun Z : List Nat => Z.headD 0) hAword
      have hv := three_from_one_scalar a (exitCarry K.reverse 0) ha hs hqa hh
      have ha11 : a=11 := hv.1
      subst a
      have hB : B=aligned K 1 0 := by
        have hz : 3::aligned K 1 0=3::B := by
          simpa only [aligned_cons,hv.2,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
            using hAword
        exact (List.cons.inj hz).2.symm
      exact ⟨K,rfl,hK,hv.2,hB⟩

/-- Every full input map is retained before the actual following witnesses. -/
abbrev ElevenFollowingSources (P D R N L M B : List Nat) : Prop :=
  bounded P ∧ bounded D ∧ bounded R ∧ bounded N ∧ bounded L ∧
    exitCarry P.reverse 1=1 ∧ exitCarry R.reverse 1=1 ∧
    D=aligned P 1 1 ∧ phase40FourteenTail 3 D=R++[10] ∧
    N=aligned (8::R) 0 1 ∧ phase42AfterFifteen N=L++[4] ∧
    M=aligned L 0 0 ∧ M=9::3::B ∧
    ∃ (p d : Nat) (U F X Y K : List Nat),
      P=p::U ∧ D=d::F ∧ R=11::X ∧ N=17::3::Y ∧ L=14::11::K ∧
      bounded U ∧ bounded F ∧ bounded X ∧ bounded Y ∧ bounded K ∧
      F=aligned U 1 1 ∧ Y=aligned X 1 1 ∧ B=aligned K 1 0 ∧
      exitCarry X.reverse 1=1 ∧ exitCarry K.reverse 0=0 ∧
      ElevenFollowingRows p (exitCarry U.reverse 1) d (exitCarry D.reverse 1) ∧
      elevenFollowingPhase40 d F=X++[10] ∧
      elevenFollowingPhase42 Y=K++[4]

/-- Join the same full phase40 and phase42 maps with the actual aligned
phase44 prefix9,3. The empty P and R borders are discharged from the
complete terminal equations before any following head is projected. -/
theorem eleven_phase40_phase42_following_sources
    (P D R N L M B : List Nat)
    (hP : bounded P) (hD : bounded D) (hR : bounded R)
    (hN : bounded N) (hL : bounded L)
    (hPr : exitCarry P.reverse 1=1) (hRr : exitCarry R.reverse 1=1)
    (hDword : D=aligned P 1 1)
    (h40 : phase40FourteenTail 3 D=R++[10])
    (hNword : N=aligned (8::R) 0 1)
    (h42 : phase42AfterFifteen N=L++[4])
    (hLhead : L.headD 0=14)
    (hMword : M=aligned L 0 0) (hMshape : M=9::3::B) :
    ElevenFollowingSources P D R N L M B := by
  refine ⟨hP,hD,hR,hN,hL,hPr,hRr,hDword,h40,hNword,h42,hMword,hMshape,?_⟩
  obtain ⟨K,hLshape,hK,hKr,hBword⟩ :=
    aligned_fourteen_nine_three_sources L M B hL hLhead hMword hMshape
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
    have hplow : (p+1)/10=1 := following_low_one p q hp hq hPport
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
      rw [hNshape,hLshape] at hh
      change (10:Nat)=11 at hh
      exact False.elim ((by decide : (10:Nat)≠11) hh)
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
        exact phase40_three_head_upper d (exitCarry D.reverse 1) hDr
      let n := r%10+(r+s)%10
      let Y := aligned X (r/10) 1
      have hNfirst : N=17::aligned (r::X) 0 1 := by
        simpa only [aligned_cons,hRr,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv] using hNword
      have hNshape : N=17::n::Y := by
        simpa only [hNfirst,aligned_cons,Nat.add_zero,n,s,Y]
      have hY : bounded Y := by
        intro x hx
        apply hN x
        rw [hNshape]
        exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem n hx)
      have hYreverse : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
      have hsecond : (n+1)%10+(17+(n+exitCarry Y.reverse 0)/10)%10=11 := by
        simpa only [hNshape,hLshape,phase42AfterFifteen,digits,exitCarry,
          phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,List.reverse_cons,exit_append,
          Nat.reduceAdd,Nat.reduceDiv] using
            congrArg (fun Z : List Nat => Z.tail.headD 0) h42
      have hselected := phase42_eleven_scalar r s n (exitCarry Y.reverse 0)
        hr13 hs hYreverse hRport rfl hsecond
      have hr11 : r=11 := hselected.1
      have hs1 : s=1 := hselected.2.1
      have hn3 : n=3 := hselected.2.2
      have hRshape : r::X=11::X := by rw [hr11]
      have hNshape3 : N=17::3::Y := by simpa only [hn3] using hNshape
      have hYword : Y=aligned X 1 1 := by
        change aligned X (r/10) 1=aligned X 1 1
        rw [hr11]
      have hXr : exitCarry X.reverse 1=1 := hs1
      have hforty : d%10+3+(d+e)/10=11 := by
        have hh : d%10+(3+(d+e)/10)%10=11 := by
          simpa only [hr11] using hhead0
        have hdquot : (d+e)/10≤1 := by simpa only [hDreverse] using hDr
        exact phase40_three_head_eq d ((d+e)/10) hdquot hh
      have hrows0 := phase40_following_scalar p q d e hp hq he hPport rfl hforty
      have hrows : ElevenFollowingRows p (exitCarry U.reverse 1) d
          (exitCarry D.reverse 1) := by
        simpa only [hDreverse] using hrows0
      have hcut40 : elevenFollowingPhase40 d F=X++[10] := by
        simpa only [hDshape,phase40FourteenTail,elevenFollowingPhase40,
          digits,exitCarry,phase39_prefix_reverse_digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.add_zero] using congrArg List.tail h40
      have hmod : (3+exitCarry Y.reverse 0)%10=3+exitCarry Y.reverse 0 :=
        three_add_mod (exitCarry Y.reverse 0) hYreverse
      have hcut42 : elevenFollowingPhase42 Y=K++[4] := by
        simpa only [hNshape3,hLshape,phase42AfterFifteen,elevenFollowingPhase42,
          digits,exitCarry,phase39_prefix_reverse_digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,
          hmod] using congrArg (fun Z : List Nat => Z.tail.tail) h42
      exact ⟨p,d,U,F,X,Y,K,rfl,hDshape,hRshape,hNshape3,hLshape,
        hU,hF,hX,hY,hK,rfl,hYword,hBword,hXr,hKr,hrows,hcut40,hcut42⟩

/-- The five complete raw producers remain literal, followed by six
physical word identities and their exact shared suffix witnesses. -/
abbrev SixteenElevenFollowingTrace (Q : Nat → List Nat) : Prop :=
  SixteenThirteenPhase38Trace Q ∧ SevenPhase40Trace Q ∧
    SevenPhase42LowerTrace Q ∧ SevenSevenEarlierTrace Q ∧ SixteenPhase44Trace Q ∧
    ∃ P D R N L M B : List Nat,
      Q 39=11::6::11::P ∧ Q 40=2::14::3::D ∧ Q 41=10::7::8::R ∧
      Q 42=1::15::N ∧ Q 43=6::7::L ∧ Q 44=12::15::M ∧
      P=(Q 39).tail.tail.tail ∧ D=(Q 40).tail.tail.tail ∧
      R=(Q 41).tail.tail.tail ∧ N=(Q 42).tail.tail ∧
      L=(Q 43).tail.tail ∧ M=(Q 44).tail.tail ∧
      B=(Q 44).tail.tail.tail.tail ∧ ElevenFollowingSources P D R N L M B

/-- All suffixes are selected from the same Q. The phase44 word equality,
not an independently chosen image, supplies the9,3 aligned prefix. -/
theorem sixteen_thirteen_eleven_following
    (Q : Nat → List Nat)
    (hNew : SixteenThirteenPhase38Trace Q)
    (h40 : SevenPhase40Trace Q) (hLower : SevenPhase42LowerTrace Q)
    (hEarly : SevenSevenEarlierTrace Q) (h44 : SixteenPhase44Trace Q)
    (h13 : (Q 45).tail.tail.tail.headD 0=13)
    (h11 : (Q 39).tail.tail.headD 0=11) :
    SixteenElevenFollowingTrace Q := by
  refine ⟨hNew,h40,hLower,hEarly,h44,?_⟩
  have hselected := earlier_eleven_select
    ((Q 39).tail.tail.headD 0) ((Q 40).tail.tail.headD 0)
    ((Q 41).tail.tail.headD 0) (exitCarry (Q 41).tail.tail.tail.reverse 1)
    ((Q 42).tail.tail.headD 0) ((Q 43).tail.tail.headD 0) hNew.2 h11
  obtain ⟨a,b,c,P,D,R,hAshape,hBshape,hCshape,hP,hD,hR,
    hDword,hPr,hMap40,hCut40,hRows40⟩ := hNew.1
  have ha : a=11 := by simpa only [hAshape,List.headD_cons] using h11
  have hb : b=3 := by simpa only [hBshape,List.headD_cons] using hselected.1
  have hc : c=8 := by simpa only [hCshape,List.headD_cons] using hselected.2.1
  have hRr : exitCarry R.reverse 1=1 := by
    simpa only [hCshape,List.tail_cons] using hselected.2.2.1
  have h40selected : phase40FourteenTail 3 D=R++[10] := by
    simpa only [hb] using hCut40
  obtain ⟨A40,B40,C40,hQ39,hAactual,hA40,hA40ne,hA40r,hQ40,
    hB40word,hB40,hB40ne,hRest40⟩ := h40
  have hA40shape : A40=11::P :=
    hAactual.trans (by simpa only [ha] using hAshape)
  have hQ39word : Q 39=11::6::11::P :=
    hQ39.trans (congrArg (fun A : List Nat => 11::6::A) hA40shape)
  have hB40shape : B40=3::D := by
    simpa only [hQ40,List.tail_cons,hb] using hBshape
  have hQ40word : Q 40=2::14::3::D :=
    hQ40.trans (congrArg (fun B : List Nat => 2::14::B) hB40shape)
  obtain ⟨C42,N42,L42,hQ41,hCactual,hC42ne,hC42f,hC42r,hN42word,
    hN42,hN42ne,hQ42,hQ43,hL42,hL42ne,hFull42,hCut42,hNC,hLN,hLow,hLowQ⟩ := hLower
  have hC42shape : C42=8::R :=
    hCactual.trans (by simpa only [hc] using hCshape)
  have hQ41word : Q 41=10::7::8::R :=
    hQ41.trans (congrArg (fun C : List Nat => 10::7::C) hC42shape)
  have hNselected : N42=aligned (8::R) 0 1 := by
    simpa only [hC42shape] using hN42word
  have hLhead : L42.headD 0=14 := by
    simpa only [hQ43,List.tail_cons] using hselected.2.2.2.2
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
  have hfollowing := eleven_phase40_phase42_following_sources
    P D R N42 L42 M44 B44 hP hD hR hN42 hL42 hPr hRr
    hDword h40selected hNselected hCut42 hLhead hMword hM44shape
  refine ⟨P,D,R,N42,L42,M44,B44,hQ39word,hQ40word,hQ41word,hQ42,hQ43,hQ44,
    ?_,?_,?_,?_,?_,?_,?_,hfollowing⟩
  · simp only [hQ39word,List.tail_cons]
  · simp only [hQ40word,List.tail_cons]
  · simp only [hQ41word,List.tail_cons]
  · simp only [hQ42,List.tail_cons]
  · simp only [hQ43,List.tail_cons]
  · simp only [hQ44,List.tail_cons]
  · simp only [hQ44,hM44shape,List.tail_cons]

/-- Readable physical projections of the complete same-word record.
The record itself remains the first conjunct. -/
theorem sixteen_eleven_following_facts
    (Q : Nat → List Nat) (h : SixteenElevenFollowingTrace Q) :
    SixteenElevenFollowingTrace Q ∧
      ElevenFollowingRows ((Q 39).tail.tail.tail.headD 0)
        (exitCarry (Q 39).tail.tail.tail.tail.reverse 1)
        ((Q 40).tail.tail.tail.headD 0)
        (exitCarry (Q 40).tail.tail.tail.reverse 1) ∧
      (Q 41).tail.tail.tail.headD 0=11 ∧
      exitCarry (Q 41).tail.tail.tail.tail.reverse 1=1 ∧
      (Q 42).tail.tail.tail.headD 0=3 ∧
      (Q 43).tail.tail.tail.headD 0=11 ∧
      exitCarry (Q 43).tail.tail.tail.tail.reverse 0=0 := by
  refine ⟨h,?_⟩
  obtain ⟨hNew,h40,h42,hEarly,h44,P,D,R,N,L,M,B,
    hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hPactual,hDactual,hRactual,
    hNactual,hLactual,hMactual,hBactual,hFollowing⟩ := h
  obtain ⟨hP,hD,hR,hN,hL,hPr,hRr,hDword,h40map,hNword,h42map,hMword,hMshape,
    p,d,U,F,X,Y,K,hPshape,hDshape,hRshape,hNshape,hLshape,
    hU,hF,hX,hY,hK,hFword,hYword,hBword,hXr,hKr,hRows,hInner40,hInner42⟩ :=
    hFollowing
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [hQ39,hQ40,hPshape,hDshape,List.tail_cons,List.headD_cons] using hRows
  · simp only [hQ41,hRshape,List.tail_cons,List.headD_cons]
  · simpa only [hQ41,hRshape,List.tail_cons] using hXr
  · simp only [hQ42,hNshape,List.tail_cons,List.headD_cons]
  · simp only [hQ43,hLshape,List.tail_cons,List.headD_cons]
  · simpa only [hQ43,hLshape,List.tail_cons] using hKr

theorem returning_phase43_seven_eight_sixteen_eleven_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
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
      (Q 39).tail.tail.tail.headD 0≠17)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenFollowingTrace Q) := by
  have hKeep := returning_phase43_seven_eight_sixteen_ten_ne_seventeen Q h hsix hp hk7 h8
  have hBase := hKeep.1
  have hEarly := returning_phase43_seven_seven_earlier Q h hsix hp hk7
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht16 ho13 ha11
  have hPhase44 : SixteenPhase44Trace Q := (hBase.1.2 h11 hc1 ht16).2.2
  have hNew : SixteenThirteenPhase38Trace Q :=
    hBase.2.2.2 h11 hc1 ht16 ho13
  exact sixteen_thirteen_eleven_following Q hNew hBase.2.1.1.2.1
    hEarly.1.1.2.1 hEarly.2 hPhase44 ho13 ha11

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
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
      (Q 39).tail.tail.tail.headD 0≠17)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenFollowingTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_ten_ne_seventeen Q h P hrow12 h9 hk7 h8
  have hBase := hKeep.1
  have hEarly := returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht16 ho13 ha11
  have hPhase44 : SixteenPhase44Trace Q := (hBase.1.2 h11 hc1 ht16).2.2
  have hNew : SixteenThirteenPhase38Trace Q :=
    hBase.2.2.2 h11 hc1 ht16 ho13
  exact sixteen_thirteen_eleven_following Q hNew hBase.2.1.1.2.1
    hEarly.1.1.2.2.1 hEarly.2 hPhase44 ho13 ha11

end PhaseFortyThreeSevenEightSixteenElevenFollowing
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.aligned_fourteen_nine_three_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.eleven_phase40_phase42_following_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.sixteen_thirteen_eleven_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.returning_phase43_seven_eight_sixteen_eleven_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.returning_phase12_two_second9_seven_eight_sixteen_eleven_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing.sixteen_eleven_following_facts
