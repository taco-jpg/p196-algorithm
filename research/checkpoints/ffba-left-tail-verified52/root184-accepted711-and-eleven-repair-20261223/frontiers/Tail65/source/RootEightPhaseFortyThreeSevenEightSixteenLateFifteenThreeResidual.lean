import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateFifteenThreeSources

/-! Full phase40/42 refinement of the actual late fifth15/sixth3 residual.
Both reflected inlets and every complete terminal equation are retained. -/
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
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion
open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion
open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseFortyThreeSevenEightSixteenElevenThirteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightForced
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixCommonSources
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseEighteenPrefix PhaseThirtyTwoPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen
open PhaseThirtyThirtyEightFifteenEightExclusion PhaseTwentyEightPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000



namespace PhaseFortyThreeSevenEightSixteenLateFifteenThreeResidual

def ThreeSeventhRows (b r g c t : Nat) : Prop :=
  (b=10 ∧ r=0 ∧ g=0 ∧ c=8) ∨
  (b=10 ∧ r=1 ∧ g=1 ∧ c=9 ∧ t=0) ∨
  (b=15 ∧ r=0 ∧ g=10 ∧ c=9 ∧ t=0)

private theorem three_seventh_scalar
    (b r g v c t : Nat) (hb : b≤18) (hr : r≤1)
    (hv : v≤1) (ht : t≤1)
    (hbr : (b+r)/10=1) (hg : g=b%10+(b+r)%10)
    (hc : c=g%10+(8+(g+v)/10)%10) (hcr : (c+t)/10=0) :
    ThreeSeventhRows b r g c t := by
  subst g
  subst c
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    rcases htCases with rfl | rfl <;>
    simp only [ThreeSeventhRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hbr hcr ⊢ <;> (first | decide | omega)

private theorem three_phase42_zero_scalar
    (c t y v : Nat) (hc : c=8 ∨ c=9) (ht : t≤1) (hv : v≤1)
    (hcr : (c+t)/10=0) (hy : y=(c+1)%10+(c+t)%10)
    (hupper : y%10+(1+(y+v)/10)%10≤9) : c=8 ∧ t=0 := by
  subst y
  have htCases : t=0 ∨ t=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  rcases hc with rfl | rfl <;>
    rcases htCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hcr hupper ⊢ <;> (first | decide | omega)

def ThreeEighthRows (d a k t b : Nat) : Prop :=
  (d=1 ∧ a=1 ∧ k=4 ∧ t=4 ∧ b=1) ∨
  (d=2 ∧ a=0 ∧ k=5 ∧ t=5 ∧ b=0) ∨
  (d=6 ∧ a=0 ∧ k=13 ∧ t=4 ∧ b=1) ∨
  (d=6 ∧ a=1 ∧ k=14 ∧ t=5 ∧ b=0)

private theorem three_eighth_scalar
    (d a k q t b z v : Nat) (ha : a≤1) (hq : q≤1)
    (hb : b≤1) (hv : v≤1)
    (hDr : (d+a)/10=0) (hk : k=(d+1)%10+(d+a)%10)
    (ht : t=k%10+((k+q)/10)%10) (hTr : (t+b)/10=0)
    (hz : z=t%10+(t+b)%10)
    (hupper : (z+1)%10+(17+(z+v)/10)%10≤9) :
    ThreeEighthRows d a k t b := by
  have hd9 : d≤9 := by omega
  subst k
  subst t
  subst z
  have hdCases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  rcases hdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases haCases with rfl | rfl <;>
    rcases hqCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    simp only [ThreeEighthRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hDr hTr hupper ⊢ <;> (first | decide | omega)

private theorem seventeen_div_ten (v : Nat) (hv : v≤1) :
    (17+v)/10=1 := by omega

private theorem zero_after_nine (v : Nat) (hz : (9+v)/10=0) :
    v=0 := by omega

private theorem two_of_positive_tail_length (n : Nat) (hn : 0<n) :
    2≤n+1 := by omega

theorem zero_terminal_four_head_upper (U : List Nat)
    (hzero : exitCarry U.reverse 0=0) : (U++[4]).headD 0≤9 := by
  cases U with
  | nil => decide
  | cons u U =>
    have hz : (u+exitCarry U.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hzero
    have hu : u≤9 := by omega
    simpa only [List.cons_append,List.headD_cons] using hu

theorem phase40_eight_zero_factor (K : List Nat) (hK : bounded K) :
    elevenFollowingPhase40 8 (0::K)=8::elevenFollowingPhase40 0 K := by
  have hk : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hq : exitCarry K.reverse 1/10=0 := by omega
  unfold elevenFollowingPhase40
  simp only [digits,exitCarry,List.reverse_cons,exit_append,
    N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
    List.cons_append,List.singleton_append,List.zipWith_cons_cons,
    Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.add_zero,Nat.zero_add,hq]

def ThreeResidualFacts (B H C Z R : List Nat) : Prop :=
  ∃ (D K T U : List Nat),
    B=10::D ∧ H=0::K ∧ C=8::T ∧
    Z=1::17::N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧
    R=3::9::U ∧
    bounded D ∧ bounded K ∧ bounded T ∧ bounded U ∧
    exitCarry D.reverse 1=0 ∧ exitCarry T.reverse 1=0 ∧
    exitCarry U.reverse 0=0 ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
    elevenFollowingPhase40 0 K=T++[10] ∧
    2≤D.length ∧ (D.headD 0=1 ∨ D.headD 0=2 ∨ D.headD 0=6)

theorem late_three_full_next_cells
    (B H C Z R : List Nat)
    (hB : bounded B) (hH : bounded H) (hC : bounded C)
    (hZ : bounded Z) (hR : bounded R)
    (hBne : B≠[]) (hCne : C≠[])
    (hBr : exitCarry B.reverse 1=1) (hCr : exitCarry C.reverse 1=0)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned (10::C) 1 1)
    (h40 : elevenFollowingPhase40 8 H=C++[10])
    (h42 : elevenFollowingPhase42 (2::Z)=(5::R)++[4])
    (hRhead : R.headD 0=3) (hRtail : exitCarry R.tail.reverse 0=0) :
    ThreeResidualFacts B H C Z R := by
  obtain ⟨b,D,hBword⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨c,T,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hb : b≤18 := hB b (by rw [hBword]; exact List.mem_cons_self)
  have hD : bounded D := fun x hx => hB x (by
    rw [hBword]; exact List.mem_cons_of_mem b hx)
  have hT : bounded T := fun x hx => hC x (by
    rw [hCword]; exact List.mem_cons_of_mem c hx)
  have hr : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hbr : (b+exitCarry D.reverse 1)/10=1 := by
    simpa only [hBword,List.reverse_cons,exit_append,exitCarry] using hBr
  have hcr : (c+exitCarry T.reverse 1)/10=0 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr
  let g := b%10+(b+exitCarry D.reverse 1)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned D (b/10) 1
  have hHshape : H=g::K := by
    simpa only [hBword,aligned_cons,Nat.add_zero,g,K] using hHword
  have hK : bounded K := fun x hx => hH x (by
    rw [hHshape]; exact List.mem_cons_of_mem g hx)
  have hv : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hc : c=g%10+(8+(g+exitCarry K.reverse 1)/10)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h40
    simpa only [hHshape,hCword,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceDiv,Nat.add_zero] using hh.symm
  have hFirst := three_seventh_scalar b (exitCarry D.reverse 1) g
    (exitCarry K.reverse 1) c (exitCarry T.reverse 1)
    hb hr hv ht hbr rfl hc hcr
  have hcset : c=8 ∨ c=9 := by
    rcases hFirst with h0 | h1 | h2
    · exact Or.inl h0.2.2.2
    · exact Or.inr h1.2.2.2.1
    · exact Or.inr h2.2.2.2.1
  let y := (c+1)%10+(c+exitCarry T.reverse 1)%10
  let L := N152CarrySeparation.NeutralRunInverse.aligned T ((c+1)/10) 1
  have hZfirst : Z=1::N152CarrySeparation.NeutralRunInverse.aligned C 1 1 := by
    simpa only [aligned_cons,hCr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hZword
  have hZshape : Z=1::y::L := by
    simpa only [hCword,aligned_cons,y,L] using hZfirst
  have hL : bounded L := fun x hx => hZ x (by
    rw [hZshape]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem y hx))
  have hLv : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hRne : R≠[] := by
    intro hn
    have hb0 : (0:Nat)=3 := by simpa only [hn,List.headD_nil] using hRhead
    exact (by decide : (0:Nat)≠3) hb0
  obtain ⟨r,U0,hRword⟩ := List.exists_cons_of_ne_nil hRne
  have hr3 : r=3 := by simpa only [hRword,List.headD_cons] using hRhead
  have hU0r : exitCarry U0.reverse 0=0 := by
    simpa only [hRword,List.tail_cons] using hRtail
  have h42head : y%10+(1+(y+exitCarry L.reverse 0)/10)%10=(U0++[4]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.tail.tail.headD 0) h42
    simpa only [hZshape,hRword,hr3,elevenFollowingPhase42,digits,exitCarry,
      List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,List.tail_cons,
      List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add] using hh
  have h42upper : y%10+(1+(y+exitCarry L.reverse 0)/10)%10≤9 := by
    rw [h42head]
    exact zero_terminal_four_head_upper U0 hU0r
  have hSelectedC := three_phase42_zero_scalar c (exitCarry T.reverse 1)
    y (exitCarry L.reverse 0) hcset ht hLv hcr rfl h42upper
  have hSelectedB : b=10 ∧ exitCarry D.reverse 1=0 ∧ g=0 := by
    rcases hFirst with h0 | h1 | h2
    · exact ⟨h0.1,h0.2.1,h0.2.2.1⟩
    · have hbad : (8:Nat)=9 := hSelectedC.1.symm.trans h1.2.2.2.1
      exact False.elim ((by decide : (8:Nat)≠9) hbad)
    · have hbad : (8:Nat)=9 := hSelectedC.1.symm.trans h2.2.2.2.1
      exact False.elim ((by decide : (8:Nat)≠9) hbad)
  have hBnew : B=10::D := by simpa only [hSelectedB.1] using hBword
  have hHnew : H=0::K := by simpa only [hSelectedB.2.2] using hHshape
  have hCnew : C=8::T := by simpa only [hSelectedC.1] using hCword
  have hKword : K=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
    simp only [K,hSelectedB.1,Nat.reduceDiv]
  have hy17 : y=17 := by
    simp only [y,hSelectedC.1,hSelectedC.2,Nat.reduceAdd,Nat.reduceMod]
  have hZnew : Z=1::17::N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
    simpa only [hy17,L,hSelectedC.1,Nat.reduceAdd,Nat.reduceDiv] using hZshape
  have hLquot : (17+exitCarry L.reverse 0)/10=1 := seventeen_div_ten _ hLv
  have hU0head : (U0++[4]).headD 0=9 := by
    rw [←h42head,hy17,hLquot] <;> decide
  have hU0ne : U0≠[] := by
    intro hn
    have hbad : (4:Nat)=9 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hU0head
    exact (by decide : (4:Nat)≠9) hbad
  obtain ⟨u,U,hUword⟩ := List.exists_cons_of_ne_nil hU0ne
  have hu9 : u=9 := by
    simpa only [hUword,List.cons_append,List.headD_cons] using hU0head
  have hRnew : R=3::9::U := by
    simpa only [hr3,hUword,hu9] using hRword
  have hU : bounded U := fun x hx => hR x (by
    rw [hRnew]; exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem 9 hx))
  have hUr : exitCarry U.reverse 0=0 := by
    have hz : (9+exitCarry U.reverse 0)/10=0 := by
      simpa only [hUword,hu9,List.reverse_cons,exit_append,exitCarry] using hU0r
    exact zero_after_nine _ hz
  have h40tail : elevenFollowingPhase40 0 K=T++[10] := by
    have hh := (phase40_eight_zero_factor K hK).symm.trans
      (show elevenFollowingPhase40 8 (0::K)=(8::T)++[10] by
        simpa only [hHnew,hCnew] using h40)
    simpa only [Nat.reduceAdd,List.cons_append,List.cons.injEq] using hh
  have hDne : D≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hSelectedB.2.1
    exact (by decide : (1:Nat)≠0) hbad
  have hTne : T≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hSelectedC.2
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨d,A,hDword⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨t,J,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hA : bounded A := fun x hx => hD x (by
    rw [hDword]; exact List.mem_cons_of_mem d hx)
  have hJ : bounded J := fun x hx => hT x (by
    rw [hTword]; exact List.mem_cons_of_mem t hx)
  have ha : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hJr : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  let k := (d+1)%10+(d+exitCarry A.reverse 1)%10
  let K1 := N152CarrySeparation.NeutralRunInverse.aligned A ((d+1)/10) 1
  have hKshape : K=k::K1 := by
    simpa only [hDword,aligned_cons,k,K1] using hKword
  have hK1 : bounded K1 := fun x hx => hK x (by
    rw [hKshape]; exact List.mem_cons_of_mem k hx)
  have hq : exitCarry K1.reverse 1≤1 := exit_bound K1.reverse 1 (by decide)
    (fun x hx => hK1 x (List.mem_reverse.mp hx))
  have hDr : (d+exitCarry A.reverse 1)/10=0 := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hSelectedB.2.1
  have hTr : (t+exitCarry J.reverse 1)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hSelectedC.2
  have htCell : t=k%10+((k+exitCarry K1.reverse 1)/10)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h40tail
    simpa only [hKshape,hTword,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceDiv,Nat.zero_add,Nat.add_zero] using hh.symm
  let z := t%10+(t+exitCarry J.reverse 1)%10
  let L1 := N152CarrySeparation.NeutralRunInverse.aligned J (t/10) 1
  have hZdeep : Z=1::17::z::L1 := by
    simpa only [hTword,aligned_cons,z,L1,Nat.add_zero] using hZnew
  have hL1 : bounded L1 := fun x hx => hZ x (by
    rw [hZdeep]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 17 (List.mem_cons_of_mem z hx)))
  have hv1 : exitCarry L1.reverse 0≤1 := exit_bound L1.reverse 0 (by decide)
    (fun x hx => hL1 x (List.mem_reverse.mp hx))
  have h42deep :
      (z+1)%10+(17+(z+exitCarry L1.reverse 0)/10)%10=(U++[4]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.tail.tail.tail.headD 0) h42
    simpa only [hZdeep,hRnew,elevenFollowingPhase42,digits,exitCarry,
      List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,List.tail_cons,
      List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add] using hh
  have hDeepUpper :
      (z+1)%10+(17+(z+exitCarry L1.reverse 0)/10)%10≤9 := by
    rw [h42deep]
    exact zero_terminal_four_head_upper U hUr
  have hRows := three_eighth_scalar d (exitCarry A.reverse 1) k
    (exitCarry K1.reverse 1) t (exitCarry J.reverse 1) z (exitCarry L1.reverse 0)
    ha hq hJr hv1 hDr rfl htCell hTr rfl hDeepUpper
  have hdset : d=1 ∨ d=2 ∨ d=6 := by
    rcases hRows with h0 | h1 | h2 | h3
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h1.1)
    · exact Or.inr (Or.inr h2.1)
    · exact Or.inr (Or.inr h3.1)
  have hDTlen : D.length=T.length := by
    apply Nat.add_right_cancel
    simpa only [thirteen_ten_phase40_length,hKword,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using
      congrArg List.length h40tail
  have hAne : A≠[] := by
    intro hn
    have hAr1 : exitCarry A.reverse 1=1 := by rw [hn] <;> rfl
    have hAJlen : A.length=J.length := by
      apply Nat.add_right_cancel
      simpa only [hDword,hTword,List.length_cons] using hDTlen
    have hJnil : J=[] := by
      apply List.length_eq_zero.mp
      simpa only [hn,List.length_nil] using hAJlen.symm
    have hJr1 : exitCarry J.reverse 1=1 := by rw [hJnil] <;> rfl
    rcases hRows with h0 | h1 | h2 | h3
    · have hK1nil : K1=[] := by simp only [K1,hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left]
      have hlast := congrArg (fun X : List Nat => X.reverse.headD 0) h40tail
      have hbad : (9:Nat)=10 := by
        simpa only [hKshape,h0.2.2.1,hK1nil,elevenFollowingPhase40,digits,exitCarry,
          List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
          List.append_nil,List.cons_append,List.singleton_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using hlast
      exact (by decide : (9:Nat)≠10) hbad
    · have hbad : (1:Nat)=0 := hAr1.symm.trans h1.2.1
      exact (by decide : (1:Nat)≠0) hbad
    · have hbad : (1:Nat)=0 := hAr1.symm.trans h2.2.1
      exact (by decide : (1:Nat)≠0) hbad
    · have hbad : (1:Nat)=0 := hJr1.symm.trans h3.2.2.2.2
      exact (by decide : (1:Nat)≠0) hbad
  have hDlength : 2≤D.length := by
    have hAlen : 0<A.length := by
      cases A with
      | nil => exact False.elim (hAne rfl)
      | cons a A => exact Nat.zero_lt_succ A.length
    simpa only [hDword,List.length_cons] using two_of_positive_tail_length A.length hAlen
  have hDheads : D.headD 0=1 ∨ D.headD 0=2 ∨ D.headD 0=6 := by
    simpa only [hDword,List.headD_cons] using hdset
  exact ⟨D,K,T,U,hBnew,hHnew,hCnew,hZnew,hRnew,hD,hK,hT,hU,
    hSelectedB.2.1,hSelectedC.2,hUr,hKword,h40tail,hDlength,hDheads⟩

#print axioms zero_terminal_four_head_upper
#print axioms phase40_eight_zero_factor
#print axioms late_three_full_next_cells

end PhaseFortyThreeSevenEightSixteenLateFifteenThreeResidual
end UniformCapLeftTailDynamics
