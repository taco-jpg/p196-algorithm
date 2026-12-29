import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenSourceRefinement

/-! The actual17,11 arm is coupled to the late ten-thirteen head cover.
The full phase22/24 maps and all true reflected carries are retained.
The head9/head4 continuation is excluded by the complete phase22 defect6.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwoAlignedNineReverseZeroSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSeventeenElevenLateRefinement

abbrev SeventeenElevenLateHeadRows (x t z q : Nat) : Prop :=
  (x=4 ∧ t=5 ∧ z=0 ∧ q=0) ∨
  (x=4 ∧ t=7 ∧ z=4 ∧ q=0) ∨
  (x=4 ∧ t=7 ∧ z=5 ∧ q=1) ∨
  (x=9 ∧ t=6 ∧ z=4 ∧ q=1) ∨
  (x=9 ∧ t=7 ∧ z=5 ∧ q=0)

theorem phase22_seventeen_eleven_nine_complete_cut
    (P T : List Nat) (hP : bounded P) (hTne : T≠[])
    (hmap : 17::11::9::T=paddedScan P 1 1
      (8+exitCarry P.reverse 1) 4) :
    (17::11::9::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4) ∧
    5≤T.headD 0 ∧
    ∃ F i p, bounded F ∧ i≤1 ∧
      p+i=6+exitCarry F.reverse 1 ∧ T=paddedScan F i 1 p 4 := by
  obtain ⟨a,G,hPs,hG,ha,hi1,hCut1,hState1⟩ :=
    seventeen_eighteen_normal_cut P (11::9::T) 1
      (8+exitCarry P.reverse 1) 9 17 hP (by decide)
      (by intro hz; cases hz) (by omega) hmap (by decide) (by decide)
  obtain ⟨b,N,hGs,hN,hb,hi2,hCut2,hState2⟩ :=
    seventeen_eighteen_normal_cut G (9::T) ((a+1)/10)
      ((a+exitCarry G.reverse 1)%10) 8 11 hG hi1
      (by intro hz; cases hz)
      (by simpa only [Nat.reduceSub] using hState1)
      hCut1 (by decide) (by decide)
  obtain ⟨c,F,hNs,hF,hc,hi3,hCut3,hState3⟩ :=
    seventeen_eighteen_normal_cut N T ((b+(a+1)/10)/10)
      ((b+exitCarry N.reverse 1)%10) 3 9 hN hi2 hTne
      (by simpa only [Nat.reduceSub] using hState2)
      hCut2 (by decide) (by decide)
  have hState : (c+exitCarry F.reverse 1)%10+
      (c+(b+(a+1)/10)/10)/10=6+exitCarry F.reverse 1 := by
    simpa only [Nat.reduceSub] using hState3
  have hLow : (c+exitCarry F.reverse 1)%10≤T.headD 0 := by
    simpa only [←hCut3] using
      (scan4_head_bounds F ((c+(b+(a+1)/10)/10)/10) 1
        ((c+exitCarry F.reverse 1)%10) hi3).1
  exact ⟨hmap,by omega,F,(c+(b+(a+1)/10)/10)/10,
    (c+exitCarry F.reverse 1)%10,hF,hi3,hState,hCut3⟩

theorem phase22_phase24_seventeen_eleven_late_heads
    (P H A W : List Nat)
    (hP : bounded P) (hH : bounded H) (hA : bounded A) (hW : bounded W)
    (hMap : 17::11::H=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4)
    (hHr : exitCarry H.reverse 1=0)
    (hHword : aligned H 1 1=9::A)
    (hAr : exitCarry A.reverse 0=1)
    (hFinal : W++[4]=paddedScan A 0 0 0 2)
    (hWne : W≠[]) (hWh : W.headD 0=0 ∨ W.headD 0=4 ∨ W.headD 0=5) :
    (17::11::H=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4) ∧
    exitCarry H.reverse 1=0 ∧ aligned H 1 1=9::A ∧
    exitCarry A.reverse 0=1 ∧
    W++[4]=paddedScan A 0 0 0 2 ∧
    ∃ x t S G z Z, bounded S ∧ bounded G ∧ bounded Z ∧
      H=x::t::S ∧ A=(z+10)::G ∧ W=z::Z ∧ G=aligned S 0 1 ∧
      Z++[4]=paddedScan G 1 0 (z+exitCarry G.reverse 0) 2 ∧
      SeventeenElevenLateHeadRows x t z (exitCarry S.reverse 1) := by
  refine ⟨hMap,hHr,hHword,hAr,hFinal,?_⟩
  obtain ⟨_,_,x,T,hHshape,hT,hx,hAword,hHrows⟩ :=
    aligned_nine_reverse_zero_sources H A 1 hH (by decide) hHr hHword
  have hHdata : (x=4 ∨ x=9) ∧ exitCarry T.reverse 1=0 := by
    rcases hHrows with h0|h1
    · exact False.elim ((by decide : (1:Nat)≠0) h0.1)
    · exact h1.2
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons z Z =>
    have hZ : bounded Z := fun a ha => hW a (List.mem_cons_of_mem z ha)
    have hz : z=0 ∨ z=4 ∨ z=5 := by simpa only [List.headD_cons] using hWh
    have hPadNe : Z++[4]≠[] := by
      intro he
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    have hScan : z::(Z++[4])=paddedScan A 0 0 0 2 := by
      simpa only [List.cons_append] using hFinal
    obtain ⟨a,G,hAshape,hG,ha,hi,hhead,hcut⟩ :=
      seventeen_eighteen_nonterminal_cut A (Z++[4]) 0 0 0 2 z
        hA (by decide) hPadNe hScan
    have hg : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun u hu => hG u (List.mem_reverse.mp hu))
    have hqA : (a+exitCarry G.reverse 0)/10=1 := by
      simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr
    have ham : a%10=z := by simpa only [Nat.add_zero] using hhead.symm
    have haZ : a=z+10 := by omega
    have hAform : A=(z+10)::G := by simpa only [haZ] using hAshape
    have hi1 : (a+0)/10=1 := by omega
    have hm : (a+exitCarry G.reverse 0)%10=z+exitCarry G.reverse 0 := by omega
    have hTailMap : Z++[4]=paddedScan G 1 0 (z+exitCarry G.reverse 0) 2 := by
      simpa only [hi1,hm] using hcut
    cases T with
    | nil =>
      have hbad : (a::G : List Nat)=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hAshape.symm.trans hAword
      exact False.elim (List.noConfusion hbad)
    | cons t S =>
      have ht : t≤18 := hT t List.mem_cons_self
      have hS : bounded S := fun u hu => hT u (List.mem_cons_of_mem t hu)
      let q := exitCarry S.reverse 1
      have hq : q≤1 := exit_bound S.reverse 1 (by decide)
        (fun u hu => hS u (List.mem_reverse.mp hu))
      have hTq : (t+q)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,q] using hHdata.2
      have ht9 : t≤9 := by omega
      have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
      have htqm : (t+q)%10=t+q := Nat.mod_eq_of_lt (by omega)
      rcases hHdata.1 with hx4|hx9
      · have hCells : (a::G : List Nat)=
            (t%10+(t+q)%10)::aligned S (t/10) 1 := by
          simpa only [hx4,Nat.reduceAdd,Nat.reduceDiv,aligned_cons,Nat.add_zero,q]
            using hAshape.symm.trans hAword
        have hEq : a=2*t+q := by
          have hh := (List.cons.inj hCells).1
          rw [htm,htqm] at hh
          omega
        have hRows : (t=5 ∧ z=0 ∧ q=0) ∨
            (t=7 ∧ z=4 ∧ q=0) ∨ (t=7 ∧ z=5 ∧ q=1) := by
          rcases hz with hz0|hz4|hz5
          · left; omega
          · right; left; omega
          · right; right; omega
        have ht7 : t≤7 := by
          rcases hRows with h0|h4|h5
          · omega
          · omega
          · omega
        have hdiv : t/10=0 := Nat.div_eq_of_lt (by omega)
        have hGword : G=aligned S 0 1 := by
          simpa only [hdiv] using (List.cons.inj hCells).2
        refine ⟨x,t,S,G,z,Z,hS,hG,hZ,hHshape,hAform,rfl,hGword,hTailMap,?_⟩
        rcases hRows with h0|h4|h5
        · exact Or.inl ⟨hx4,h0.1,h0.2.1,h0.2.2⟩
        · exact Or.inr (Or.inl ⟨hx4,h4.1,h4.2.1,h4.2.2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hx4,h5.1,h5.2.1,h5.2.2⟩))
      · have hCells : (a::G : List Nat)=
            ((t+1)%10+(t+q)%10)::aligned S ((t+1)/10) 1 := by
          simpa only [hx9,Nat.reduceAdd,Nat.reduceDiv,aligned_cons,q]
            using hAshape.symm.trans hAword
        have ht8 : t≤8 := by
          by_cases htEq : t=9
          · have hq0 : q=0 := by omega
            have ha9 : a=9 := by
              simpa only [htEq,hq0,Nat.reduceAdd,Nat.reduceMod]
                using (List.cons.inj hCells).1
            omega
          · omega
        have hm1 : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
        have hEq : a=2*t+1+q := by
          have hh := (List.cons.inj hCells).1
          rw [hm1,htqm] at hh
          omega
        have hTrip : 17::11::9::t::S=
            paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 := by
          simpa only [hHshape,hx9] using hMap
        have hComplete := phase22_seventeen_eleven_nine_complete_cut
          P (t::S) hP (by intro he; cases he) hTrip
        have ht5 : 5≤t := by
          simpa only [List.headD_cons] using hComplete.2.1
        have hRows : (t=6 ∧ z=4 ∧ q=1) ∨ (t=7 ∧ z=5 ∧ q=0) := by
          rcases hz with hz0|hz4|hz5
          · omega
          · left; omega
          · right; omega
        have ht7 : t≤7 := by
          rcases hRows with h4|h5
          · omega
          · omega
        have hdiv : (t+1)/10=0 := Nat.div_eq_of_lt (by omega)
        have hGword : G=aligned S 0 1 := by
          simpa only [hdiv] using (List.cons.inj hCells).2
        refine ⟨x,t,S,G,z,Z,hS,hG,hZ,hHshape,hAform,rfl,hGword,hTailMap,?_⟩
        rcases hRows with h4|h5
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx9,h4.1,h4.2.1,h4.2.2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx9,h5.1,h5.2.1,h5.2.2⟩)))

#print axioms phase22_seventeen_eleven_nine_complete_cut
#print axioms phase22_phase24_seventeen_eleven_late_heads
end PhaseTwentyTwoSeventeenElevenLateRefinement
end UniformCapLeftTailDynamics
