import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
import Lean.PrivateName

/-! The actual four-cell phase37 opening 8,6,6,8.
The complete phase34 terminal10 and phase36 terminal4 maps are retained.
No fifth output12 or18 is assumed. Existing scalar and carry obstructions
are reused through exact private-name aliases. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelveTerminalSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFiveOnePullback
open PhaseThirtySixCommonInverseSources PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "four36_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))

macro "four36_append_four_ne_nil" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.append_four_ne_nil))

macro "four36_aligned_two_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.aligned_two_scalar))

macro "four34_small_pad_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_small_pad_upper))

macro "four34_seven_pad_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_seven_pad_lower))

macro "four34_sixteen_pad_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_sixteen_pad_lower))

namespace PhaseThirtyFourThirtySixFourCellSources

theorem phase36_eight_six_six_eight_source_prefix
    (U T : List Nat) (hU : bounded U)
    (hmap : phase18Prefix U=(8::6::6::8::T)++[4]) :
    ∃ (a0 a1 a2 a3 : Nat) (R : List Nat),
      U=a0::a1::a2::a3::R ∧ bounded R ∧ R≠[] ∧
      (a0=5 ∨ a0=14) ∧ (a1=1 ∨ a1=10) ∧
      (a2=5 ∨ a2=14) ∧ (a3=3 ∨ a3=12) ∧ a3/10≤1 ∧
      T++[4]=phase36Scan R (a3/10) ((a3+exitCarry R.reverse 0)%10) ∧
      (a3+exitCarry R.reverse 0)%10+a3/10=3+exitCarry R.reverse 0 := by
  have hstart : phase36Scan U 0 (3+exitCarry U.reverse 0)=
      8::6::6::8::(T++[4]) := by
    simpa only [phase18Prefix,phase36Scan,List.cons_append] using hmap
  obtain ⟨a0,A0,hU0,hA0,hi1,hcut1,hstate1⟩ :=
    prefix36_normal_step U (6::6::8::(T++[4])) 0
      (3+exitCarry U.reverse 0) 3 8 hU (by decide)
      (by intro hn; cases hn) (by simp only [Nat.add_zero])
      (by decide) (by decide) hstart
  obtain ⟨a1,A1,hU1,hA1,hi2,hcut2,hstate2⟩ :=
    prefix36_normal_step A0 (6::8::(T++[4])) ((a0+0)/10)
      ((a0+exitCarry A0.reverse 0)%10) 5 6 hA0 hi1
      (by intro hn; cases hn) hstate1 (by decide) (by decide) hcut1.symm
  obtain ⟨a2,A2,hU2,hA2,hi3,hcut3,hstate3⟩ :=
    prefix36_normal_step A1 (8::(T++[4])) ((a1+(a0+0)/10)/10)
      ((a1+exitCarry A1.reverse 0)%10) 1 6 hA1 hi2
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  obtain ⟨a3,R,hU3,hR,hi4,hcut4,hstate4⟩ :=
    prefix36_normal_step A2 (T++[4]) ((a2+(a1+(a0+0)/10)/10)/10)
      ((a2+exitCarry A2.reverse 0)%10) 5 8 hA2 hi3
      (four36_append_four_ne_nil T) hstate3 (by decide) (by decide) hcut3.symm
  have ha0 : a0≤18 := hU a0 (by rw [hU0]; exact List.mem_cons_self)
  have ha1 : a1≤18 := hA0 a1 (by rw [hU1]; exact List.mem_cons_self)
  have ha2 : a2≤18 := hA1 a2 (by rw [hU2]; exact List.mem_cons_self)
  have ha3 : a3≤18 := hA2 a3 (by rw [hU3]; exact List.mem_cons_self)
  have hr0 : exitCarry A0.reverse 0≤1 := exit_bound A0.reverse 0 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have hr1 : exitCarry A1.reverse 0≤1 := exit_bound A1.reverse 0 (by decide)
    (fun x hx => hA1 x (List.mem_reverse.mp hx))
  have hr2 : exitCarry A2.reverse 0≤1 := exit_bound A2.reverse 0 (by decide)
    (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hc0 := four36_odd_choices a0 0 (exitCarry A0.reverse 0) 5
    ha0 (by decide) hr0 (Or.inr (Or.inr (Or.inl rfl))) hstate1
  have hc1 := four36_odd_choices a1 ((a0+0)/10)
    (exitCarry A1.reverse 0) 1 ha1 hi1 hr1 (Or.inl rfl) hstate2
  have hc2 := four36_odd_choices a2 ((a1+(a0+0)/10)/10)
    (exitCarry A2.reverse 0) 5 ha2 hi2 hr2
      (Or.inr (Or.inr (Or.inl rfl))) hstate3
  have hc3 := four36_odd_choices a3 ((a2+(a1+(a0+0)/10)/10)/10)
    (exitCarry R.reverse 0) 3 ha3 hi3 hrR (Or.inr (Or.inl rfl)) hstate4
  have hcut : T++[4]=phase36Scan R (a3/10)
      ((a3+exitCarry R.reverse 0)%10) := by
    simpa only [hc3.2] using hcut4
  have hstate : (a3+exitCarry R.reverse 0)%10+a3/10=
      3+exitCarry R.reverse 0 := by
    simpa only [hc3.2] using hstate4
  have hRne : R≠[] := phase36_terminal_four_state_ne_nil R T (a3/10)
    ((a3+exitCarry R.reverse 0)%10) 3 (by decide) hstate hcut
  refine ⟨a0,a1,a2,a3,R,?_,hR,hRne,hc0.1,hc1.1,hc2.1,hc3.1,?_,hcut,hstate⟩
  · rw [hU0,hU1,hU2,hU3]
  · simpa only [hc3.2] using hi4

theorem phase36_aligned_four_opening_rows
    (J U T : List Nat) (hJ : bounded J) (hU : bounded U)
    (hJr : exitCarry J.reverse 1=0)
    (hUword : U=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (hmap : phase18Prefix U=(8::6::6::8::T)++[4]) :
    ∃ j k A, J=j::k::A ∧ bounded A ∧
      OpeningRows j k (exitCarry A.reverse 1) := by
  obtain ⟨a0,a1,a2,a3,R,hUshape,hR,hRne,ha0,ha1,ha2,ha3,
    hi,hcut,hstate⟩ :=
    phase36_eight_six_six_eight_source_prefix U T hU hmap
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned J 0 1=
      a2::a3::R :=
    (List.cons.inj (List.cons.inj (hUword.symm.trans hUshape)).2).2
  cases J with
  | nil =>
    have hbad : ([] : List Nat)=a2::a3::R := hAligned
    cases hbad
  | cons j B =>
    have hj : j≤18 := hJ j List.mem_cons_self
    have hB : bounded B := fun x hx => hJ x (List.mem_cons_of_mem j hx)
    cases B with
    | nil =>
      have hbad := congrArg List.length hAligned
      simp only [N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil] at hbad
      omega
    | cons k A =>
      have hk : k≤18 := hB k List.mem_cons_self
      have hA : bounded A := fun x hx => hB x (List.mem_cons_of_mem k hx)
      have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hzero : (j+(k+exitCarry A.reverse 1)/10)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hJr
      have hu : a2=j%10+(j+(k+exitCarry A.reverse 1)/10)%10 := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hAligned
        simpa only [aligned_cons,List.headD_cons,Nat.add_zero,
          List.reverse_cons,exit_append,exitCarry] using hh.symm
      have hv : a3=(k+j/10)%10+(k+exitCarry A.reverse 1)%10 := by
        have hh := congrArg (fun X : List Nat => X.tail.headD 0) hAligned
        simpa only [aligned_cons,List.tail_cons,List.headD_cons,Nat.add_zero]
          using hh.symm
      exact ⟨j,k,A,rfl,hA,
        four36_aligned_two_scalar j k (exitCarry A.reverse 1) a2 a3
          hj hk hr hzero hu hv ha2 ha3⟩

abbrev FourCellOpeningSources (K L J U T : List Nat) : Prop :=
  bounded K ∧ K≠[] ∧ bounded L ∧ bounded J ∧ bounded U ∧
    exitCarry K.reverse 1=1 ∧ exitCarry K 1=1 ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=0 ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 ∧
    phase34AfterFive (0::L)=(5::J)++[10] ∧
    U=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    phase18Prefix U=(8::6::6::8::T)++[4] ∧
    ∃ a m B M A G,
      K=a::B ∧ L=m::M ∧ J=2::11::A ∧
      bounded B ∧ bounded M ∧ bounded A ∧ A≠[] ∧
      M=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
      exitCarry B 1=1 ∧
      ((a=10 ∧ m=2 ∧ exitCarry B.reverse 1=1 ∧ exitCarry L.reverse 1=0) ∨
       (a=15 ∧ m=11 ∧ exitCarry B.reverse 1=0 ∧ exitCarry L.reverse 1=1)) ∧
      exitCarry A 1=1 ∧ exitCarry A.reverse 1=1 ∧
      phase34AfterCell m M=(11::A)++[10] ∧
      U=14::10::5::3::G ∧
      G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧
      bounded G ∧ G≠[] ∧
      T++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)

theorem phase34_phase36_four_two_eleven_sources
    (K L J U T : List Nat)
    (hK : bounded K) (hKne : K≠[]) (hL : bounded L)
    (hJ : bounded J) (hU : bounded U)
    (hKr : exitCarry K.reverse 1=1) (hKf : exitCarry K 1=1)
    (hJf : exitCarry J 0=1) (hJr : exitCarry J.reverse 1=0)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1)
    (hcut34 : phase34AfterFive (0::L)=(5::J)++[10])
    (hUword : U=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (hcut36 : phase18Prefix U=(8::6::6::8::T)++[4]) :
    FourCellOpeningSources K L J U T := by
  refine ⟨hK,hKne,hL,hJ,hU,hKr,hKf,hJf,hJr,hLword,hcut34,
    hUword,hcut36,?_⟩
  obtain ⟨j,k,A,hJword,hA,hRows⟩ :=
    phase36_aligned_four_opening_rows J U T hJ hU hJr hUword hcut36
  have hj : j=2 ∨ j=7 := by
    rcases hRows with ⟨hj2,_,_⟩ | ⟨hj2,_,_⟩ | ⟨hj7,_,_⟩ | ⟨hj7,_,_⟩
    · exact Or.inl hj2
    · exact Or.inl hj2
    · exact Or.inr hj7
    · exact Or.inr hj7
  obtain ⟨a,m,B,M,hKword,hLfull,hB,hM,hMword,hBf,hSources,hResidual⟩ :=
    phase34_two_seven_pullback K L A j k hK hKne hL hKr hKf hLword
      (by simpa only [hJword] using hcut34) hj
  have hHead : (phase34AfterCell m M).headD 0=k := by
    simpa only [List.cons_append,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hResidual
  have hGood : j=2 ∧ k=11 ∧ exitCarry A.reverse 1=1 := by
    rcases hRows with ⟨hj2,hk11,hr1⟩ | ⟨hj2,hk16,hr0⟩ |
      ⟨hj7,hk1,hr1⟩ | ⟨hj7,hk6,hr0⟩
    · exact ⟨hj2,hk11,hr1⟩
    · have hmSet : m=2 ∨ m=11 := by
        rcases hSources with ⟨_,_,hm2,_,_⟩ | ⟨_,_,hm11,_,_⟩ |
          ⟨_,_,_,_,hj7⟩ | ⟨_,_,_,_,hj7⟩
        · exact Or.inl hm2
        · exact Or.inr hm11
        · omega
        · omega
      have hUpper := four34_small_pad_upper M m hM hmSet
      rw [hHead] at hUpper
      omega
    · rcases hSources with ⟨_,_,_,_,hj2⟩ | ⟨_,_,_,_,hj2⟩ |
        ⟨_,_,hm7,_,_⟩ | ⟨_,_,hm16,_,_⟩
      · omega
      · omega
      · have hLower := four34_seven_pad_lower M hM
        rw [←hm7,hHead] at hLower
        omega
      · have hLower := four34_sixteen_pad_lower M hM
        rw [←hm16,hHead] at hLower
        omega
    · rcases hSources with ⟨_,_,_,_,hj2⟩ | ⟨_,_,_,_,hj2⟩ |
        ⟨_,_,hm7,_,_⟩ | ⟨_,_,hm16,_,_⟩
      · omega
      · omega
      · have hLower := four34_seven_pad_lower M hM
        rw [←hm7,hHead] at hLower
        omega
      · exact False.elim (phase34_sixteen_six_reverse_impossible M A hM hA hr0
          (by simpa only [hm16,hk6] using hResidual))
  obtain ⟨hj2,hk11,hAr⟩ := hGood
  subst j
  rw [hk11] at hJword hResidual
  have hAf : exitCarry A 1=1 := by
    simpa only [hJword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJf
  have hArms :
      (a=10 ∧ m=2 ∧ exitCarry B.reverse 1=1 ∧ exitCarry L.reverse 1=0) ∨
      (a=15 ∧ m=11 ∧ exitCarry B.reverse 1=0 ∧ exitCarry L.reverse 1=1) := by
    rcases hSources with ⟨ha,hf,hm,hp,_⟩ | ⟨ha,hf,hm,hp,_⟩ |
      ⟨_,_,_,_,h27⟩ | ⟨_,_,_,_,h27⟩
    · exact Or.inl ⟨ha,hm,hf,hp⟩
    · exact Or.inr ⟨ha,hm,hf,hp⟩
    · omega
    · omega
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned J 0 1=
      5::3::N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
    simp only [hJword,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hAr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  obtain ⟨a0,a1,a2,a3,R,hUshape,hR,hRne,ha0,ha1,ha2,ha3,
    hi,hcut,hstate⟩ :=
    phase36_eight_six_six_eight_source_prefix U T hU hcut36
  have hh := hUword.symm.trans hUshape
  rw [hAligned] at hh
  have hTail : 3::N152CarrySeparation.NeutralRunInverse.aligned A 1 1=a3::R :=
    (List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).2
  have ha3exact : a3=3 := (List.cons.inj hTail).1.symm
  have hPair : N152CarrySeparation.NeutralRunInverse.aligned A 1 1=R :=
    (List.cons.inj hTail).2
  have hAne : A≠[] := by
    intro hn
    have hbad : ([] : List Nat)=R := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hPair
    exact hRne hbad.symm
  have hUexact : U=14::10::5::3::R := by
    rw [hUword,hAligned,hPair]
  have hr : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hsmall : 3+exitCarry R.reverse 0<10 := by omega
  have hcutExact : T++[4]=phase36Scan R 0 (3+exitCarry R.reverse 0) := by
    simpa only [ha3exact,Nat.reduceDiv,Nat.mod_eq_of_lt hsmall] using hcut
  exact ⟨a,m,B,M,A,R,hKword,hLfull,hJword,hB,hM,hA,hAne,
    hMword,hBf,hArms,hAf,hAr,hResidual,hUexact,hPair.symm,hR,hRne,hcutExact⟩

abbrev Phase37FourCellOpeningTrace (Q : Nat → List Nat) (T : List Nat) : Prop :=
  ∃ K L J,
    Q 33=12::9::K ∧ Q 34=5::0::L ∧ Q 35=7::5::J ∧
    Q 37=8::6::6::8::T ∧ FourCellOpeningSources K L J (Q 36) T

theorem returning_phase37_eight_six_six_eight_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (T : List Nat) (h37prefix : Q 37=8::6::6::8::T) :
    Head12CompleteTrace Q ∧ Phase37FourCellOpeningTrace Q T := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  have hSaved := hkeep
  obtain ⟨_,_,_,_,_,_,_,_,hterminal,_,hCouple⟩ := hSaved
  have hSix : (Q 37).tail.headD 0=6 := by
    simp only [h37prefix,List.tail_cons,List.headD_cons]
  have hFive : (Q 35).tail.headD 0=5 := by
    rcases hCouple with ⟨_,h5,_,_,_⟩ | ⟨_,_,hOther,_,_⟩
    · exact h5
    · rcases hOther with h8 | h9 <;> omega
  obtain ⟨T33,h33,hT33,hT33r,hT33f,hterms⟩ := hterminal
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,hLword,hL,h34,h35,hJ,hJne,
    hSourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,
    hVr,hVnine,hcut34,hcut36,hrest⟩ := hterms
  have hs5 : s=5 := by
    simpa only [h35,List.tail_cons,List.headD_cons] using hFive
  have hFront : b=9 ∧ u=0 ∧ exitCarry K.reverse 1=1 := by
    rcases hSourceRows with ⟨hb,hKr,hu,_,_⟩ | ⟨_,_,_,hs6,_⟩ | ⟨_,_,_,hs6,_⟩
    · exact ⟨hb,hu,hKr⟩
    · omega
    · omega
  obtain ⟨hb9,hu0,hKr⟩ := hFront
  have hV6 : V.headD 0=6 := by
    simpa only [h37,List.tail_cons] using hSix
  have he : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hJr : exitCarry J.reverse 1=0 := by
    have hh : 6=10+exitCarry J.reverse 1-4 := by
      simpa only [hs5,hV6,Nat.reduceMul] using hVhead
    rw [Nat.add_comm 10 (exitCarry J.reverse 1),
      Nat.add_sub_assoc (by decide : 4≤10) (exitCarry J.reverse 1)] at hh
    have hc : (0 : Nat)+6=exitCarry J.reverse 1+6 := hh
    exact (Nat.add_right_cancel hc).symm
  have hL11 : L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 := by
    simpa only [hb9,Nat.reduceAdd,Nat.reduceDiv] using hLword
  have hUword : Q 36=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
    simpa only [hs5,hJr,Nat.reduceMul,Nat.add_zero] using h36
  have h31 := hkeep.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hU,hMap36,_⟩ := h31
  have hRaw := phase34_phase36_four_two_eleven_sources K L J (Q 36) T
    hK hKne hL hJ hU hKr hKf hJf hJr hL11
    (by simpa only [hu0,hs5] using hcut34) hUword
    (hMap36.trans (congrArg (fun X : List Nat => X++[4]) h37prefix))
  have h33exact : Q 33=12::9::K := by rw [h33,hTb,hb9]
  have h34exact : Q 34=5::0::L := by simpa only [hu0] using h34
  have h35exact : Q 35=7::5::J := by simpa only [hs5] using h35
  exact ⟨hkeep,K,L,J,h33exact,h34exact,h35exact,h37prefix,hRaw⟩

end PhaseThirtyFourThirtySixFourCellSources

#print axioms PhaseThirtyFourThirtySixFourCellSources.phase36_eight_six_six_eight_source_prefix
#print axioms PhaseThirtyFourThirtySixFourCellSources.phase36_aligned_four_opening_rows
#print axioms PhaseThirtyFourThirtySixFourCellSources.phase34_phase36_four_two_eleven_sources
#print axioms PhaseThirtyFourThirtySixFourCellSources.returning_phase37_eight_six_six_eight_sources

end UniformCapLeftTailDynamics
