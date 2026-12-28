import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixPrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import Lean.PrivateName

/-! Necessary same-word phase36/38 sources for the actual phase39 prefix
11,6,10,13. The full terminal4 and phase38 residual remain explicit.
The later output6/8 selects nonempty residuals without a width assumption. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters PhaseThirtySixPrefixBounds
open PhaseThirtySixCommonInverseSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "kten_earlier_scan_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_normal_step))
macro "kten_earlier_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))
macro "kten_earlier_three_twelve_inverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.aligned_three_twelve_inverse))
macro "kten_earlier_scan_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_lower))

namespace PhaseThirtySixThirtyEightTenThirteenSources

private theorem even_six_source_choices
    (a i r : Nat) (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hstate : (a+r)%10+(a+i)/10=6+r) :
    (a=6 ∨ a=15) ∧ (a+i)/10=a/10 := by
  have hqr : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hqi : (a+i)/10=0 ∨ (a+i)/10=1 := by omega
  rcases hqr with hqr | hqr <;> rcases hqi with hqi | hqi
  · have ha6 : a=6 := by omega
    subst a
    exact ⟨Or.inl rfl, by omega⟩
  · omega
  · omega
  · have ha15 : a=15 := by omega
    subst a
    exact ⟨Or.inr rfl, by omega⟩

private theorem aligned_seven_sixteen_high
    (a r y : Nat) (ha : a≤18) (hr : r≤1)
    (hsource : (a+r)/10=1)
    (hhead : a%10+(a+r)%10=y) (hy : y=7 ∨ y=16) :
    (a=13 ∧ r=1 ∧ y=7) ∨ (a=18 ∧ r=0 ∧ y=16) := by
  by_cases ha10 : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    subst a
    subst r
    rcases hy with rfl | rfl <;>
      simp only [Nat.reduceMod,Nat.reduceAdd] at hhead <;> omega
  · have ham : a%10=a-10 := by omega
    have harm : (a+r)%10=a+r-10 := by omega
    rw [ham,harm] at hhead
    rcases hy with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem aligned_seven_sixteen_zero
    (a r y : Nat) (hr : r≤1) (hsource : (a+r)/10=0)
    (hhead : a%10+(a+r)%10=y) (hy : y=7 ∨ y=16) :
    (a=3 ∧ r=1 ∧ y=7) ∨ (a=8 ∧ r=0 ∧ y=16) := by
  have har : a+r<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt har] at hhead
  rcases hy with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem aligned_six_fifteen_zero
    (a r y : Nat) (hr : r≤1) (hsource : (a+r)/10=0)
    (hhead : a%10+(a+r)%10=y) (hy : y=6 ∨ y=15) :
    (a=3 ∧ r=0 ∧ y=6) ∨ (a=7 ∧ r=1 ∧ y=15) := by
  have har : a+r<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt har] at hhead
  rcases hy with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

/-- The terminal4 equation forbids the next output3 after 8,6,6. -/
theorem phase36_eight_six_six_head_lower
    (U A : List Nat) (j : Nat) (hU : bounded U)
    (hmap : phase18Prefix U=(8::6::6::j::A)++[4]) : 4≤j := by
  have hscan : phase36Scan U 0 (3+exitCarry U.reverse 0)=
      8::6::6::j::(A++[4]) := by
    simpa only [phase18Prefix,phase36Scan,List.cons_append] using hmap
  obtain ⟨a,R,hUword,hR,hi,hcut,hstate⟩ :=
    prefix36_normal_step U (6::6::j::(A++[4])) 0
      (3+exitCarry U.reverse 0) 3 8 hU (by decide)
      (by intro hn; cases hn) (by simp only [Nat.add_zero])
      (by decide) (by decide) hscan
  obtain ⟨b,S,hRword,hS,hj,hcut2,hstate2⟩ :=
    prefix36_normal_step R (6::j::(A++[4])) ((a+0)/10)
      ((a+exitCarry R.reverse 0)%10) 5 6 hR hi
      (by intro hn; cases hn) hstate (by decide) (by decide) hcut.symm
  obtain ⟨c,T,hSword,hT,hk,hcut3,hstate3⟩ :=
    prefix36_normal_step S (j::(A++[4])) ((b+(a+0)/10)/10)
      ((b+exitCarry S.reverse 0)%10) 1 6 hS hj
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  have hLower : (c+exitCarry T.reverse 0)%10≤j := by
    simpa only [←hcut3,List.headD_cons] using
      kten_earlier_scan_lower T ((c+(b+(a+0)/10)/10)/10)
        ((c+exitCarry T.reverse 0)%10)
  omega

/-- Four actual phase38 cells and the complete remaining shifted scan. -/
theorem phase38_ten_thirteen_source_prefix
    (S A : List Nat) (hS : bounded S) (hAne : A≠[])
    (h38 : phase8Prefix S 8=11::6::10::13::A) :
    ∃ (a0 a1 a2 a3 : Nat) (R : List Nat),
      S=a0::a1::a2::a3::R ∧ bounded R ∧
      (a0=3 ∨ a0=12) ∧ (a1=3 ∨ a1=12) ∧
      (a2=7 ∨ a2=16) ∧ (a3=6 ∨ a3=15) ∧ a3/10≤1 ∧
      A=phase38Scan R (a3/10) ((a3+exitCarry R.reverse 0)%10) ∧
      (a3+exitCarry R.reverse 0)%10+a3/10=6+exitCarry R.reverse 0 := by
  have hstart : phase38Scan S 1 (7+exitCarry S.reverse 0)=
      11::6::10::13::A := by
    simpa only [phase8Prefix,phase38Scan] using h38
  obtain ⟨a0,A0,hS0,hA0,hi1,hcut1,hstate1⟩ :=
    kten_earlier_scan_step S (6::10::13::A) 1
      (7+exitCarry S.reverse 0) 8 11 hS (by decide)
      (by intro hn; cases hn) (by omega) (by decide) (by decide) hstart
  obtain ⟨a1,A1,hS1,hA1,hi2,hcut2,hstate2⟩ :=
    kten_earlier_scan_step A0 (10::13::A) ((a0+1)/10)
      ((a0+exitCarry A0.reverse 0)%10) 3 6 hA0 hi1
      (by intro hn; cases hn) hstate1 (by decide) (by decide) hcut1.symm
  obtain ⟨a2,A2,hS2,hA2,hi3,hcut3,hstate3⟩ :=
    kten_earlier_scan_step A1 (13::A) ((a1+(a0+1)/10)/10)
      ((a1+exitCarry A1.reverse 0)%10) 3 10 hA1 hi2
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  obtain ⟨a3,R,hS3,hR,hi4,hcut4,hstate4⟩ :=
    kten_earlier_scan_step A2 A ((a2+(a1+(a0+1)/10)/10)/10)
      ((a2+exitCarry A2.reverse 0)%10) 7 13 hA2 hi3
      hAne hstate3 (by decide) (by decide) hcut3.symm
  have ha0 : a0≤18 := hS a0 (by rw [hS0]; exact List.mem_cons_self)
  have ha1 : a1≤18 := hA0 a1 (by rw [hS1]; exact List.mem_cons_self)
  have ha2 : a2≤18 := hA1 a2 (by rw [hS2]; exact List.mem_cons_self)
  have ha3 : a3≤18 := hA2 a3 (by rw [hS3]; exact List.mem_cons_self)
  have hr0 : exitCarry A0.reverse 0≤1 := exit_bound A0.reverse 0 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have hr1 : exitCarry A1.reverse 0≤1 := exit_bound A1.reverse 0 (by decide)
    (fun x hx => hA1 x (List.mem_reverse.mp hx))
  have hr2 : exitCarry A2.reverse 0≤1 := exit_bound A2.reverse 0 (by decide)
    (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have hr3 : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hc0 := kten_earlier_odd_choices a0 1 (exitCarry A0.reverse 0) 3
    ha0 (by decide) hr0 (Or.inr (Or.inl rfl)) hstate1
  have hc1 := kten_earlier_odd_choices a1 ((a0+1)/10)
    (exitCarry A1.reverse 0) 3 ha1 hi1 hr1
      (Or.inr (Or.inl rfl)) hstate2
  have hc2 := kten_earlier_odd_choices a2 ((a1+(a0+1)/10)/10)
    (exitCarry A2.reverse 0) 7 ha2 hi2 hr2
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hstate3
  have hc3 := even_six_source_choices a3
    ((a2+(a1+(a0+1)/10)/10)/10) (exitCarry R.reverse 0)
    ha3 hi3 hr3 hstate4
  refine ⟨a0,a1,a2,a3,R,?_,hR,hc0.1,hc1.1,hc2.1,hc3.1,?_,?_,?_⟩
  · rw [hS0,hS1,hS2,hS3]
  · simpa only [hc3.2] using hi4
  · simpa only [hc3.2] using hcut4
  · simpa only [hc3.2] using hstate4

/-- The same phase37 word is selected by its phase36 terminal4 map. -/
theorem phase36_phase38_ten_thirteen_sources
    (U T S A : List Nat) (hU : bounded U) (hT : bounded T)
    (hS : bounded S) (hTr : exitCarry T.reverse 0=0)
    (hSword : S=N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
    (h36 : phase18Prefix U=(8::T)++[4]) (hAne : A≠[])
    (h38 : phase8Prefix S 8=11::6::10::13::A) :
    ∃ (d c : Nat) (D R : List Nat),
      T=6::6::8::d::D ∧ S=12::12::16::c::R ∧
      bounded D ∧ bounded R ∧
      R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0 ∧
      ((d=3 ∧ c=6 ∧ exitCarry D.reverse 0=0) ∨
       (d=7 ∧ c=15 ∧ exitCarry D.reverse 0=1)) ∧
      A=phase38Scan R (c/10) ((c+exitCarry R.reverse 0)%10) ∧
      (c+exitCarry R.reverse 0)%10+c/10=6+exitCarry R.reverse 0 := by
  obtain ⟨a0,a1,a2,a3,R,hSfull,hR,ha0,ha1,ha2,ha3,hci,hcut,hstate⟩ :=
    phase38_ten_thirteen_source_prefix S A hS hAne h38
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned T 0 0=
      a0::a1::a2::a3::R := hSword.symm.trans hSfull
  obtain ⟨b0,T0,hT0,hb0,hT0b,hr0,hq0,hh0,hm0⟩ :=
    aligned_zero_cons_inverse T (a1::a2::a3::R) a0 0 hT hTr hAligned
  have hFirst : b0=6 ∧ exitCarry T0.reverse 0=0 ∧ a0=12 := by
    rcases kten_earlier_three_twelve_inverse b0 (exitCarry T0.reverse 0)
      a0 hr0 hq0 hh0 ha0 with ⟨hb1,_,_⟩ | hgood
    · exact False.elim (phase36_eight_one_impossible U T0 hU
        (by simpa only [hT0,hb1] using h36))
    · exact hgood
  obtain ⟨rfl,hT0r,rfl⟩ := hFirst
  have hm0zero : N152CarrySeparation.NeutralRunInverse.aligned T0 0 0=
      a1::a2::a3::R := by simpa only [Nat.reduceDiv] using hm0
  obtain ⟨b1,T1,hT1,hb1,hT1b,hr1,hq1,hh1,hm1⟩ :=
    aligned_zero_cons_inverse T0 (a2::a3::R) a1 0 hT0b hT0r hm0zero
  have hSecond : b1=6 ∧ exitCarry T1.reverse 0=0 ∧ a1=12 := by
    rcases kten_earlier_three_twelve_inverse b1 (exitCarry T1.reverse 0)
      a1 hr1 hq1 hh1 ha1 with ⟨hb1one,hT1r,_⟩ | hgood
    · have hm1zero : N152CarrySeparation.NeutralRunInverse.aligned T1 0 0=
          a2::a3::R := by simpa only [hb1one,Nat.reduceDiv] using hm1
      obtain ⟨b2,T2,hT2,hb2,hT2b,hr2,hq2,hh2,hm2⟩ :=
        aligned_zero_cons_inverse T1 (a3::R) a2 1 hT1b hT1r hm1zero
      have hHigh := aligned_seven_sixteen_high b2 (exitCarry T2.reverse 0)
        a2 hb2 hr2 hq2 hh2 ha2
      have hUpper : b2≤10 := phase36_eight_six_one_head_bound U T2 b2 hU
        (by simpa only [hT0,hT1,hT2,hb1one] using h36)
      rcases hHigh with ⟨h13,_,_⟩ | ⟨h18,_,_⟩ <;> omega
    · exact hgood
  obtain ⟨rfl,hT1r,rfl⟩ := hSecond
  have hm1zero : N152CarrySeparation.NeutralRunInverse.aligned T1 0 0=
      a2::a3::R := by simpa only [Nat.reduceDiv] using hm1
  obtain ⟨b2,T2,hT2,hb2,hT2b,hr2,hq2,hh2,hm2⟩ :=
    aligned_zero_cons_inverse T1 (a3::R) a2 0 hT1b hT1r hm1zero
  have hThird : b2=8 ∧ exitCarry T2.reverse 0=0 ∧ a2=16 := by
    rcases aligned_seven_sixteen_zero b2 (exitCarry T2.reverse 0)
      a2 hr2 hq2 hh2 ha2 with ⟨hb3,_,_⟩ | hgood
    · have hLower : 4≤b2 := phase36_eight_six_six_head_lower U T2 b2 hU
        (by simpa only [hT0,hT1,hT2] using h36)
      omega
    · exact hgood
  obtain ⟨rfl,hT2r,rfl⟩ := hThird
  have hm2zero : N152CarrySeparation.NeutralRunInverse.aligned T2 0 0=
      a3::R := by simpa only [Nat.reduceDiv] using hm2
  obtain ⟨d,D,hT3,hd,hD,hrD,hqd,hhd,hmd⟩ :=
    aligned_zero_cons_inverse T2 R a3 0 hT2b hT2r hm2zero
  have hRows0 := aligned_six_fifteen_zero d (exitCarry D.reverse 0)
    a3 hrD hqd hhd ha3
  have hd0 : d/10=0 := by
    rcases hRows0 with ⟨hd3,_,_⟩ | ⟨hd7,_,_⟩ <;> omega
  have hRows :
      (d=3 ∧ a3=6 ∧ exitCarry D.reverse 0=0) ∨
      (d=7 ∧ a3=15 ∧ exitCarry D.reverse 0=1) := by
    rcases hRows0 with ⟨hd3,hr0,hc6⟩ | ⟨hd7,hr1,hc15⟩
    · exact Or.inl ⟨hd3,hc6,hr0⟩
    · exact Or.inr ⟨hd7,hc15,hr1⟩
  refine ⟨d,a3,D,R,?_,hSfull,hD,hR,?_,hRows,hcut,hstate⟩
  · rw [hT0,hT1,hT2,hT3]
  · simpa only [hd0] using hmd.symm

/-- The next actual output6/8 also rules out the empty source border14. -/
theorem phase36_phase38_ten_thirteen_six_eight_sources
    (U T S V : List Nat) (u : Nat)
    (hU : bounded U) (hT : bounded T) (hS : bounded S)
    (hTr : exitCarry T.reverse 0=0)
    (hSword : S=N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
    (h36 : phase18Prefix U=(8::T)++[4]) (hu : u=6 ∨ u=8)
    (h38 : phase8Prefix S 8=11::6::10::13::u::V) :
    ∃ (d c : Nat) (D R : List Nat),
      T=6::6::8::d::D ∧ S=12::12::16::c::R ∧
      bounded D ∧ bounded R ∧ D≠[] ∧ R≠[] ∧
      R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0 ∧
      ((d=3 ∧ c=6 ∧ exitCarry D.reverse 0=0) ∨
       (d=7 ∧ c=15 ∧ exitCarry D.reverse 0=1)) ∧
      u::V=phase38Scan R (c/10) ((c+exitCarry R.reverse 0)%10) ∧
      (c+exitCarry R.reverse 0)%10+c/10=6+exitCarry R.reverse 0 := by
  obtain ⟨d,c,D,R,hTfull,hSfull,hD,hR,hRword,hRows,hcut,hstate⟩ :=
    phase36_phase38_ten_thirteen_sources U T S (u::V) hU hT hS hTr
      hSword h36 (by intro hn; cases hn) h38
  have hRne : R≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.headD 0) hcut
    rcases hRows with ⟨_,hc6,_⟩ | ⟨_,hc15,_⟩
    · simp only [hn,hc6,phase38Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] at hh
      rcases hu with hu | hu <;> omega
    · simp only [hn,hc15,phase38Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] at hh
      rcases hu with hu | hu <;> omega
  have hDne : D≠[] := by
    intro hn
    apply hRne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hRword
  exact ⟨d,c,D,R,hTfull,hSfull,hD,hR,hDne,hRne,hRword,hRows,hcut,hstate⟩

#print axioms phase36_eight_six_six_head_lower
#print axioms phase38_ten_thirteen_source_prefix
#print axioms phase36_phase38_ten_thirteen_sources
#print axioms phase36_phase38_ten_thirteen_six_eight_sources
end PhaseThirtySixThirtyEightTenThirteenSources
end UniformCapLeftTailDynamics
