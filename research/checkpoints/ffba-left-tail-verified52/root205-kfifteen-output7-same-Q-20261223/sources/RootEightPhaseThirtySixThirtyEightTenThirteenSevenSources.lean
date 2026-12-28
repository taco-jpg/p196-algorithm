import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources

/-! The actual output7 continuation of the same phase36/38 prefix.
The existing normal scan and odd-state inverse are reused. The new
aligned output1/10 inverse keeps its actual source and reflected ports.
SOURCE_ONLY: compilation and independent review are still required. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters PhaseThirtySixPrefixBounds
open PhaseThirtySixCommonInverseSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtySixThirtyEightTenThirteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSources

private theorem aligned_one_ten_zero
    (a r b : Nat) (hr : r≤1) (hport : (a+r)/10=0)
    (hhead : a%10+(a+r)%10=b) (hb : b=1 ∨ b=10) :
    (a=0 ∧ r=1 ∧ b=1) ∨ (a=5 ∧ r=0 ∧ b=10) := by
  have har : a+r<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt har] at hhead
  rcases hb with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem aligned_one_ten_high
    (a r b : Nat) (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=1)
    (hhead : a%10+(a+r)%10=b) (hb : b=1 ∨ b=10) :
    (a=10 ∧ r=1 ∧ b=1) ∨ (a=15 ∧ r=0 ∧ b=10) := by
  by_cases ha10 : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    subst a
    subst r
    rcases hb with rfl | rfl <;>
      simp only [Nat.reduceMod,Nat.reduceAdd] at hhead <;> omega
  · have ham : a%10=a-10 := by omega
    have harm : (a+r)%10=a+r-10 := by omega
    rw [ham,harm] at hhead
    rcases hb with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩

def SevenEarlierHeadRows (d c a b r : Nat) : Prop :=
  (d=3 ∧ c=6 ∧ a=0 ∧ b=1 ∧ r=1) ∨
  (d=3 ∧ c=6 ∧ a=5 ∧ b=10 ∧ r=0) ∨
  (d=7 ∧ c=15 ∧ a=10 ∧ b=1 ∧ r=1) ∨
  (d=7 ∧ c=15 ∧ a=15 ∧ b=10 ∧ r=0)

/-- The complete original phase36 and phase38 maps are the first conjuncts.
The actual next coefficient makes the scan step available without adding
a width hypothesis. The two high rows retain aligned inlet1. -/
theorem phase36_phase38_ten_thirteen_seven_sources
    (U T S W : List Nat) (u : Nat)
    (hU : bounded U) (hT : bounded T) (hS : bounded S)
    (hTr : exitCarry T.reverse 0=0)
    (hSword : S=N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
    (h36 : phase18Prefix U=(8::T)++[4])
    (h38 : phase8Prefix S 8=11::6::10::13::7::u::W) :
    (phase18Prefix U=(8::T)++[4]) ∧
    (phase8Prefix S 8=11::6::10::13::7::u::W) ∧
    ∃ (d c a b : Nat) (D R : List Nat),
      T=6::6::8::d::a::D ∧ S=12::12::16::c::b::R ∧
      bounded D ∧ bounded R ∧
      R=N152CarrySeparation.NeutralRunInverse.aligned D (a/10) 0 ∧
      SevenEarlierHeadRows d c a b (exitCarry D.reverse 0) ∧
      u::W=phase38Scan R (b/10) ((b+exitCarry R.reverse 0)%10) := by
  refine ⟨h36,h38,?_⟩
  obtain ⟨d,c,D0,R0,hTfull,hSfull,hD0,hR0,hRword,hRows,hcut,hstate⟩ :=
    phase36_phase38_ten_thirteen_sources U T S (7::u::W)
      hU hT hS hTr hSword h36 (by intro hn; cases hn) h38
  have hci : c/10≤1 := by
    rcases hRows with ⟨_,hc,_⟩ | ⟨_,hc,_⟩ <;>
      simp only [hc,Nat.reduceDiv] <;> decide
  obtain ⟨b,R,hRshape,hR,hi,hNext,hOneState⟩ :=
    kten_earlier_scan_step R0 (u::W) (c/10)
      ((c+exitCarry R0.reverse 0)%10) 6 7 hR0 hci
      (by intro hn; cases hn) hstate (by decide) (by decide) hcut.symm
  have hb : b≤18 := hR0 b (by rw [hRshape]; exact List.mem_cons_self)
  have hr : exitCarry R.reverse 0≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hOne := kten_earlier_odd_choices b (c/10) (exitCarry R.reverse 0)
    1 hb hci hr (Or.inl rfl) hOneState
  have hTail : u::W=phase38Scan R (b/10) ((b+exitCarry R.reverse 0)%10) := by
    simpa only [hOne.2] using hNext
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned D0 0 0=b::R :=
    hRword.symm.trans hRshape
  rcases hRows with ⟨hd3,hc6,hD0r⟩ | ⟨hd7,hc15,hD0r⟩
  · obtain ⟨a,D,hDshape,ha,hD,hrD,hquot,hhead,hRest⟩ :=
      aligned_zero_cons_inverse D0 R b 0 hD0 hD0r hAligned
    have hSelected := aligned_one_ten_zero a (exitCarry D.reverse 0) b
      hrD hquot hhead hOne.1
    refine ⟨d,c,a,b,D,R,?_,?_,hD,hR,hRest.symm,?_,hTail⟩
    · simpa only [hDshape] using hTfull
    · simpa only [hRshape] using hSfull
    · rcases hSelected with ⟨ha0,hr1,hb1⟩ | ⟨ha5,hr0,hb10⟩
      · exact Or.inl ⟨hd3,hc6,ha0,hb1,hr1⟩
      · exact Or.inr (Or.inl ⟨hd3,hc6,ha5,hb10,hr0⟩)
  · obtain ⟨a,D,hDshape,ha,hD,hrD,hquot,hhead,hRest⟩ :=
      aligned_zero_cons_inverse D0 R b 1 hD0 hD0r hAligned
    have hSelected := aligned_one_ten_high a (exitCarry D.reverse 0) b
      ha hrD hquot hhead hOne.1
    refine ⟨d,c,a,b,D,R,?_,?_,hD,hR,hRest.symm,?_,hTail⟩
    · simpa only [hDshape] using hTfull
    · simpa only [hRshape] using hSfull
    · rcases hSelected with ⟨ha10,hr1,hb1⟩ | ⟨ha15,hr0,hb10⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hd7,hc15,ha10,hb1,hr1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd7,hc15,ha15,hb10,hr0⟩))

/-- The actual K15 next1/6 output also excludes the empty residual border9. -/
theorem phase36_phase38_ten_thirteen_seven_one_six_sources
    (U T S W : List Nat) (u : Nat)
    (hU : bounded U) (hT : bounded T) (hS : bounded S)
    (hTr : exitCarry T.reverse 0=0)
    (hSword : S=N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
    (h36 : phase18Prefix U=(8::T)++[4]) (hu : u=1 ∨ u=6)
    (h38 : phase8Prefix S 8=11::6::10::13::7::u::W) :
    (phase18Prefix U=(8::T)++[4]) ∧
    (phase8Prefix S 8=11::6::10::13::7::u::W) ∧
    ∃ (d c a b : Nat) (D R : List Nat),
      T=6::6::8::d::a::D ∧ S=12::12::16::c::b::R ∧
      bounded D ∧ bounded R ∧ D≠[] ∧ R≠[] ∧
      R=N152CarrySeparation.NeutralRunInverse.aligned D (a/10) 0 ∧
      SevenEarlierHeadRows d c a b (exitCarry D.reverse 0) ∧
      u::W=phase38Scan R (b/10) ((b+exitCarry R.reverse 0)%10) := by
  obtain ⟨hKeep36,hKeep38,d,c,a,b,D,R,hTfull,hSfull,hD,hR,hRword,hRows,hcut⟩ :=
    phase36_phase38_ten_thirteen_seven_sources U T S W u
      hU hT hS hTr hSword h36 h38
  have hb : b=1 ∨ b=10 := by
    rcases hRows with h0 | h5 | h10 | h15
    · exact Or.inl h0.2.2.2.1
    · exact Or.inr h5.2.2.2.1
    · exact Or.inl h10.2.2.2.1
    · exact Or.inr h15.2.2.2.1
  have hRne : R≠[] := by
    intro hn
    have hh := congrArg (fun L : List Nat => L.headD 0) hcut
    rcases hb with hb | hb <;>
      simp only [hn,hb,phase38Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hh <;>
      rcases hu with hu | hu <;> omega
  have hDne : D≠[] := by
    intro hn
    apply hRne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hRword
  exact ⟨hKeep36,hKeep38,d,c,a,b,D,R,hTfull,hSfull,hD,hR,
    hDne,hRne,hRword,hRows,hcut⟩

#print axioms phase36_phase38_ten_thirteen_seven_sources
#print axioms phase36_phase38_ten_thirteen_seven_one_six_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSources
end UniformCapLeftTailDynamics
