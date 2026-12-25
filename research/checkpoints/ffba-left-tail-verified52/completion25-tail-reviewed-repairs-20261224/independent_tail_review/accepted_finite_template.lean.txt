import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPhaseEightPredecessor

/-! Pull the actual phase-eight fourth-coefficient restriction through the
same phase-five, six, and seven transitions. No new cap or carry stream is
selected: every variable below is a coefficient or prefix exit of Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal RootEightPhaseFiveArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseFiveSixteenPredecessor (b v k : Nat) : Prop :=
  (b=0 ∧ ((v=9 ∧ k=1) ∨ v=10 ∨ v=12 ∨ (v=13 ∧ k=0) ∨
    (v=14 ∧ k=1) ∨ (v=15 ∧ k=0) ∨ (v=16 ∧ k=1) ∨ v=17)) ∨
  (b=1 ∧ ((v=9 ∧ k=1) ∨ (v=10 ∧ k=1) ∨ (v=11 ∧ k=1) ∨
    v=12 ∨ (v=13 ∧ k=0) ∨ (v=15 ∧ k=0) ∨ v=16 ∨ v=17))

private abbrev PhaseEightFourthDomain (b v : Nat) : Prop :=
  (b=0 ∧ (v=0 ∨ v=2 ∨ v=3 ∨ v=5 ∨ v=11 ∨ v=12 ∨ v=14)) ∨
  (b=1 ∧ (v=4 ∨ v=5 ∨ v=8 ∨ v=9 ∨ v=13 ∨ v=14 ∨ v=17 ∨ v=18))

private theorem phase8_fourth_domain (b v k c d e : Nat)
    (h : PhaseEightSixteenPredecessor b v k c d e) :
    PhaseEightFourthDomain b v := by
  dsimp only [PhaseEightSixteenPredecessor,PhaseEightFourthDomain] at *
  omega

private theorem phase5_sixteen_predecessor_finite :
    ∀ (b : Fin 2) (v : Fin 19) (k l a : Fin 2),
      let u := (v.val+k.val)%10+(v.val+1)%10
      let w := 2*b.val+(u+l.val)/10+u%10
      (v.val+k.val)/10=1 → (w+a.val)/10=0 →
      PhaseEightFourthDomain b.val (2*w+a.val) →
      PhaseFiveSixteenPredecessor b.val v.val k.val := by
  intro b v k l a
  have hbCases : b.val=0 ∨ b.val=1 := by
    have hh := b.isLt
    omega
  have hvCases : v.val=0 ∨ v.val=1 ∨ v.val=2 ∨ v.val=3 ∨ v.val=4 ∨ v.val=5 ∨ v.val=6 ∨ v.val=7 ∨ v.val=8 ∨ v.val=9 ∨ v.val=10 ∨ v.val=11 ∨ v.val=12 ∨ v.val=13 ∨ v.val=14 ∨ v.val=15 ∨ v.val=16 ∨ v.val=17 ∨ v.val=18 := by
    have hh := v.isLt
    omega
  have hkCases : k.val=0 ∨ k.val=1 := by
    have hh := k.isLt
    omega
  have hlCases : l.val=0 ∨ l.val=1 := by
    have hh := l.isLt
    omega
  have haCases : a.val=0 ∨ a.val=1 := by
    have hh := a.isLt
    omega
  rcases hbCases with hb|hb <;>
  rcases hvCases with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv <;>
  rcases hkCases with hk|hk <;>
  rcases hlCases with hl|hl <;>
  rcases haCases with ha|ha <;>
  simp_all [PhaseEightFourthDomain,PhaseFiveSixteenPredecessor]

private theorem phase5_sixteen_predecessor_numeric
    (b v k l a u w v8 : Nat)
    (hb : b≤1) (hv : v≤18) (hk : k≤1) (hl : l≤1) (ha : a≤1)
    (hin : (v+k)/10=1)
    (hu : u=(v+k)%10+(v+1)%10)
    (hw : w=2*b+(u+l)/10+u%10)
    (hout : (w+a)/10=0) (hv8 : v8=2*w+a)
    (hdom : PhaseEightFourthDomain b v8) :
    PhaseFiveSixteenPredecessor b v k := by
  subst u
  subst w
  subst v8
  exact phase5_sixteen_predecessor_finite ⟨b,by omega⟩ ⟨v,by omega⟩
    ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨a,by omega⟩ hin hout hdom

theorem returning_left_root_eight_fifth_six_eighteen_phase5_predecessor
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[18,6,0,8,6,2]) :
    PhaseFiveSixteenPredecessor (fourthInlet Q 3)
      (tail3 (Q 5)) (fourthInlet Q 5) := by
  obtain ⟨_,_,_,_,_,_,_,_,hb,hw5,hz5,hx5⟩ :=
    returning_left_root_eight_fifth_six_eighteen_opening Q h P0 hroot
  change fourthInlet Q 3≤1 at hb
  change tail2 (Q 5)=9+fourthInlet Q 3 at hw5
  obtain ⟨hc5,hw6,ha7,_,_,_,_,_,_,_,_⟩ :=
    returning_left_root_eight_fifth_six_eighteen_late_ports Q h P0 hroot
  have hdom := phase8_fourth_domain _ _ _ _ _ _
    (returning_left_root_eight_fifth_six_eighteen_phase8_predecessor Q h P0 hroot)
  have hw : 6≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hwidth : ∀ t, t<228 → 5≤(Q t).length := by
    intro t ht
    rw [returning_left_constant_width 0 Q h t ht]
    omega
  have hp35 := prefix3_exit (Q 5) (by have := hwidth 5 (by decide); omega)
    (tableFrame 5).lowIn
  change thirdInlet Q 5=(tail3 (Q 5)+fourthInlet Q 5)/10 at hp35
  have hp45 := prefix4_exit (Q 5) (hwidth 5 (by decide)) (tableFrame 5).lowIn
  change fourthInlet Q 5=(tail4 (Q 5)+
    exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)/10 at hp45
  have h5 := returning_four_tail 0 Q h (by omega) 5 (by decide)
  change FourTailStep false false 10 (tail4 (Q 5)) (tail3 (Q 5))
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5))
    (exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)
    (tail3 (Q 6)) (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at h5
  rw [hw5,hz5,hx5] at h5
  dsimp only [FourTailStep] at h5
  have hv6 := h5.2.2.2.2
  change tail3 (Q 6)=(tail3 (Q 5)+
    (tail4 (Q 5)+exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)/10)%10+
    (tail3 (Q 5)+(9+fourthInlet Q 3+1)/10)%10 at hv6
  rw [←hp45] at hv6
  have hhigh : (9+fourthInlet Q 3+1)/10=1 := by omega
  rw [hhigh] at hv6
  have h5three := returning_three_tail 0 Q h (by omega) 5 (by decide)
  have hv5 := h5three.1
  have hk5 := h5three.2.1
  change tail3 (Q 5)≤18 at hv5
  change fourthInlet Q 5≤1 at hk5
  have hin5 : (tail3 (Q 5)+fourthInlet Q 5)/10=1 := by omega
  have hroot8 : Q 0=(P0++[18,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨_,_,_,_,_,_,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h (P0++[18,6,0]) hroot8
  have ht := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).2
  change PhaseFiveTuple (tail1 (Q 5)) (tail1 (Q 6)) (tail0 (Q 7))
    (secondOutlet Q 7) at ht
  rw [hz5] at ht
  have hv : tail1 (Q 6)=2 ∧ tail0 (Q 7)=4 ∧ secondOutlet Q 7=0 := by
    simpa [PhaseFiveTuple,Prod.mk.injEq] using ht
  have h6 := returning_three_tail 0 Q h (by omega) 6 (by decide)
  change ThreeTailStep true false 2 (tail3 (Q 6)) (tail2 (Q 6))
    (tail1 (Q 6)) (tail0 (Q 6)) (fourthInlet Q 6)
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7)) at h6
  have hx6 : tail0 (Q 6)=2 := by
    have ht5 := returning_left_two_tail 0 Q h (by omega) 5 (by decide)
    change TwoTailStep false false 10 (tail1 (Q 5)) (tail0 (Q 5))
      (tail2 (Q 5)) (thirdInlet Q 5) (tail1 (Q 6)) (tail0 (Q 6)) at ht5
    rw [hw5,hz5,hx5,hc5] at ht5
    dsimp only [TwoTailStep] at ht5
    rcases ht5 with ⟨_,_,_,_,_,_,_,_,hX6,_⟩
    have he := hX6 rfl
    change tail0 (Q 6)=(10+(10+(9+fourthInlet Q 3+1)/10)/10)%10+1 at he
    rw [hhigh] at he
    exact he
  rw [hw6,hv.1,hx6] at h6
  dsimp only [ThreeTailStep] at h6
  obtain ⟨hv6bound,hk6,_,hpair6,hw7⟩ := h6
  change tail2 (Q 7)=(2*fourthInlet Q 3+
    (tail3 (Q 6)+fourthInlet Q 6)/10)%10+
    (tail3 (Q 6)+(2*fourthInlet Q 3)/10)%10 at hw7
  have hq6 : (2*fourthInlet Q 3)/10=0 := Nat.div_eq_of_lt (by omega)
  have hc6 : (tail3 (Q 6)+fourthInlet Q 6)/10≤1 := by omega
  have hm6 : (2*fourthInlet Q 3+
      (tail3 (Q 6)+fourthInlet Q 6)/10)%10=
      2*fourthInlet Q 3+(tail3 (Q 6)+fourthInlet Q 6)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hq6,Nat.add_zero,hm6] at hw7
  dsimp only [TwoTailStep] at hpair6
  have hz7 := hpair6.2.2.2.2.2.2.2.2.2
  change tail1 (Q 7)=(2+(2*fourthInlet Q 3+
    (tail3 (Q 6)+fourthInlet Q 6)/10)/10)%10+(2*fourthInlet Q 3)%10 at hz7
  have hz7exact : tail1 (Q 7)=2+2*fourthInlet Q 3 := by omega
  have hp37 := prefix3_exit (Q 7) (by have := hwidth 7 (by decide); omega)
    (tableFrame 7).lowIn
  change thirdInlet Q 7=(tail3 (Q 7)+fourthInlet Q 7)/10 at hp37
  have hp47 := prefix4_exit (Q 7) (hwidth 7 (by decide)) (tableFrame 7).lowIn
  change fourthInlet Q 7=(tail4 (Q 7)+
    exitCarry (prefix5 (Q 7)) (tableFrame 7).lowIn)/10 at hp47
  have h7 := returning_four_tail 0 Q h (by omega) 7 (by decide)
  change FourTailStep false true 4 (tail4 (Q 7)) (tail3 (Q 7))
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7))
    (exitCarry (prefix5 (Q 7)) (tableFrame 7).lowIn)
    (tail3 (Q 8)) (tail2 (Q 8)) (tail1 (Q 8)) (tail0 (Q 8)) at h7
  rw [hz7exact,hv.2.1] at h7
  dsimp only [FourTailStep] at h7
  have hv8 := h7.2.2.2.2
  change tail3 (Q 8)=(tail2 (Q 7)+(tail3 (Q 7)+
    (tail4 (Q 7)+exitCarry (prefix5 (Q 7)) (tableFrame 7).lowIn)/10)/10)%10+
    (tail2 (Q 7)+(2+2*fourthInlet Q 3)/10)%10 at hv8
  rw [←hp47,←hp37] at hv8
  have hq7 : (2+2*fourthInlet Q 3)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [hq7,Nat.add_zero] at hv8
  have hk7 := (phase7_values Q h (by omega) (by omega)).inlet_bound
  change (tail2 (Q 7)+thirdInlet Q 7)/10=0 at ha7
  have hv8exact : tail3 (Q 8)=2*tail2 (Q 7)+thirdInlet Q 7 := by omega
  exact phase5_sixteen_predecessor_numeric (fourthInlet Q 3) (tail3 (Q 5))
    (fourthInlet Q 5) (fourthInlet Q 6) (thirdInlet Q 7)
    (tail3 (Q 6)) (tail2 (Q 7)) (tail3 (Q 8))
    hb hv5 hk5 hk6 hk7 hin5 hv6 hw7 ha7 hv8exact hdom

theorem checked_left_root_eight_fifth_six_eighteen_phase5_predecessor
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[18,6,0,8,6,2]) :
    PhaseFiveSixteenPredecessor (fourthInlet (rowFn rows) 3)
      (tail3 (rowFn rows 5)) (fourthInlet (rowFn rows) 5) :=
  returning_left_root_eight_fifth_six_eighteen_phase5_predecessor (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_phase5_predecessor
#print axioms checked_left_root_eight_fifth_six_eighteen_phase5_predecessor
end UniformCapLeftTailDynamics
