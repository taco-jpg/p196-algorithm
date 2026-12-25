import P196.UniformSixRelaxationProbe.SeventeenTwelveLowOneProductCycle
import P196.UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenTwelveTurn

/-! The returned Query16 literal contains the excluded twelve-row word at
offset8. Only the SAME actual W column and eleven actual source inlets are
read. The last inlet is free. No physical period or hidden-witness
identification is inferred from the abstract period18 literal. -/
namespace UniformSixRelaxationProbe.SeventeenTwelveLowOnePhysicalExclusion
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts (normalizeCoefficient normalizeInlet)
namespace C
abbrev cycle := SeventeenTwelveLowOneProductCycle.cycle
abbrev low := SeventeenTwelveLowOneProductCycle.recordedInlet
end C

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem literal_values :
    (C.cycle 8).w=17 ∧
    (C.cycle 9).w=16 ∧
    (C.cycle 10).w=14 ∧
    (C.cycle 11).w=9 ∧
    (C.cycle 12).w=0 ∧
    (C.cycle 13).w=0 ∧
    (C.cycle 14).w=0 ∧
    (C.cycle 15).w=7 ∧
    (C.cycle 16).w=15 ∧
    (C.cycle 17).w=5 ∧
    (C.cycle 18).w=11 ∧
    (C.cycle 19).w=2 := by
  decide +kernel

private theorem literal_inlets :
    C.low 8=1 ∧
    C.low 9=1 ∧
    C.low 10=0 ∧
    C.low 11=1 ∧
    C.low 12=0 ∧
    C.low 13=0 ∧
    C.low 14=0 ∧
    C.low 15=1 ∧
    C.low 16=0 ∧
    C.low 17=1 ∧
    C.low 18=0 := by
  decide +kernel

/-- This literal's even-start placement cannot be the actual normalized
column history with the required origin room through offset19. -/
theorem fields_no_normalized_literal_window {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K : Nat)
    (ht : s+19≤T) (hK : K+3<M) (heven : s%2=0)
    (ho : ∀ u, s+8≤u → u≤s+19 → origin u+6≤K)
    (hW : ∀ j, 8≤j → j≤19 →
      normalizeCoefficient rotation (Fields.column E (s+j) K)=(C.cycle j).w)
    (hL : ∀ j, 8≤j → j≤18 →
      normalizeInlet rotation (Fields.inlet E (s+j) K)=C.low j) : False := by
  rcases literal_values with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11⟩
  rcases literal_inlets with ⟨l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩
  have room : ∀ u, s+8≤u → u≤s+8+11 → origin u+7≤K+1 := by
    intro u hu hv
    have hs := ho u hu (by omega)
    omega
  apply EvenSeventeenSixteenFourteenTwelveTurn.fields_normalized_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    E h rotation (s+8) (K+1) (by omega) (by omega) (by omega) room
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 8 (by decide) (by decide)).trans v0
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 9 (by decide) (by decide)).trans v1
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 10 (by decide) (by decide)).trans v2
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 11 (by decide) (by decide)).trans v3
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 12 (by decide) (by decide)).trans v4
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 13 (by decide) (by decide)).trans v5
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 14 (by decide) (by decide)).trans v6
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 15 (by decide) (by decide)).trans v7
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 16 (by decide) (by decide)).trans v8
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 17 (by decide) (by decide)).trans v9
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 18 (by decide) (by decide)).trans v10
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hW 19 (by decide) (by decide)).trans v11
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 8 (by decide) (by decide)).trans l0
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 9 (by decide) (by decide)).trans l1
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 10 (by decide) (by decide)).trans l2
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 11 (by decide) (by decide)).trans l3
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 12 (by decide) (by decide)).trans l4
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 13 (by decide) (by decide)).trans l5
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 14 (by decide) (by decide)).trans l6
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 15 (by decide) (by decide)).trans l7
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 16 (by decide) (by decide)).trans l8
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 17 (by decide) (by decide)).trans l9
  · simpa only [Nat.add_sub_cancel,Nat.add_assoc] using
      (hL 18 (by decide) (by decide)).trans l10

/-- Original First228 specialization, retaining the actual W and source inlets. -/
theorem first228_no_normalized_literal_window
    (Q : Nat → List Nat) (h : First228 Q) (rotation s K : Nat)
    (hK : K+3<(Q 0).length) (heven : s%2=0)
    (ho : ∀ u, s+8≤u → u≤s+19 → origin u+6≤K)
    (hW : ∀ j, 8≤j → j≤19 →
      normalizeCoefficient rotation (Fields.column (edge228 Q) (s+j) K)=(C.cycle j).w)
    (hL : ∀ j, 8≤j → j≤18 →
      normalizeInlet rotation (Fields.inlet (edge228 Q) (s+j) K)=C.low j) : False := by
  exact fields_no_normalized_literal_window (edge228 Q)
    (First228Fields.first228_column_laws Q h (s+19)) rotation s K
    (Nat.le_refl _) hK heven ho hW hL

/-- Raw actual fields are the rotation0 specialization. -/
theorem fields_no_literal_window {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K : Nat)
    (ht : s+19≤T) (hK : K+3<M) (heven : s%2=0)
    (ho : ∀ u, s+8≤u → u≤s+19 → origin u+6≤K)
    (hW : ∀ j, 8≤j → j≤19 → Fields.column E (s+j) K=(C.cycle j).w)
    (hL : ∀ j, 8≤j → j≤18 → Fields.inlet E (s+j) K=C.low j) : False := by
  exact fields_no_normalized_literal_window E h 0 s K ht hK heven ho hW hL

theorem first228_no_literal_window
    (Q : Nat → List Nat) (h : First228 Q) (s K : Nat)
    (hK : K+3<(Q 0).length) (heven : s%2=0)
    (ho : ∀ u, s+8≤u → u≤s+19 → origin u+6≤K)
    (hW : ∀ j, 8≤j → j≤19 → Fields.column (edge228 Q) (s+j) K=(C.cycle j).w)
    (hL : ∀ j, 8≤j → j≤18 → Fields.inlet (edge228 Q) (s+j) K=C.low j) : False := by
  exact first228_no_normalized_literal_window Q h 0 s K hK heven ho hW hL

#print axioms fields_no_normalized_literal_window
#print axioms first228_no_normalized_literal_window
#print axioms fields_no_literal_window
#print axioms first228_no_literal_window
end UniformSixRelaxationProbe.SeventeenTwelveLowOnePhysicalExclusion
