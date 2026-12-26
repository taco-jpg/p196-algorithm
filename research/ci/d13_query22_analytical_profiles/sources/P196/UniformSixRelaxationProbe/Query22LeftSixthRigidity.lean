import P196.UniformSixRelaxationProbe.Query22LeftCarryOrder
import P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile

/-! Necessary left-sixth rigidity on the SAME observed Query22 arrays.
The actual bit q = L(4,4) is retained. The result fixes L(4,5), not q.
Only the old24 Rules, observed Values/Inlets, and the imported lower profiles
are used. There is no additional low-depth law, period, or realization claim.
This source is uncompiled; all source-only imports require actual acceptance
before any future native cohort can use them as accepted dependencies. -/

namespace UniformSixRelaxationProbe.Query22LeftSixthRigidity

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

open Query22TwoLapTwentyFourRules

private theorem fourth_row_sixth
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a45 : A 4 5 = 2 + 9 * L 4 4)
    (a55 : A 5 5 = 7) (l46 : L 4 6 = 0) :
    A 4 6 = 5 + 9 * L 4 5 := by
  have b44 := r.bounds 4 (by decide) 4
  have b45 := r.bounds 4 (by decide) 5
  have b46 := r.bounds 4 (by decide) 6
  have high45 : H 4 5 = (A 4 5 + H 4 4) / 10 :=
    r.high 4 (by decide) 5 (by decide) (by decide)
  have low45 : L 4 5 = (A 4 6 + L 4 6) / 10 :=
    r.low 4 (by decide) 5 (by decide) (by decide)
  have even45 : A 5 5 =
      (A 4 5 + L 4 5) % 10 + (A 4 6 + H 4 5) % 10 :=
    r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
  have qbit : L 4 4 = 0 ∨ L 4 4 = 1 := by omega
  have bbit : L 4 5 = 0 ∨ L 4 5 = 1 := by omega
  rcases qbit with qbit | qbit
  all_goals
    rcases bbit with bbit | bbit
    all_goals omega

private theorem third_row_from_left_bit
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a35 : A 3 5 = 11 + 4 * L 4 4)
    (l35 : L 3 5 = L 4 4)
    (a46 : A 4 6 = 5 + 9 * L 4 5)
    (a47 : A 4 7 = 2) :
    A 3 6 = 2 + 10 * L 4 4 + 4 * L 4 5 ∧
    L 3 6 = L 4 5 ∧ H 3 6 = L 4 4 ∧
    A 3 7 = 1 - L 4 4 + 10 * L 4 5 ∧
    L 3 7 = L 4 4 := by
  have b44 := r.bounds 4 (by decide) 4
  have b45 := r.bounds 4 (by decide) 5
  have b34 := r.bounds 3 (by decide) 4
  have b36 := r.bounds 3 (by decide) 6
  have b37 := r.bounds 3 (by decide) 7
  have high35 : H 3 5 = (A 3 5 + H 3 4) / 10 :=
    r.high 3 (by decide) 5 (by decide) (by decide)
  have high36 : H 3 6 = (A 3 6 + H 3 5) / 10 :=
    r.high 3 (by decide) 6 (by decide) (by decide)
  have low35 : L 3 5 = (A 3 6 + L 3 6) / 10 :=
    r.low 3 (by decide) 5 (by decide) (by decide)
  have odd36 : A 4 6 =
      (A 3 6 + L 3 6) % 10 + (A 3 6 + H 3 5) % 10 :=
    r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
  have low36 : L 3 6 = (A 3 7 + L 3 7) / 10 :=
    r.low 3 (by decide) 6 (by decide) (by decide)
  have odd37 : A 4 7 =
      (A 3 7 + L 3 7) % 10 + (A 3 7 + H 3 6) % 10 :=
    r.odd 3 (by decide) (by decide) 7 (by decide) (by decide)
  have qbit : L 4 4 = 0 ∨ L 4 4 = 1 := by omega
  have bbit : L 4 5 = 0 ∨ L 4 5 = 1 := by omega
  rcases qbit with qbit | qbit
  all_goals
    rcases bbit with bbit | bbit
    all_goals
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem zero_q_zero_b_impossible
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a25 : A 2 5 = 6) (a35 : A 3 5 = 11)
    (a36 : A 3 6 = 2) : False := by
  have b24 := r.bounds 2 (by decide) 4
  have b25 := r.bounds 2 (by decide) 5
  have b26 := r.bounds 2 (by decide) 6
  have high25 : H 2 5 = (A 2 5 + H 2 4) / 10 :=
    r.high 2 (by decide) 5 (by decide) (by decide)
  have low25 : L 2 5 = (A 2 6 + L 2 6) / 10 :=
    r.low 2 (by decide) 5 (by decide) (by decide)
  have even25 : A 3 5 =
      (A 2 5 + L 2 5) % 10 + (A 2 6 + H 2 5) % 10 :=
    r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
  have even26 : A 3 6 =
      (A 2 6 + L 2 6) % 10 + (A 2 7 + H 2 6) % 10 :=
    r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
  have h25 : H 2 5 = 0 := by omega
  have ebit : L 2 5 = 0 ∨ L 2 5 = 1 := by omega
  have a26 : A 2 6 = 5 + 9 * L 2 5 := by
    rcases ebit with ebit | ebit <;> omega
  have first : 4 ≤ (A 2 6 + L 2 6) % 10 := by
    rcases ebit with ebit | ebit <;> omega
  omega

private theorem second_row_when_q_one
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a15 : A 1 5 = 2 + 5 * L 2 4)
    (l15 : L 1 5 + L 2 4 = 1)
    (a25 : A 2 5 = 6 + 9 * L 2 4)
    (a35 : A 3 5 = 15) :
    A 2 6 = 9 + 9 * L 2 4 ∧
    L 2 5 = L 2 4 ∧ H 2 6 = L 2 4 ∧
    L 2 6 ≤ L 2 4 := by
  have b14 := r.bounds 1 (by decide) 4
  have b16 := r.bounds 1 (by decide) 6
  have b24 := r.bounds 2 (by decide) 4
  have b25 := r.bounds 2 (by decide) 5
  have b26 := r.bounds 2 (by decide) 6
  have high15 : H 1 5 = (A 1 5 + H 1 4) / 10 :=
    r.high 1 (by decide) 5 (by decide) (by decide)
  have low15 : L 1 5 = (A 1 6 + L 1 6) / 10 :=
    r.low 1 (by decide) 5 (by decide) (by decide)
  have odd16 : A 2 6 =
      (A 1 6 + L 1 6) % 10 + (A 1 6 + H 1 5) % 10 :=
    r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
  have high25 : H 2 5 = (A 2 5 + H 2 4) / 10 :=
    r.high 2 (by decide) 5 (by decide) (by decide)
  have low25 : L 2 5 = (A 2 6 + L 2 6) / 10 :=
    r.low 2 (by decide) 5 (by decide) (by decide)
  have even25 : A 3 5 =
      (A 2 5 + L 2 5) % 10 + (A 2 6 + H 2 5) % 10 :=
    r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
  have high26 : H 2 6 = (A 2 6 + H 2 5) / 10 :=
    r.high 2 (by decide) 6 (by decide) (by decide)
  have pbit : L 2 4 = 0 ∨ L 2 4 = 1 := by omega
  have h15 : H 1 5 = 0 := by omega
  rcases pbit with pbit | pbit
  · have h25 : H 2 5 = 0 := by omega
    have a26bound : A 2 6 ≤ 17 := by omega
    have e0 : L 2 5 = 0 := by omega
    have a26 : A 2 6 = 9 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have h25 : H 2 5 = 1 := by omega
    have e1 : L 2 5 = 1 := by omega
    have a26 : A 2 6 = 18 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem one_q_zero_b_impossible
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a26 : A 2 6 = 9 + 9 * L 2 4)
    (h26 : H 2 6 = L 2 4)
    (f_le_p : L 2 6 ≤ L 2 4)
    (a36 : A 3 6 = 12) (a37 : A 3 7 = 0) : False := by
  have b24 := r.bounds 2 (by decide) 4
  have b26 := r.bounds 2 (by decide) 6
  have b27 := r.bounds 2 (by decide) 7
  have low26 : L 2 6 = (A 2 7 + L 2 7) / 10 :=
    r.low 2 (by decide) 6 (by decide) (by decide)
  have even26 : A 3 6 =
      (A 2 6 + L 2 6) % 10 + (A 2 7 + H 2 6) % 10 :=
    r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
  have even27 : A 3 7 =
      (A 2 7 + L 2 7) % 10 + (A 2 8 + H 2 7) % 10 :=
    r.even 2 (by decide) (by decide) 7 (by decide) (by decide)
  have pbit : L 2 4 = 0 ∨ L 2 4 = 1 := by omega
  have fbit : L 2 6 = 0 ∨ L 2 6 = 1 := by omega
  have a27 : A 2 7 = 3 + 9 * L 2 6 := by
    rcases pbit with pbit | pbit
    all_goals
      rcases fbit with fbit | fbit
      all_goals omega
  have first : 2 ≤ (A 2 7 + L 2 7) % 10 := by
    rcases fbit with fbit | fbit <;> omega
  omega

/-- The left sixth-depth bit and six exact consequences, retaining actual q. -/
theorem left_sixth_rigidity
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Query22TwoLapFiniteModel.Values A)
    (inlets : Query22TwoLapFiniteModel.Inlets L) :
    L 4 5 = 1 ∧ A 4 6 = 14 ∧
    A 3 6 = 6 + 10 * L 4 4 ∧ L 3 6 = 1 ∧ H 3 6 = L 4 4 ∧
    A 3 7 = 11 - L 4 4 ∧ L 3 7 = L 4 4 := by
  obtain ⟨evenProfile, oddProfile⟩ :=
    Query22FifthDepthProfile.fifth_depth_profile A L H r values inlets
  rcases evenProfile with ⟨_, a25, a45, _⟩
  rcases oddProfile with ⟨o1, o3, o5, _⟩
  obtain ⟨carryBits, _, _, _⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity A L H r values inlets
  have l64 : L 6 4 = 1 := carryBits.1
  have a55 : A 5 5 = 7 := by
    have := o5.1
    omega
  obtain ⟨seventh, seventhInlets, _⟩ :=
    Query22SeventhEighthProfile.seventh_eighth_profile A L H r values inlets
  have a47 : A 4 7 = 2 := seventh.1
  have l46 : L 4 6 = 0 := seventhInlets.1
  have p_le_q : L 2 4 ≤ L 4 4 :=
    (Query22LeftCarryOrder.left_carries_ordered A L H r values inlets).1
  have a46 := fourth_row_sixth A L H r a45 a55 l46
  obtain ⟨a36, l36, h36, a37, l37⟩ :=
    third_row_from_left_bit A L H r o3.1 o3.2 a46 a47
  have qbound : L 4 4 ≤ 1 := (r.bounds 4 (by decide) 4).2.1
  have bbound : L 4 5 ≤ 1 := (r.bounds 4 (by decide) 5).2.1
  have b1 : L 4 5 = 1 := by
    by_cases b0 : L 4 5 = 0
    · exfalso
      have qbit : L 4 4 = 0 ∨ L 4 4 = 1 := by omega
      rcases qbit with q0 | q1
      · have p0 : L 2 4 = 0 := by omega
        exact zero_q_zero_b_impossible A L H r
          (by omega) (by have := o3.1; omega) (by omega)
      · obtain ⟨a26, _, h26, f_le_p⟩ :=
          second_row_when_q_one A L H r o1.1 o1.2 a25
            (by have := o3.1; omega)
        exact one_q_zero_b_impossible A L H r a26 h26 f_le_p
          (by omega) (by omega)
    · omega
  refine ⟨b1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Projection of the rigidity theorem; no choice of the retained q bit. -/
theorem left_sixth_carry_one
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Query22TwoLapFiniteModel.Values A)
    (inlets : Query22TwoLapFiniteModel.Inlets L) :
    L 4 5 = 1 :=
  (left_sixth_rigidity A L H r values inlets).1

end UniformSixRelaxationProbe.Query22LeftSixthRigidity

#print axioms UniformSixRelaxationProbe.Query22LeftSixthRigidity.left_sixth_rigidity
#print axioms UniformSixRelaxationProbe.Query22LeftSixthRigidity.left_sixth_carry_one
