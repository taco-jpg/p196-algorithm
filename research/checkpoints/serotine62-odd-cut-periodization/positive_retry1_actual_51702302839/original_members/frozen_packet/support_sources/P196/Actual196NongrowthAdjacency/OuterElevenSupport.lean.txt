import P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix

/-!
Same complete-word binding for the conditional outer-eleven branch.

Status: EXCLUDED SOURCE DRAFT; not compiled, replayed, or imported-audited.
The only imported source is the accepted IncomingPredecessorPrefix module.
No scalar support classification, orbit exclusion, or P196 verdict is asserted.

U, T U L, R U L, Q U L are the literal successive coefficient rows.
The three supplied terminal zero carries preserve the same physical width.
The conclusions retain the actual low carries 和 reflected high carries.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenSupport

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def T (U : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns U L

def R (U : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (T U L) L

def Q (U : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (R U L) L

/-- Exact outer coefficients 和 physical carries in the same three
nongrowth steps ending at an outer-eleven coefficient row. -/
theorem outer_chain (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11) :
    U 0 = 1 ∧ T U L 0 = 2 ∧ R U L 0 = 5 ∧
    carry U 1 = 0 ∧ carry (T U L) 1 = 0 ∧ carry (R U L) 1 = 0 ∧
    carry U (L - 1) = 0 ∧
    carry (T U L) (L - 1) = 1 ∧
    carry (R U L) (L - 1) = 1 := by
  have hpos : 0 < L := by omega
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT

  have hRzero : carry (R U L) 0 = 0 := rfl
  have hRback := carry_bounded (R U L) L hR.2.2.1 (L - 1) (by omega)
  have hRtop :=
    (folded_carry_transition (R U L) L 0 hpos hR.2.2.2.1).2
  simp only [Nat.sub_zero, hcR] at hRtop
  have hRlow : carry (R U L) 1 = 0 := by
    change (R U L 0 + 0) / 10 = 0
    omega
  have hRemit := next_column_no_overflow (R U L) L 0
    hpos hR.2.2.2.1 hcR
  simp only [Nat.zero_add, Nat.sub_zero, hRzero, hcR, hRlow,
    Nat.add_zero, Nat.mul_zero] at hRemit
  change nextColumns (R U L) L 0 = 11 at hQ
  rw [hQ] at hRemit
  have hRhead : R U L 0 = 5 ∧ carry (R U L) (L - 1) = 1 := by
    omega

  have hTzero : carry (T U L) 0 = 0 := rfl
  have hTback := carry_bounded (T U L) L hT.2.2.1 (L - 1) (by omega)
  have hTtop :=
    (folded_carry_transition (T U L) L 0 hpos hT.2.2.2.1).2
  simp only [Nat.sub_zero, hcT] at hTtop
  have hTlow : carry (T U L) 1 = 0 := by
    change (T U L 0 + 0) / 10 = 0
    omega
  have hTemit := next_column_no_overflow (T U L) L 0
    hpos hT.2.2.2.1 hcT
  simp only [Nat.zero_add, Nat.sub_zero, hTzero, hcT, hTlow,
    Nat.add_zero, Nat.mul_zero] at hTemit
  have hRout : nextColumns (T U L) L 0 = 5 := hRhead.1
  rw [hRout] at hTemit
  have hThead : T U L 0 = 2 ∧ carry (T U L) (L - 1) = 1 := by
    omega

  have hTout : nextColumns U L 0 = 2 * 1 := hThead.1
  have hUhead := DecimalPrefixObstruction.even_no_overflow_inverse
    U L 0 1 hU hpos hcU rfl
    (by simpa only [Nat.sub_zero] using hcU) hTout
  have hUdata : U 0 = 1 ∧ carry U 1 = 0 ∧ carry U (L - 1) = 0 := by
    simpa only [Nat.zero_add, Nat.sub_zero] using hUhead
  exact ⟨hUdata.1, hThead.1, hRhead.1,
    hUdata.2.1, hTlow, hRlow, hUdata.2.2, hThead.2, hRhead.2⟩

/-- Literal second-column data for a=U1, b=T1, c=R1, z=Q1.
The parameters h,k,j of the separate scalar classification are exactly
carry U (L-2), carry T (L-2), carry R (L-2), respectively. -/
theorem second_column_data (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11) :
    U 1 ≤ 18 ∧ T U L 1 ≤ 18 ∧ R U L 1 ≤ 18 ∧
    carry U (L - 2) ≤ 1 ∧
    carry (T U L) (L - 2) ≤ 1 ∧
    carry (R U L) (L - 2) ≤ 1 ∧
    (U 1 + carry U (L - 2)) / 10 = 0 ∧
    T U L 1 = U 1 % 10 + (U 1 + carry U (L - 2)) % 10 ∧
    (T U L 1 + carry (T U L) (L - 2)) / 10 = 1 ∧
    R U L 1 = T U L 1 % 10 +
      (T U L 1 + carry (T U L) (L - 2)) % 10 ∧
    (R U L 1 + carry (R U L) (L - 2)) / 10 = 1 ∧
    Q U L 1 = R U L 1 % 10 +
      (R U L 1 + carry (R U L) (L - 2)) % 10 := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow, hTlow, hRlow, hUback, hTback, hRback⟩ :=
    outer_chain U L hU hL hcU hcT hcR hQ
  have hi : 1 < L := by omega
  have hindex : L - 1 - 1 = L - 2 := by omega

  have hUtransition := (folded_carry_transition U L 1 hi hU.2.2.2.1).2
  have hTtransition :=
    (folded_carry_transition (T U L) L 1 hi hT.2.2.2.1).2
  have hRtransition :=
    (folded_carry_transition (R U L) L 1 hi hR.2.2.2.1).2
  rw [hindex, hUback] at hUtransition
  rw [hindex, hTback] at hTtransition
  rw [hindex, hRback] at hRtransition

  have hUemit := folded_emission_no_overflow U L 1 hi hU.2.2.2.1 hcU
  have hTemit := folded_emission_no_overflow (T U L) L 1 hi hT.2.2.2.1 hcT
  have hRemit := folded_emission_no_overflow (R U L) L 1 hi hR.2.2.2.1 hcR
  simp only [hindex, hUlow, Nat.add_zero] at hUemit
  simp only [hindex, hTlow, Nat.add_zero] at hTemit
  simp only [hindex, hRlow, Nat.add_zero] at hRemit

  exact ⟨hU.2.2.1 1 hi, hT.2.2.1 1 hi, hR.2.2.1 1 hi,
    carry_bounded U L hU.2.2.1 (L - 2) (by omega),
    carry_bounded (T U L) L hT.2.2.1 (L - 2) (by omega),
    carry_bounded (R U L) L hR.2.2.1 (L - 2) (by omega),
    hUtransition.symm, hUemit, hTtransition.symm, hTemit,
    hRtransition.symm, hRemit⟩

/-- Literal third-column data. At width three the reflected interior
position is zero; the SAME actual carries retain that overlap automatically.
No independently selected carry or assumption of a larger width is used. -/
theorem third_column_data (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11) :
    U 2 ≤ 18 ∧ T U L 2 ≤ 18 ∧ R U L 2 ≤ 18 ∧
    carry U (L - 3) ≤ 1 ∧
    carry (T U L) (L - 3) ≤ 1 ∧
    carry (R U L) (L - 3) ≤ 1 ∧
    carry U (L - 2) = (U 2 + carry U (L - 3)) / 10 ∧
    T U L 2 = (U 2 + U 1 / 10) % 10 +
      (U 2 + carry U (L - 3)) % 10 ∧
    carry (T U L) (L - 2) =
      (T U L 2 + carry (T U L) (L - 3)) / 10 ∧
    R U L 2 = (T U L 2 + T U L 1 / 10) % 10 +
      (T U L 2 + carry (T U L) (L - 3)) % 10 ∧
    carry (R U L) (L - 2) =
      (R U L 2 + carry (R U L) (L - 3)) / 10 ∧
    Q U L 2 = (R U L 2 + R U L 1 / 10) % 10 +
      (R U L 2 + carry (R U L) (L - 3)) % 10 := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  obtain ⟨_, _, _, hUlow, hTlow, hRlow, _, _, _⟩ :=
    outer_chain U L hU hL hcU hcT hcR hQ
  have hUlow2 : carry U 2 = U 1 / 10 := by
    change (U 1 + carry U 1) / 10 = U 1 / 10
    rw [hUlow, Nat.add_zero]
  have hTlow2 : carry (T U L) 2 = T U L 1 / 10 := by
    change (T U L 1 + carry (T U L) 1) / 10 = T U L 1 / 10
    rw [hTlow, Nat.add_zero]
  have hRlow2 : carry (R U L) 2 = R U L 1 / 10 := by
    change (R U L 1 + carry (R U L) 1) / 10 = R U L 1 / 10
    rw [hRlow, Nat.add_zero]
  have hi : 2 < L := by omega
  have hindex : L - 1 - 2 = L - 3 := by omega

  have hUtransition := (folded_carry_transition U L 2 hi hU.2.2.2.1).2
  have hTtransition :=
    (folded_carry_transition (T U L) L 2 hi hT.2.2.2.1).2
  have hRtransition :=
    (folded_carry_transition (R U L) L 2 hi hR.2.2.2.1).2
  rw [hindex] at hUtransition hTtransition hRtransition

  have hUemit := folded_emission_no_overflow U L 2 hi hU.2.2.2.1 hcU
  have hTemit := folded_emission_no_overflow (T U L) L 2 hi hT.2.2.2.1 hcT
  have hRemit := folded_emission_no_overflow (R U L) L 2 hi hR.2.2.2.1 hcR
  simp only [hindex, hUlow2] at hUemit
  simp only [hindex, hTlow2] at hTemit
  simp only [hindex, hRlow2] at hRemit

  exact ⟨hU.2.2.1 2 hi, hT.2.2.1 2 hi, hR.2.2.1 2 hi,
    carry_bounded U L hU.2.2.1 (L - 3) (by omega),
    carry_bounded (T U L) L hT.2.2.1 (L - 3) (by omega),
    carry_bounded (R U L) L hR.2.2.1 (L - 3) (by omega),
    hUtransition, hUemit, hTtransition, hTemit, hRtransition, hRemit⟩

/-- Fourth-column helper for the concrete second-value-fourteen consumer.
U1=9, U2=7 和 both actual reflected zero carries remain explicit premises.
The same physical column3 equations force U3<=4 at every width>=4. -/
theorem fourteen_fourth_small (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hUone : U 1 = 9) (hUtwo : U 2 = 7)
    (hUhigh : carry U (L - 3) = 0)
    (hThigh : carry (T U L) (L - 3) = 0) :
    U 3 ≤ 4 := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  obtain ⟨_, _, _, hUlow1, _, _, _, _, _⟩ :=
    outer_chain U L hU (by omega) hcU hcT hcR hQ
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    omega
  have hUlow3 : carry U 3 = 0 := by
    change (U 2 + carry U 2) / 10 = 0
    omega
  have hi : 3 < L := by omega
  have hindex : L - 1 - 3 = L - 4 := by omega
  have hUtransition := (folded_carry_transition U L 3 hi hU.2.2.2.1).2
  have hTtransition :=
    (folded_carry_transition (T U L) L 3 hi hT.2.2.2.1).2
  rw [hindex, hUhigh] at hUtransition
  rw [hindex, hThigh] at hTtransition
  have hUemit := folded_emission_no_overflow U L 3 hi hU.2.2.2.1 hcU
  simp only [hindex, hUlow3, Nat.add_zero] at hUemit
  change T U L 3 = U 3 % 10 + (U 3 + carry U (L - 4)) % 10 at hUemit
  omega

#print axioms outer_chain
#print axioms second_column_data
#print axioms third_column_data
#print axioms fourteen_fourth_small

end P196.Actual196NongrowthAdjacency.OuterElevenSupport
