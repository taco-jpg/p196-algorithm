import P196.Prefix10176.FurtherGrowthBound

/-!
SOURCE_ONLY_UNCOMPILED. The SAME C -> D -> E -> F -> Q history has widths
W,W,W,W+1,W+1, clock0010, and prefixes31016,7114,1439,5813,10176.
The forward-product condition Q(3) in {8,9,17,18} is an explicit premise;
its producer is not reproved. The accepted sixteen-bound is used directly.
All carry terms belong to their displayed actual rows. Only W>=4 is
assumed, including possible reflected overlap. The conclusions are
necessary correlations, without a realizability or all-time196 claim.
-/

namespace P196.Prefix10176.FourthChain7114

open DecimalDigits FoldedDecimal Lychrel196
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem classify_7114_fourth_scalars
    (x y z u v a b c d : Nat)
    (hxLo : 16 ≤ x) (hxHi : x ≤ 18)
    (_hyHi : y ≤ 18) (_hzHi : z ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hy : y = (x + 1) % 10 + (x + a) % 10)
    (hdy : 1 = (y + b) / 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10)
    (hez : 1 = (z + c) / 10)
    (hu : u = z % 10)
    (hfu : 0 = (u + d) / 10)
    (hv : v = (u + 1) % 10 + (u + d) % 10)
    (hvTarget : v = 8 ∨ v = 9 ∨ v = 17 ∨ v = 18) :
    a = 1 ∧
      ((x = 16 ∧ y = 14 ∧ z = 9 ∧ u = 9 ∧ v = 9 ∧
          b = 0 ∧ c = 1 ∧ d = 0) ∨
        (x = 17 ∧ y = 16 ∧ z = 13 ∧ u = 3 ∧ v = 8 ∧
          b = 0 ∧ d = 1) ∨
        (x = 17 ∧ y = 16 ∧ z = 14 ∧ u = 4 ∧ v = 9 ∧
          b = 1 ∧ d = 0) ∨
        (x = 18 ∧ y = 18 ∧ z = 18 ∧ u = 8 ∧ b = 1 ∧
          ((v = 17 ∧ d = 0) ∨ (v = 18 ∧ d = 1)))) := by
  have ha_one : a = 1 := by
    have ha_cases : a = 0 ∨ a = 1 := by omega
    rcases ha_cases with ha_zero | ha_one
    · exfalso
      have hx_cases : x = 16 ∨ x = 17 ∨ x = 18 := by omega
      rcases hx_cases with hx16 | hx17 | hx18 <;> omega
    · exact ha_one
  refine ⟨ha_one, ?_⟩
  have hx_cases : x = 16 ∨ x = 17 ∨ x = 18 := by omega
  rcases hx_cases with hx16 | hx17 | hx18
  · left
    have hy14 : y = 14 := by omega
    have hb0 : b = 0 := by omega
    have hz9 : z = 9 := by omega
    have hu9 : u = 9 := by omega
    have hc1 : c = 1 := by omega
    have hd0 : d = 0 := by omega
    have hv9 : v = 9 := by omega
    exact ⟨hx16, hy14, hz9, hu9, hv9, hb0, hc1, hd0⟩
  · have hy16 : y = 16 := by omega
    have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases hb_cases with hb0 | hb1
    · right
      left
      have hz13 : z = 13 := by omega
      have hu3 : u = 3 := by omega
      have hd1 : d = 1 := by omega
      have hv8 : v = 8 := by omega
      exact ⟨hx17, hy16, hz13, hu3, hv8, hb0, hd1⟩
    · right
      right
      left
      have hz14 : z = 14 := by omega
      have hu4 : u = 4 := by omega
      have hd0 : d = 0 := by omega
      have hv9 : v = 9 := by omega
      exact ⟨hx17, hy16, hz14, hu4, hv9, hb1, hd0⟩
  · right
    right
    right
    have hy18 : y = 18 := by omega
    have hb1 : b = 1 := by omega
    have hz18 : z = 18 := by omega
    have hu8 : u = 8 := by omega
    refine ⟨hx18, hy18, hz18, hu8, hb1, ?_⟩
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with hd0 | hd1
    · exact Or.inl ⟨by omega, hd0⟩
    · exact Or.inr ⟨by omega, hd1⟩

private structure PhysicalFourthFacts (C D E F Q : Nat → Nat) (W : Nat) : Prop where
  c_lower : 16 ≤ C 3
  c_upper : C 3 ≤ 18
  d_upper : D 3 ≤ 18
  e_upper : E 3 ≤ 18
  c_in_le : carry C (W - 4) ≤ 1
  d_in_le : carry D (W - 4) ≤ 1
  e_in_le : carry E (W - 4) ≤ 1
  f_in_le : carry F (W - 3) ≤ 1
  c_low : carry C 3 = 1
  d_low : carry D 3 = 1
  e_low : carry E 3 = 0
  f_low : carry F 3 = 1
  q_low : carry Q 3 = 0
  c_high : carry C (W - 3) = 1
  d_high : carry D (W - 3) = 1
  e_high_two : carry E (W - 2) = 1
  e_high : carry E (W - 3) = 1
  f_high : carry F (W - 2) = 0
  cd : D 3 = (C 3 + 1) % 10 + (C 3 + carry C (W - 4)) % 10
  d_transition : 1 = (D 3 + carry D (W - 4)) / 10
  de : E 3 = (D 3 + 1) % 10 + (D 3 + carry D (W - 4)) % 10
  e_transition : 1 = (E 3 + carry E (W - 4)) / 10
  ef : F 3 = E 3 % 10
  f_transition : 0 = (F 3 + carry F (W - 3)) / 10
  fq : Q 3 = (F 3 + 1) % 10 + (F 3 + carry F (W - 3)) % 10

private theorem physical_fourth_facts
    (C D E F Q : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hFQ : PhysicalStep F Q (W + 1) (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1) (hzF : carry F (W + 1) = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6) :
    PhysicalFourthFacts C D E F Q W := by
  have hSixteen := P196.Prefix10176.FurtherGrowthBound.physical_fourth_ge_sixteen
    C D E F W hW haC hCD hDE hEF hzC hzD hgE hCp hDp hEp hFp.2.2
  rcases hCp with ⟨hC0, hC1, hC2⟩
  rcases hDp with ⟨hD0, hD1, hD2⟩
  rcases hEp with ⟨hE0, hE1, hE2⟩
  rcases hFp with ⟨hF0, hF1, hF2⟩
  rcases hQp with ⟨hQ0, hQ1, hQ2⟩
  have haD := physical_step_admissible C D W W haC hCD
  have haE := physical_step_admissible D E W W haD hDE
  have haF := physical_step_admissible E F W (W + 1) haE hEF
  have hlC2 : carry C 2 = 1 := by simp [carry, hC0, hC1]
  have hlC3 : carry C 3 = 1 := by simp [carry, hC0, hC1, hC2]
  have hlD2 : carry D 2 = 0 := by simp [carry, hD0, hD1]
  have hlD3 : carry D 3 = 1 := by simp [carry, hD0, hD1, hD2]
  have hlE2 : carry E 2 = 0 := by simp [carry, hE0, hE1]
  have hlE3 : carry E 3 = 0 := by simp [carry, hE0, hE1, hE2]
  have hlF2 : carry F 2 = 0 := by simp [carry, hF0, hF1]
  have hlF3 : carry F 3 = 1 := by simp [carry, hF0, hF1, hF2]
  have hlQ3 : carry Q 3 = 0 := by simp [carry, hQ0, hQ1, hQ2]
  have hi2 : W - 1 - 1 = W - 2 := by omega
  have hi3 : W - 1 - 2 = W - 3 := by omega
  have hi4 : W - 1 - 3 = W - 4 := by omega
  have hiF3 : W + 1 - 1 - 2 = W - 2 := by omega
  have hiF4 : W + 1 - 1 - 3 = W - 3 := by omega
  have hiFout : W + 1 - 3 = W - 2 := by omega
  have hiFcut : W + 1 - 4 = W - 3 := by omega
  have hCback3 : carry C (W - 3) = 1 := by
    have hb := carry_bounded C W haC.2.2.1 (W - 3) (by omega)
    have he := physical_nongrowth C D W W 2 hCD haC hzC (by omega)
    rw [hi3, hD2, hC2, hlC2] at he
    omega
  have hDback3 : carry D (W - 3) = 1 := by
    have hb := carry_bounded D W haD.2.2.1 (W - 3) (by omega)
    have he := physical_nongrowth D E W W 2 hDE haD hzD (by omega)
    rw [hi3, hE2, hD2, hlD2] at he
    omega
  have hEback2 : carry E (W - 2) = 1 := by
    have hb := carry_bounded E W haE.2.2.1 (W - 2) (by omega)
    have he := physical_growth_shifted E F W (W + 1) 1 hEF haE hgE (by omega)
    rw [hi2, hF2, hE2, hE1, hlE2] at he
    omega
  have hEback3 : carry E (W - 3) = 1 := by
    have hb := carry_bounded E W haE.2.2.1 (W - 3) (by omega)
    have he := (local_facts E W 2 haE (by omega)).high_eq
    rw [hi3, hEback2, hE2] at he
    omega
  have hFback2 : carry F (W - 2) = 0 := by
    have hb := carry_bounded F (W + 1) haF.2.2.1 (W - 2) (by omega)
    have he := physical_nongrowth F Q (W + 1) (W + 1) 2 hFQ haF hzF (by omega)
    rw [hiF3, hQ2, hF2, hlF2] at he
    omega
  have hCD3 : D 3 = (C 3 + 1) % 10 + (C 3 + carry C (W - 4)) % 10 := by
    simpa only [hlC3] using
      physical_fourth_nongrowth C D W W hCD haC hzC (by omega)
  have hDE3 : E 3 = (D 3 + 1) % 10 + (D 3 + carry D (W - 4)) % 10 := by
    simpa only [hlD3] using
      physical_fourth_nongrowth D E W W hDE haD hzD (by omega)
  have hEF3 : F 3 = E 3 % 10 := by
    simpa [hlE3, hE2, hEback3] using
      physical_fourth_growth E F W (W + 1) hEF haE hgE (by omega)
  have hFQ3 : Q 3 = (F 3 + 1) % 10 + (F 3 + carry F (W - 3)) % 10 := by
    simpa only [hlF3, hiFcut] using
      physical_fourth_nongrowth F Q (W + 1) (W + 1) hFQ haF hzF (by omega)
  have htD := (local_facts D W 3 haD (by omega)).high_eq
  rw [hi4, hDback3] at htD
  have htE := (local_facts E W 3 haE (by omega)).high_eq
  rw [hi4, hEback3] at htE
  have htF := (local_facts F (W + 1) 3 haF (by omega)).high_eq
  rw [hiFout, hiF4, hFback2] at htF
  exact {
    c_lower := hSixteen.1
    c_upper := haC.2.2.1 3 (by omega)
    d_upper := haD.2.2.1 3 (by omega)
    e_upper := haE.2.2.1 3 (by omega)
    c_in_le := carry_bounded C W haC.2.2.1 (W - 4) (by omega)
    d_in_le := carry_bounded D W haD.2.2.1 (W - 4) (by omega)
    e_in_le := carry_bounded E W haE.2.2.1 (W - 4) (by omega)
    f_in_le := carry_bounded F (W + 1) haF.2.2.1 (W - 3) (by omega)
    c_low := hlC3
    d_low := hlD3
    e_low := hlE3
    f_low := hlF3
    q_low := hlQ3
    c_high := hCback3
    d_high := hDback3
    e_high_two := hEback2
    e_high := hEback3
    f_high := hFback2
    cd := hCD3
    d_transition := htD
    de := hDE3
    e_transition := htE
    ef := hEF3
    f_transition := htF
    fq := hFQ3
  }

/-- Necessary correlations on actual fourth-column coefficients and inlets. -/
def FourthCorrelations (C D E F Q : Nat → Nat) (W : Nat) : Prop :=
  carry C (W - 4) = 1 ∧
    carry E (W - 4) ≤ 1 ∧
    carry C 3 = 1 ∧ carry D 3 = 1 ∧ carry E 3 = 0 ∧
    carry F 3 = 1 ∧ carry Q 3 = 0 ∧
    carry C (W - 3) = 1 ∧ carry D (W - 3) = 1 ∧
    carry E (W - 2) = 1 ∧ carry E (W - 3) = 1 ∧
    carry F (W - 2) = 0 ∧
    ((C 3 = 16 ∧ D 3 = 14 ∧ E 3 = 9 ∧ F 3 = 9 ∧ Q 3 = 9 ∧
        carry D (W - 4) = 0 ∧ carry E (W - 4) = 1 ∧
        carry F (W - 3) = 0) ∨
      (C 3 = 17 ∧ D 3 = 16 ∧ E 3 = 13 ∧ F 3 = 3 ∧ Q 3 = 8 ∧
        carry D (W - 4) = 0 ∧ carry F (W - 3) = 1) ∨
      (C 3 = 17 ∧ D 3 = 16 ∧ E 3 = 14 ∧ F 3 = 4 ∧ Q 3 = 9 ∧
        carry D (W - 4) = 1 ∧ carry F (W - 3) = 0) ∨
      (C 3 = 18 ∧ D 3 = 18 ∧ E 3 = 18 ∧ F 3 = 8 ∧
        carry D (W - 4) = 1 ∧
        ((Q 3 = 17 ∧ carry F (W - 3) = 0) ∨
          (Q 3 = 18 ∧ carry F (W - 3) = 1))))

/-- The forward-product premise forces the cases on this SAME history. -/
theorem physical_fourth_chain_correlations
    (C D E F Q : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hFQ : PhysicalStep F Q (W + 1) (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1) (hzF : carry F (W + 1) = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hQ3 : Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18) :
    FourthCorrelations C D E F Q W := by
  have h := physical_fourth_facts C D E F Q W hW haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp
  have hcases := classify_7114_fourth_scalars (C 3) (D 3) (E 3) (F 3) (Q 3)
    (carry C (W - 4)) (carry D (W - 4)) (carry E (W - 4)) (carry F (W - 3))
    h.c_lower h.c_upper h.d_upper h.e_upper
    h.c_in_le h.d_in_le h.e_in_le h.f_in_le
    h.cd h.d_transition h.de h.e_transition h.ef h.f_transition h.fq hQ3
  exact ⟨hcases.1, h.e_in_le, h.c_low, h.d_low, h.e_low, h.f_low, h.q_low,
    h.c_high, h.d_high, h.e_high_two, h.e_high, h.f_high, hcases.2⟩

/-- Consecutive original canonical orbit rows provide all physical edges.
Q's fourth-coefficient set remains an explicit hypothesis. -/
theorem canonical_orbit_fourth_chain_correlations
    (n t W : Nat) (dC dD dE dF dQ : Nat → Nat)
    (hW : 4 ≤ W)
    (hC : Canonical (orbit n t) dC W)
    (hD : Canonical (orbit n (t + 1)) dD W)
    (hE : Canonical (orbit n (t + 2)) dE W)
    (hF : Canonical (orbit n (t + 3)) dF (W + 1))
    (hQ : Canonical (orbit n (t + 4)) dQ (W + 1))
    (hzC : carry (columnSum dC W) W = 0)
    (hzD : carry (columnSum dD W) W = 0)
    (hgE : carry (columnSum dE W) W = 1)
    (hzF : carry (columnSum dF (W + 1)) (W + 1) = 0)
    (hCp : columnSum dC W 0 = 3 ∧ columnSum dC W 1 = 10 ∧ columnSum dC W 2 = 16)
    (hDp : columnSum dD W 0 = 7 ∧ columnSum dD W 1 = 1 ∧ columnSum dD W 2 = 14)
    (hEp : columnSum dE W 0 = 14 ∧ columnSum dE W 1 = 3 ∧ columnSum dE W 2 = 9)
    (hFp : columnSum dF (W + 1) 0 = 5 ∧ columnSum dF (W + 1) 1 = 8 ∧
      columnSum dF (W + 1) 2 = 13)
    (hQp : columnSum dQ (W + 1) 0 = 10 ∧ columnSum dQ (W + 1) 1 = 17 ∧
      columnSum dQ (W + 1) 2 = 6)
    (hQ3 : columnSum dQ (W + 1) 3 = 8 ∨ columnSum dQ (W + 1) 3 = 9 ∨
      columnSum dQ (W + 1) 3 = 17 ∨ columnSum dQ (W + 1) 3 = 18) :
    FourthCorrelations (columnSum dC W) (columnSum dD W) (columnSum dE W)
      (columnSum dF (W + 1)) (columnSum dQ (W + 1)) W := by
  have haC := NormalizationBridge.canonical_admissible (orbit n t) dC W hC
  have hCD := physical_step_of_orbit n t dC dD W W hC hD
  have hDE := physical_step_of_orbit n (t + 1) dD dE W W hD hE
  have hEF := physical_step_of_orbit n (t + 2) dE dF W (W + 1) hE hF
  have hFQ := physical_step_of_orbit n (t + 3) dF dQ (W + 1) (W + 1) hF hQ
  exact physical_fourth_chain_correlations (columnSum dC W) (columnSum dD W)
    (columnSum dE W) (columnSum dF (W + 1)) (columnSum dQ (W + 1)) W
    hW haC hCD hDE hEF hFQ hzC hzD hgE hzF hCp hDp hEp hFp hQp hQ3

#print axioms physical_fourth_chain_correlations
#print axioms canonical_orbit_fourth_chain_correlations

end P196.Prefix10176.FourthChain7114

