import P196.Prefix10176.NineFourth
import P196.Prefix10171.Branch1279.PhysicalTransport

/-!
SOURCE_ONLY_UNCOMPILED. No endpoint in this file is accepted yet.

The same physical chain C -> D -> E -> F has nongrowth, nongrowth,
then growth. Its prefixes are C=(3,10,16,...), D=(7,1,14,...),
E=(14,3,9,...), and F(2)=13. The pending NineFourth lower bound is
used directly. The additional actual growth edge raises C's fourth
coefficient bound to sixteen. Equality forces C's real high carry at
W-4 to be one. All rows and cuts belong to this single trajectory.

Only W>=4 is required. No disjoint-half hypothesis, inverse witness,
seed enumeration, or inverse-history classification is introduced.
-/

namespace P196.Prefix10176.FurtherGrowthBound

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The subsequent actual growth edge forces a fourth coefficient at
least sixteen. At equality, its inward carry is fixed on the same C row. -/
theorem physical_fourth_ge_sixteen
    (C D E F : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hF2 : F 2 = 13) :
    16 ≤ C 3 ∧ (C 3 = 16 → carry C (W - 4) = 1) := by
  have hCfourteen : 14 ≤ C 3 :=
    P196.Prefix10176.NineFourth.physical_fourth_ge_fourteen
      C D E W hW haC hCD hDE hzC hzD hCp hDp hEp.2.2
  rcases hCp with ⟨hC0, hC1, hC2⟩
  rcases hDp with ⟨hD0, hD1, hD2⟩
  rcases hEp with ⟨hE0, hE1, hE2⟩
  have haD := physical_step_admissible C D W W haC hCD
  have haE := physical_step_admissible D E W W haD hDE
  have hCbound : C 3 ≤ 18 := haC.2.2.1 3 (by omega)
  have hDbound : D 3 ≤ 18 := haD.2.2.1 3 (by omega)
  have hCback4le := carry_bounded C W haC.2.2.1 (W - 4) (by omega)
  have hDback3le := carry_bounded D W haD.2.2.1 (W - 3) (by omega)
  have hDback4le := carry_bounded D W haD.2.2.1 (W - 4) (by omega)
  have hEback2le := carry_bounded E W haE.2.2.1 (W - 2) (by omega)
  have hEback3le := carry_bounded E W haE.2.2.1 (W - 3) (by omega)
  have hEback4le := carry_bounded E W haE.2.2.1 (W - 4) (by omega)
  have hlC3 : carry C 3 = 1 := by simp [carry, hC0, hC1, hC2]
  have hlD2 : carry D 2 = 0 := by simp [carry, hD0, hD1]
  have hlD3 : carry D 3 = 1 := by simp [carry, hD0, hD1, hD2]
  have hlE2 : carry E 2 = 0 := by simp [carry, hE0, hE1]
  have hi2 : W - 1 - 1 = W - 2 := by omega
  have hi3 : W - 1 - 2 = W - 3 := by omega
  have hi4 : W - 1 - 3 = W - 4 := by omega
  have hDback3 : carry D (W - 3) = 1 := by
    have he := physical_nongrowth D E W W 2 hDE haD hzD (by omega)
    rw [hi3, hE2, hD2, hlD2] at he
    omega
  have hEback2 : carry E (W - 2) = 1 := by
    have he := physical_growth_shifted E F W (W + 1) 1 hEF haE hgE (by omega)
    rw [hi2, hF2, hE2, hE1, hlE2] at he
    omega
  have hEback3 : carry E (W - 3) = 1 := by
    have ht := (local_facts E W 2 haE (by omega)).high_eq
    rw [hi3, hEback2, hE2] at ht
    omega
  have heC3 : D 3 = (C 3 + 1) % 10 +
      (C 3 + carry C (W - 4)) % 10 := by
    have he := physical_fourth_nongrowth C D W W hCD haC hzC (by omega)
    simpa only [hlC3] using he
  have heD3 : E 3 = (D 3 + 1) % 10 +
      (D 3 + carry D (W - 4)) % 10 := by
    have he := physical_fourth_nongrowth D E W W hDE haD hzD (by omega)
    simpa only [hlD3] using he
  have htD3 := (local_facts D W 3 haD (by omega)).high_eq
  rw [hi4, hDback3] at htD3
  have htE3 := (local_facts E W 3 haE (by omega)).high_eq
  rw [hi4, hEback3] at htE3
  have hDfourteen : 14 ≤ D 3 := by omega
  have hCsixteen : 16 ≤ C 3 := by omega
  refine ⟨hCsixteen, ?_⟩
  intro hCeq
  omega

#print axioms physical_fourth_ge_sixteen

end P196.Prefix10176.FurtherGrowthBound
