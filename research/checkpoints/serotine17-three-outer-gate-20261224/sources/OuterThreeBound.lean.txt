import P196.Direct196Nongrowth.OuterOneSupport
import P196.Agent1PeriodicEighteenReturn.RunAncestry

/-!
A paired outer coefficient3 after two genuine ordinary steps has second
coefficient at most12. In the nongrowing final step, accepted outer-one
support on the SAME earlier step supplies the needed source bound.
This removes the head3,13 inverse in the surviving7,6 ancestry branch.
Source-only: the four public endpoints still require their native gate.
-/
namespace P196.Actual196NongrowthAdjacency.OuterThreeBound

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
open P196.Direct196Nongrowth.OuterOneSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowth_small_second :
    ∀ a : Fin 11, ∀ c : Fin 2,
      1 = (a.val+c.val)/10 → a.val%10+(a.val+c.val)%10 ≤ 9 := by
  decide

/-- The final inverse keeps both terminal-carry cases. The nongrowth
second bound is conditional on the actual source coefficient being<=10. -/
theorem outer_three_predecessor (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hW : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 3) :
    (carry q L = 0 ∧ 3 ≤ L ∧ q 0 = 1 ∧
      (q 1 ≤ 10 → nextColumns q L 1 ≤ 9)) ∨
    (carry q L = 1 ∧ 2 ≤ L ∧ q 0 = 12 ∧ nextColumns q L 1 ≤ 12) := by
  have hq0b := ha.2.2.1 0 ha.1
  have hcb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb := carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1)
  have hhb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hl : carry q 1 = q 0 / 10 := by simp only [carry, Nat.add_zero]
  have htop := RunAncestry.carry_top q L ha
  by_cases hz : carry q L = 0
  · have hL : 3 ≤ L := by simpa only [nextWidth, hz, if_true] using hW
    have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
    have hc0 : carry q 0 = 0 := rfl
    simp only [Nat.zero_add, Nat.sub_zero, hc0, hz, h0, Nat.add_zero] at he0
    rw [hz] at htop
    have ho : q 0 = 1 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
    have ht := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    rw [ho.2.2] at ht
    have he := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
    rw [ho.2.1] at he
    simp only [Nat.add_zero] at he
    have hinnerb := carry_bounded q L ha.2.2.1 (L-1-1) (by omega)
    refine Or.inl ⟨hz, hL, ho.1, ?_⟩
    intro hq1
    rw [he]
    exact nongrowth_small_second ⟨q 1, by omega⟩
      ⟨carry q (L-1-1), by omega⟩ ht
  · have hg : carry q L = 1 := by omega
    have hL2 : 2 ≤ L := by
      have hw : 3 ≤ L+1 := by
        simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hW
      omega
    have he0 := next_column_overflow_outer q L ha.1 hg
    rw [h0] at he0
    rw [hg] at htop
    have ho : q 0 = 12 ∧ carry q 1 = 1 := by omega
    have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
    simp only [Nat.zero_add, Nat.sub_zero, ho.1] at hd
    have he := folded_emission_overflow q L 1 (by omega) hg
    rw [ho.2, hd] at he
    have hlo : (q 1+1)%10 < 10 := Nat.mod_lt _ (by decide)
    have hhi : (12+carry q (L-1))%10 ≤ 3 := by omega
    refine Or.inr ⟨hg, hL2, ho.1, ?_⟩
    omega

/-- The supplied canonical n,step(n),step^2(n) are all used. Accepted
outer-one support constrains the middle row only in its nongrowth case. -/
theorem canonical_outer_three_second_le_twelve
    (n : Nat) (d e f : Nat → Nat) (K L W : Nat)
    (hd : Canonical n d K) (he : Canonical (step n) e L)
    (hf : Canonical (step (step n)) f W)
    (hW : 3 ≤ W) (h0 : columnSum f W 0 = 3) :
    columnSum f W 1 ≤ 12 := by
  let q := columnSum e L
  obtain ⟨g, hg, hrep⟩ := representation_next (step n) e q L he (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (step (step n)) g f
    (nextWidth q L) W hg hf
  have hq0 : nextColumns q L 0 = 3 :=
    (hrep 0 (by omega)).symm.trans ((hcols 0 (by omega)).trans h0)
  have hq1 : nextColumns q L 1 = columnSum f W 1 :=
    (hrep 1 (by omega)).symm.trans (hcols 1 (by omega))
  have hcases := outer_three_predecessor q L
    (NormalizationBridge.canonical_admissible (step n) e L he) (by omega) hq0
  rcases hcases with hzero | hgrowth
  · obtain ⟨_, hL, hsource0, hbound⟩ := hzero
    have hs := canonical_output_support n d e K L hd he hL hsource0
    have hsource1 : q 1 ≤ 10 := by
      rcases hs with hfirst | hsecond
      · have hz := hfirst.1
        change q 1 = 0 at hz
        omega
      · exact hsecond.2.1
    have hsmall := hbound hsource1
    rw [hq1] at hsmall
    omega
  · have hsmall := hgrowth.2.2.2
    rw [hq1] at hsmall
    exact hsmall

/-- The same two-step bound at literal original196 times t,t+1,t+2.
There is no first-hit, carry-clock, or third-coefficient hypothesis. -/
theorem actual196_outer_three_second_le_twelve
    (t : Nat) (d e f : Nat → Nat) (K L W : Nat)
    (hd : Canonical (orbit 196 t) d K)
    (he : Canonical (orbit 196 (t+1)) e L)
    (hf : Canonical (orbit 196 (t+2)) f W)
    (hW : 3 ≤ W) (h0 : columnSum f W 0 = 3) :
    columnSum f W 1 ≤ 12 := by
  exact canonical_outer_three_second_le_twelve (orbit 196 t) d e f K L W hd
    (by simpa only [orbit] using he)
    (by simpa only [orbit] using hf) hW h0

/-- A third genuine step cannot use3,13 as its middle inverse head when
the preceding two canonical steps are supplied. This is the precise
head excluded in the nongrowth branch of a7,6 inverse. -/
theorem canonical_three_thirteen_excluded
    (n : Nat) (d e f : Nat → Nat) (K L W : Nat)
    (hd : Canonical n d K) (he : Canonical (step n) e L)
    (hf : Canonical (step (step n)) f W)
    (hW : 3 ≤ W) (h0 : columnSum f W 0 = 3)
    (h1 : columnSum f W 1 = 13) : False := by
  have hbound := canonical_outer_three_second_le_twelve n d e f K L W hd he hf hW h0
  omega

#print axioms outer_three_predecessor
#print axioms canonical_outer_three_second_le_twelve
#print axioms actual196_outer_three_second_le_twelve
#print axioms canonical_three_thirteen_excluded

end P196.Actual196NongrowthAdjacency.OuterThreeBound
