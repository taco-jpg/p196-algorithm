import P196.Direct196Nongrowth.K3NotNinePredecessorRefinement
import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual
import P196.Direct196Nongrowth.Prefix1715SamePredecessor

/-! SOURCE_ONLY_UNCOMPILED.
The complete K3_NOT_NINE leaf is retained. On its outer11, second>=11
subcase, the actual earlier history forces three preceding nongrowth
steps. Their rows share the original time and active width. The preceding
growth is derived, not assumed. No retained head is asserted reachable.
-/
namespace Direct196Nongrowth.K3NotNineHighSecondAncestry
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNinePredecessorRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem canonical_step_columns
    (n K L : Nat) (a b : Nat → Nat)
    (ha : Canonical n a K) (hb : Canonical (step n) b L) :
    nextWidth (columnSum a K) K = L ∧
    ∀ i, i < L →
      nextColumns (columnSum a K) K i = columnSum b L i := by
  obtain ⟨f, hf, hrep⟩ := representation_next n a (columnSum a K) K
    ha (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f b (nextWidth (columnSum a K) K) L hf hb
  refine ⟨hw, ?_⟩
  intro i hi
  have hi' : i < nextWidth (columnSum a K) K := by omega
  exact (hrep i hi').symm.trans (hcols i hi')

private theorem nongrowth_front
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 2 ≤ K) (hc : carry q K = 0) :
    carry q 1 = 0 ∧
    nextColumns q K 0 = 2 * q 0 + carry q (K - 1) ∧
    nextColumns q K 1 =
      q 1 % 10 + (q 1 + carry q (K - 2)) % 10 ∧
    carry q (K - 1) = (q 1 + carry q (K - 2)) / 10 := by
  have hlast := (folded_carry_transition q K 0 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero, hc] at hlast
  have hlo : carry q 1 = q 0 / 10 := by simp only [carry, Nat.add_zero]
  have hzero : carry q 0 = 0 := rfl
  have hc1 : carry q 1 = 0 := by omega
  have he0 := next_column_no_overflow q K 0 (by omega) ha.2.2.2.1 hc
  simp only [Nat.zero_add, Nat.sub_zero, hzero, hc, hc1,
    Nat.add_zero, Nat.mul_zero] at he0
  have hidx : K - 1 - 1 = K - 2 := by omega
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  simp only [hc1, Nat.add_zero, hidx] at he1
  have hpen := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [hidx] at hpen
  exact ⟨hc1, he0, he1, hpen⟩

/-- A growing source with a small successor head has a bounded successor
second coefficient. The delayed high digit is kept at its actual cut. -/
private theorem growth_small_head_second_bound
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 2 ≤ K) (hc : carry q K = 1)
    (hsmall : nextColumns q K 0 ≤ 5) :
    nextColumns q K 1 ≤ nextColumns q K 0 + 9 := by
  have hb0 := ha.2.2.1 0 (by omega)
  have hhigh := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have hlo : carry q 1 = q 0 / 10 := by simp only [carry, Nat.add_zero]
  have hlast := (folded_carry_transition q K 0 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero, hc] at hlast
  have he0 := next_column_overflow_outer q K (by omega) hc
  have hq0 : 10 ≤ q 0 := by omega
  have hc1 : carry q 1 = 1 := by omega
  have hhead : nextColumns q K 0 = q 0 - 9 := by omega
  have hdelay := folded_delay_update q K 0 (by omega) ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero] at hdelay
  have he1 := folded_emission_overflow q K 1 (by omega) hc
  rw [hdelay, hc1] at he1
  have hm : (q 1 + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
  omega

private theorem nongrowth_columns_congr
    (q r : Nat → Nat) (K : Nat)
    (hq : carry q K = 0) (hr : carry r K = 0)
    (hag : ∀ i, i < K → q i = r i) :
    ∀ i, i < K → nextColumns q K i = nextColumns r K i := by
  intro i hi
  simp only [nextColumns, hq, hr, if_true, columnSum, reflected]
  rw [output_congr_upto q r K hag i hi,
    output_congr_upto q r K hag (K - 1 - i) (by omega)]

/-- Preserve all original alternatives and premises. The conditional
ancestry uses the SAME actual orbit at t-7,t-6,t-5,t-4,t-3, and exposes
exact finite-column agreement with the original g. It supplies the three
previous zero carries required by existing outer-eleven arguments. -/
theorem full_leaf_high_second_ancestry
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) ∧
    (columnSum e L 0 = 2 → columnSum e L 1 = 4 →
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) ∧
    ((columnSum g W 0 = 11 ∧ 11 ≤ columnSum g W 1) →
      ∃ (p : Nat → Nat) (P : Nat) (u : Nat → Nat),
        Canonical (orbit 196 (t - 7)) p P ∧
        carry (columnSum p P) P = 1 ∧ columnSum p P 0 = 10 ∧
        Canonical (orbit 196 (t - 6)) u W ∧ W = P + 1 ∧
        columnSum u W 0 = 1 ∧
        carry (columnSum u W) W = 0 ∧
        carry (nextColumns (columnSum u W) W) W = 0 ∧
        carry (nextColumns (nextColumns (columnSum u W) W) W) W = 0 ∧
        ∀ i, i < W →
          nextColumns (nextColumns (nextColumns (columnSum u W) W) W) W i =
            columnSum g W i) := by
  obtain ⟨hheads, hforward, r, R, hr, hR, hcases, hforced⟩ :=
    full_leaf_predecessor_refinement t L W d e g
      ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine
  refine ⟨hheads, hforward, ?_⟩
  rintro ⟨hG0, hG1⟩
  let A := columnSum r R
  change PredecessorCases A R g W at hcases
  have hAz : carry A R = 0 := hforced (Or.inl hG0)
  rcases hcases with ⟨hA1b, hAdeeper, hAG, hbranches⟩
  have hAd : W = R ∧ A 0 = 5 ∧ 15 ≤ A 1 := by
    rcases hbranches with hz | ho
    · rcases hz with ⟨_, hWR, hA0, _, _, _, _, _, hx⟩
      rcases hx with hx | hx
      · have hbad := hx.1
        omega
      · rcases hx with ⟨_, _, hy⟩
        rcases hy with hy | hy
        · rcases hy with ⟨_, _, hbad⟩
          omega
        · rcases hy with ⟨hlo, heq⟩
          exact ⟨hWR, hA0, by omega⟩
    · have hbad := ho.1
      omega
  obtain ⟨hWR, hA0, hA1⟩ := hAd
  subst R
  obtain ⟨v, V, hv, hVlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 5)
  have hV : 3 ≤ V := by omega
  have hrstep : Canonical (step (orbit 196 (t - 5))) r W := by
    change Canonical (orbit 196 (t - 5 + 1)) r W
    rw [show t - 5 + 1 = t - 4 by omega]
    exact hr
  obtain ⟨hVW, hBA⟩ := canonical_step_columns
    (orbit 196 (t - 5)) V W v r hv hrstep
  let B := columnSum v V
  change nextWidth B V = W at hVW
  have hBad : Admissible V B :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 5)) v V hv
  have hBhead : nextColumns B V 0 = 5 := (hBA 0 (by omega)).trans hA0
  have hBsecond : nextColumns B V 1 = A 1 := hBA 1 (by omega)
  have hBz : carry B V = 0 := by
    rcases actual_overflow_cases v V hv.2.1 with hz | ho
    · exact hz
    · have hb := growth_small_head_second_bound B V hBad (by omega) ho
        (by rw [hBhead]; decide)
      rw [hBhead, hBsecond] at hb
      omega
  have hVW' : V = W := by
    simpa only [nextWidth, hBz, if_true] using hVW
  subst V
  obtain ⟨_, hBout, hBemit, hBpen⟩ := nongrowth_front B W hBad (by omega) hBz
  have hBhigh := carry_bounded B W hBad.2.2.1 (W - 1) (by omega)
  have hBdeep := carry_bounded B W hBad.2.2.1 (W - 2) (by omega)
  have hB1b := hBad.2.2.1 1 (by omega)
  have hB0 : B 0 = 2 := by omega
  have hBhigh1 : carry B (W - 1) = 1 := by omega
  have hB1 : 17 ≤ B 1 := by omega
  obtain ⟨u, U, hu, hUlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 6)
  have hU : 3 ≤ U := by omega
  have hvstep : Canonical (step (orbit 196 (t - 6))) v W := by
    change Canonical (orbit 196 (t - 6 + 1)) v W
    rw [show t - 6 + 1 = t - 5 by omega]
    exact hv
  obtain ⟨hUW, hCB⟩ := canonical_step_columns
    (orbit 196 (t - 6)) U W u v hu hvstep
  let C := columnSum u U
  change nextWidth C U = W at hUW
  have hCad : Admissible U C :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) u U hu
  have hChead : nextColumns C U 0 = 2 := (hCB 0 (by omega)).trans hB0
  have hCsecond : nextColumns C U 1 = B 1 := hCB 1 (by omega)
  have hCz : carry C U = 0 := by
    rcases actual_overflow_cases u U hu.2.1 with hz | ho
    · exact hz
    · have hb := growth_small_head_second_bound C U hCad (by omega) ho
        (by rw [hChead]; decide)
      rw [hChead, hCsecond] at hb
      omega
  have hUW' : U = W := by
    simpa only [nextWidth, hCz, if_true] using hUW
  subst U
  obtain ⟨_, hCout, _, _⟩ := nongrowth_front C W hCad (by omega) hCz
  have hChigh := carry_bounded C W hCad.2.2.1 (W - 1) (by omega)
  have hC0 : C 0 = 1 := by omega
  obtain ⟨p, P, hp, hPlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 7)
  have hP : 3 ≤ P := by omega
  have hustep : Canonical (step (orbit 196 (t - 7))) u W := by
    change Canonical (orbit 196 (t - 7 + 1)) u W
    rw [show t - 7 + 1 = t - 6 by omega]
    exact hu
  obtain ⟨hPW, hDC⟩ := canonical_step_columns
    (orbit 196 (t - 7)) P W p u hp hustep
  let D := columnSum p P
  change nextWidth D P = W at hPW
  have hDad : Admissible P D :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 7)) p P hp
  have hDhead : nextColumns D P 0 = 1 := (hDC 0 (by omega)).trans hC0
  have hDg : carry D P = 1 := by
    rcases actual_overflow_cases p P hp.2.1 with hz | ho
    · have hout := (nongrowth_front D P hDad (by omega) hz).2.1
      have hpos := hDad.2.1
      omega
    · exact ho
  have hDout := next_column_overflow_outer D P (by omega) hDg
  have hD0b := hDad.2.2.1 0 (by omega)
  have hD0pos := hDad.2.1
  have hD0 : D 0 = 10 := by omega
  have hWP : W = P + 1 := by
    simpa only [nextWidth, hDg, Nat.one_ne_zero, if_false] using hPW.symm
  have hTz : carry (nextColumns C W) W = 0 :=
    (carry_congr_upto _ _ W hCB W (Nat.le_refl W)).trans hBz
  have hCA : ∀ i, i < W →
      nextColumns (nextColumns C W) W i = A i := by
    intro i hi
    exact (nongrowth_columns_congr (nextColumns C W) B W hTz hBz hCB i hi).trans
      (hBA i hi)
  have hRz : carry (nextColumns (nextColumns C W) W) W = 0 :=
    (carry_congr_upto _ _ W hCA W (Nat.le_refl W)).trans hAz
  have hCG : ∀ i, i < W →
      nextColumns (nextColumns (nextColumns C W) W) W i = columnSum g W i := by
    intro i hi
    exact (nongrowth_columns_congr (nextColumns (nextColumns C W) W) A W
      hRz hAz hCA i hi).trans (hAG i hi)
  exact ⟨p, P, u, hp, hDg, hD0, hu, hWP, hC0, hCz, hTz, hRz, hCG⟩

#print axioms full_leaf_high_second_ancestry
/-! SOURCE_ONLY_UNCOMPILED extension.
The following 010 history is conditional on the original same-tuple leaf.
The existing owner92 residual is applied only to exclude its incompatible
000 predecessor clock. Existing owner95 G1=9 head chains are not repeated.
The unchanged next_actual_zero helper is reused from the earlier
K3NotNineHighSecondExclusion source fe9660fd. -/

private theorem next_actual_zero
    (t j K : Nat) (f q : Nat → Nat)
    (hf : Canonical (orbit 196 j) f K)
    (hrep : ∀ i, i < K → columnSum f K i = q i)
    (hjlo : t - 3 < j + 1)
    (hjhi : j + 1 ≤ t)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (d : Nat → Nat) (L : Nat), Canonical (orbit 196 s) d L →
        carry (columnSum d L) L = 0) :
    ∃ fnext,
      Canonical (orbit 196 (j + 1)) fnext (nextWidth q K) ∧
      (∀ i, i < nextWidth q K →
        columnSum fnext (nextWidth q K) i = nextColumns q K i) ∧
      carry (nextColumns q K) (nextWidth q K) = 0 := by
  obtain ⟨fnext, hnext, hcols⟩ :=
    representation_next (orbit 196 j) f q K hf hrep
  have hactual :
      Canonical (orbit 196 (j + 1)) fnext (nextWidth q K) := by
    change Canonical (step (orbit 196 j)) fnext (nextWidth q K)
    exact hnext
  have hz := hlater (j + 1) hjlo hjhi fnext (nextWidth q K) hactual
  have hc := carry_congr_upto
    (columnSum fnext (nextWidth q K)) (nextColumns q K)
    (nextWidth q K) hcols (nextWidth q K) (Nat.le_refl _)
  exact ⟨fnext, hactual, hcols, hc.symm.trans hz⟩

#check next_actual_zero

private theorem nongrowth_large_second
    (b p a : Nat) (hb : b ≤ 18) (hp : p ≤ 1)
    (hhigh : (b + p) / 10 = 1)
    (hemit : a = b % 10 + (b + p) % 10)
    (ha : 11 ≤ a) :
    15 ≤ b := by
  have hhi := Nat.mod_add_div (b + p) 10
  rw [hhigh] at hhi
  by_cases hb10 : 10 ≤ b
  · have hq : b / 10 = 1 := by omega
    have hlo := Nat.mod_add_div b 10
    rw [hq] at hlo
    omega
  · have hmod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hemit
    omega

#check nongrowth_large_second

private theorem actual_three_zero_second_residual
    (t W : Nat) (g u : Nat → Nat)
    (ht : 110 ≤ t) (hpal : Palindrome (orbit 196 (t + 1)))
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hu : Canonical (orbit 196 (t - 6)) u W) (hW : 3 ≤ W)
    (hUz : carry (columnSum u W) W = 0)
    (hTz : carry (nextColumns (columnSum u W) W) W = 0)
    (hRz : carry (nextColumns (nextColumns (columnSum u W) W) W) W = 0)
    (hagree : ∀ i, i < W →
      nextColumns (nextColumns (nextColumns (columnSum u W) W) W) W i =
        columnSum g W i)
    (hG0 : columnSum g W 0 = 11) :
    columnSum g W 1 = 0 ∨ columnSum g W 1 = 2 ∨ columnSum g W 1 = 9 := by
  let U : Nat → Nat := columnSum u W
  let S : Nat → Nat :=
    P196.Actual196NongrowthAdjacency.OuterElevenSupport.Q U W
  have hSg : ∀ i, i < W → S i = columnSum g W i := hagree
  have hS0 : S 0 = 11 := (hSg 0 (by omega)).trans hG0
  have hScarry : carry S W = 1 :=
    (carry_congr_upto S (columnSum g W) W hSg W (Nat.le_refl _)).trans hgrow
  have hwidth0 : nextWidth S W = W + 1 := by
    unfold nextWidth
    rw [hScarry]
    rfl
  obtain ⟨f0, hf0, hrep0, hzero0⟩ :=
    next_actual_zero t (t - 3) W g S hg
      (fun i hi => (hSg i hi).symm) (by omega) (by omega) hlater
  rw [hwidth0] at hf0 hrep0 hzero0
  let V0 : Nat → Nat := nextColumns S W
  have hz0 : carry V0 (W + 1) = 0 := hzero0
  have hwidth1 : nextWidth V0 (W + 1) = W + 1 := by
    unfold nextWidth
    rw [hz0]
    rfl
  obtain ⟨f1, hf1, hrep1, hzero1⟩ :=
    next_actual_zero t (t - 3 + 1) (W + 1) f0 V0 hf0
      hrep0 (by omega) (by omega) hlater
  rw [hwidth1] at hf1 hrep1 hzero1
  let V1 : Nat → Nat := nextColumns V0 (W + 1)
  have hz1 : carry V1 (W + 1) = 0 := hzero1
  have hwidth2 : nextWidth V1 (W + 1) = W + 1 := by
    unfold nextWidth
    rw [hz1]
    rfl
  obtain ⟨f2, hf2, hrep2, hzero2⟩ :=
    next_actual_zero t (t - 3 + 1 + 1) (W + 1) f1 V1 hf1
      hrep1 (by omega) (by omega) hlater
  rw [hwidth2] at hf2 hrep2 hzero2
  let V2 : Nat → Nat := nextColumns V1 (W + 1)
  have hz2 : carry V2 (W + 1) = 0 := hzero2
  have hpal7 : Palindrome (orbit 196 (t - 6 + 7)) := by
    rw [show t - 6 + 7 = t + 1 by omega]
    exact hpal
  have hres :=
    P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual.actual196_0001000_residual
      (t - 6) (by omega) u W hu hW hUz hTz hRz hS0 hScarry
      hz0 hz1 hz2 hpal7
  have hGsmall :
      columnSum g W 1 = 0 ∨ columnSum g W 1 = 2 ∨ columnSum g W 1 = 9 := by
    rcases hres with hzero | htwo | hnine
    · exact Or.inl ((hSg 1 (by omega)).symm.trans hzero.1)
    · exact Or.inr (Or.inl ((hSg 1 (by omega)).symm.trans htwo.1))
    · exact Or.inr (Or.inr ((hSg 1 (by omega)).symm.trans hnine))
  exact hGsmall

#check actual_three_zero_second_residual

/-- The SAME eleven-premise leaf forces an actual 010 predecessor clock
when G0=11 和 G1 is3,4,or5. All three canonical rows, both active widths,
和 each finite-column transition remain joined to the original g.
This is a necessary history condition, not a branch exclusion. -/
theorem full_leaf_middle_second_clock010
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) ∧
    (columnSum e L 0 = 2 → columnSum e L 1 = 4 →
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) ∧
    ((columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 3 ∨ columnSum g W 1 = 4 ∨ columnSum g W 1 = 5)) →
      ∃ (u v r : Nat → Nat) (K : Nat),
        3 ≤ K ∧ W = K + 1 ∧
        Canonical (orbit 196 (t - 6)) u K ∧
        Canonical (orbit 196 (t - 5)) v K ∧
        Canonical (orbit 196 (t - 4)) r W ∧
        carry (columnSum u K) K = 0 ∧
        carry (columnSum v K) K = 1 ∧
        carry (columnSum r W) W = 0 ∧
        columnSum u K 0 = 7 ∧ columnSum v K 0 = 14 ∧ columnSum r W 0 = 5 ∧
        (columnSum r W 1 = 11 ∨ columnSum r W 1 = 12) ∧
        (∀ i, i < K →
          nextColumns (columnSum u K) K i = columnSum v K i) ∧
        (∀ i, i < W →
          nextColumns (columnSum v K) K i = columnSum r W i) ∧
        (∀ i, i < W →
          nextColumns (columnSum r W) W i = columnSum g W i)) := by
  obtain ⟨hheads, hforward, r, R, hr, hR, hcases, hforced⟩ :=
    full_leaf_predecessor_refinement t L W d e g
      ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine
  refine ⟨hheads, hforward, ?_⟩
  rintro ⟨hG0, hGmid⟩
  let A := columnSum r R
  change PredecessorCases A R g W at hcases
  have hAz : carry A R = 0 := hforced (Or.inl hG0)
  rcases hcases with ⟨hA1b, hAdeeper, hAG, hbranches⟩
  have hAd : W = R ∧ A 0 = 5 ∧ (A 1 = 11 ∨ A 1 = 12) := by
    rcases hbranches with hz | ho
    · rcases hz with ⟨_, hWR, hA0, _, _, _, _, _, hx⟩
      rcases hx with hx | hx
      · have hbad := hx.1
        omega
      · rcases hx with ⟨_, _, hy⟩
        rcases hy with hy | hy
        · rcases hy with ⟨_, _, hbad⟩
          omega
        · rcases hy with ⟨hlo, heq⟩
          exact ⟨hWR, hA0, by omega⟩
    · have hbad := ho.1
      omega
  obtain ⟨hWR, hA0, hA1⟩ := hAd
  subst R
  obtain ⟨v, V, hv, hVlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 5)
  have hV : 3 ≤ V := by omega
  have hrstep : Canonical (step (orbit 196 (t - 5))) r W := by
    change Canonical (orbit 196 (t - 5 + 1)) r W
    rw [show t - 5 + 1 = t - 4 by omega]
    exact hr
  obtain ⟨hVW, hBA⟩ := canonical_step_columns
    (orbit 196 (t - 5)) V W v r hv hrstep
  let B := columnSum v V
  change nextWidth B V = W at hVW
  have hBad : Admissible V B :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 5)) v V hv
  have hBhead : nextColumns B V 0 = 5 := (hBA 0 (by omega)).trans hA0
  have hBsecond : nextColumns B V 1 = A 1 := hBA 1 (by omega)
  obtain ⟨u, U, hu, hUlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 6)
  have hU : 3 ≤ U := by omega
  have hvstep : Canonical (step (orbit 196 (t - 6))) v V := by
    change Canonical (orbit 196 (t - 6 + 1)) v V
    rw [show t - 6 + 1 = t - 5 by omega]
    exact hv
  obtain ⟨hUV, hCB⟩ := canonical_step_columns
    (orbit 196 (t - 6)) U V u v hu hvstep
  let C := columnSum u U
  change nextWidth C U = V at hUV
  have hCad : Admissible U C :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) u U hu
  have hBgrow : carry B V = 1 := by
    rcases actual_overflow_cases v V hv.2.1 with hBz | hBg
    · apply False.elim
      change carry B V = 0 at hBz
      have hVW' : V = W := by
        simpa only [nextWidth, hBz, if_true] using hVW
      rw [hVW'] at hUV
      subst V
      obtain ⟨_, hBout, hBemit, hBpen⟩ :=
        nongrowth_front B W hBad (by omega) hBz
      have hBhigh := carry_bounded B W hBad.2.2.1 (W - 1) (by omega)
      have hBdeep := carry_bounded B W hBad.2.2.1 (W - 2) (by omega)
      have hB1b := hBad.2.2.1 1 (by omega)
      have hB0 : B 0 = 2 := by omega
      have hBhigh1 : carry B (W - 1) = 1 := by omega
      have hB1 : 15 ≤ B 1 :=
        nongrowth_large_second (B 1) (carry B (W - 2)) (A 1)
          hB1b hBdeep (hBpen.symm.trans hBhigh1)
          (hBsecond.symm.trans hBemit) (by omega)
      have hChead : nextColumns C U 0 = 2 := (hCB 0 (by omega)).trans hB0
      have hCsecond : nextColumns C U 1 = B 1 := hCB 1 (by omega)
      have hCz : carry C U = 0 := by
        rcases actual_overflow_cases u U hu.2.1 with hz | ho
        · exact hz
        · have hbound := growth_small_head_second_bound C U hCad (by omega) ho
            (by rw [hChead]; decide)
          rw [hChead, hCsecond] at hbound
          omega
      have hUW : U = W := by
        simpa only [nextWidth, hCz, if_true] using hUV
      subst U
      have hTz : carry (nextColumns C W) W = 0 :=
        (carry_congr_upto _ _ W hCB W (Nat.le_refl W)).trans hBz
      have hCA : ∀ i, i < W →
          nextColumns (nextColumns C W) W i = A i := by
        intro i hi
        exact (nongrowth_columns_congr (nextColumns C W) B W hTz hBz hCB i hi).trans
          (hBA i hi)
      have hRz : carry (nextColumns (nextColumns C W) W) W = 0 :=
        (carry_congr_upto _ _ W hCA W (Nat.le_refl W)).trans hAz
      have hCG : ∀ i, i < W →
          nextColumns (nextColumns (nextColumns C W) W) W i = columnSum g W i := by
        intro i hi
        exact (nongrowth_columns_congr (nextColumns (nextColumns C W) W) A W
          hRz hAz hCA i hi).trans (hAG i hi)
      have hsmall := actual_three_zero_second_residual t W g u
        ht hpal hg hgrow hlater hu (by omega) hCz hTz hRz hCG hG0
      rcases hsmall with hzero | htwo | hnine
      all_goals omega
    · exact hBg
  have hBhigh := carry_bounded B V hBad.2.2.1 (V - 1) (by omega)
  have hB0bound := hBad.2.2.1 0 (by omega)
  have hBlo : carry B 1 = B 0 / 10 := by simp only [carry, Nat.add_zero]
  have hBlast := (folded_carry_transition B V 0 (by omega) hBad.2.2.2.1).2
  simp only [Nat.sub_zero, hBgrow] at hBlast
  have hBout := next_column_overflow_outer B V (by omega) hBgrow
  rw [hBhead, hBlo] at hBout
  have hB0 : B 0 = 14 := by omega
  have hWV : W = V + 1 := by
    simpa only [nextWidth, hBgrow, Nat.one_ne_zero, if_false] using hVW.symm
  have hChead : nextColumns C U 0 = 14 := (hCB 0 (by omega)).trans hB0
  have hCz : carry C U = 0 := by
    rcases actual_overflow_cases u U hu.2.1 with hz | ho
    · exact hz
    · have hC0bound := hCad.2.2.1 0 (by omega)
      have hClo : carry C 1 = C 0 / 10 := by simp only [carry, Nat.add_zero]
      have hCout := next_column_overflow_outer C U (by omega) ho
      rw [hChead, hClo] at hCout
      omega
  have hUV' : U = V := by
    simpa only [nextWidth, hCz, if_true] using hUV
  subst U
  have hCout := (nongrowth_front C V hCad (by omega) hCz).2.1
  have hChigh := carry_bounded C V hCad.2.2.1 (V - 1) (by omega)
  have hC0 : C 0 = 7 := by omega
  exact ⟨u, v, r, V, hV, hWV, hu, hv, hr, hCz, hBgrow, hAz,
    hC0, hB0, hA0, hA1, hCB, hBA, hAG⟩

#print axioms full_leaf_middle_second_clock010

/-! SOURCE_ONLY_UNCOMPILED extension.
The three actual predecessors in the existing 010 witness are kept joined.
Their second columns and two deeper carry bits satisfy six exact tuples.
This is a necessary refinement of the original leaf, not an exclusion. -/

/-- Six joined tuples for (U1,V1,R1,G1,highU,highR). -/
def MiddleSecondCases (a b c z du dr : Nat) : Prop :=
  (c = 11 ∧ z = 3 ∧ dr = 1 ∧
    ((a = 3 ∧ b = 6 ∧ du = 0) ∨
     (a = 7 ∧ b = 15 ∧ du = 1))) ∨
  (c = 12 ∧ ((z = 4 ∧ dr = 0) ∨ (z = 5 ∧ dr = 1)) ∧
    ((a = 3 ∧ b = 7 ∧ du = 1) ∨
     (a = 8 ∧ b = 16 ∧ du = 0)))

private theorem scalar_middle_second_cases
    (a b c z du dv dr : Nat)
    (hb : b ≤ 18) (hdu : du ≤ 1) (hdv : dv ≤ 1) (hdr : dr ≤ 1)
    (hc : c = 11 ∨ c = 12) (hz : z = 3 ∨ z = 4 ∨ z = 5)
    (hu : b = 2 * a + du)
    (hv : c + 10 * ((b + 1) / 10 + 1) = b + 14 + 1 + (b + dv) / 10)
    (hr : z = c % 10 + (c + dr) % 10) :
    MiddleSecondCases a b c z du dr := by
  have hbc : (c = 11 ∧ (b = 6 ∨ b = 15)) ∨
      (c = 12 ∧ (b = 7 ∨ b = 16)) := by
    by_cases h8 : b ≤ 8
    · have hq1 : (b + 1) / 10 = 0 := by omega
      have hq2 : (b + dv) / 10 = 0 := by omega
      rw [hq1, hq2] at hv
      rcases hc with h11 | h12
      · exact Or.inl ⟨h11, Or.inl (by omega)⟩
      · exact Or.inr ⟨h12, Or.inl (by omega)⟩
    · by_cases h9 : b = 9
      · have hq1 : (b + 1) / 10 = 1 := by omega
        have hq2 : (b + dv) / 10 ≤ 1 := by omega
        rw [hq1] at hv
        rcases hc with h11 | h12 <;> omega
      · have hq1 : (b + 1) / 10 = 1 := by omega
        have hq2 : (b + dv) / 10 = 1 := by omega
        rw [hq1, hq2] at hv
        rcases hc with h11 | h12
        · exact Or.inl ⟨h11, Or.inr (by omega)⟩
        · exact Or.inr ⟨h12, Or.inr (by omega)⟩
  unfold MiddleSecondCases
  rcases hbc with ⟨h11, hbcase⟩ | ⟨h12, hbcase⟩
  · have hzr : z = 3 ∧ dr = 1 := by
      rw [h11] at hr
      omega
    refine Or.inl ⟨h11, hzr.1, hzr.2, ?_⟩
    rcases hbcase with h6 | h15
    · exact Or.inl ⟨by omega, h6, by omega⟩
    · exact Or.inr ⟨by omega, h15, by omega⟩
  · have hzr : (z = 4 ∧ dr = 0) ∨ (z = 5 ∧ dr = 1) := by
      rw [h12] at hr
      omega
    refine Or.inr ⟨h12, hzr, ?_⟩
    rcases hbcase with h7 | h16
    · exact Or.inl ⟨by omega, h7, by omega⟩
    · exact Or.inr ⟨by omega, h16, by omega⟩

#check scalar_middle_second_cases

private theorem middle_second_columns
    (U V R G : Nat → Nat) (K W : Nat)
    (hK : 3 ≤ K) (hW : W = K + 1)
    (hUa : Admissible K U) (hVa : Admissible K V) (hRa : Admissible W R)
    (hUz : carry U K = 0) (hVg : carry V K = 1) (hRz : carry R W = 0)
    (hU0 : U 0 = 7) (hV0 : V 0 = 14)
    (hR1 : R 1 = 11 ∨ R 1 = 12)
    (hG1 : G 1 = 3 ∨ G 1 = 4 ∨ G 1 = 5)
    (hUV : ∀ i, i < K → nextColumns U K i = V i)
    (hVR : ∀ i, i < W → nextColumns V K i = R i)
    (hRG : ∀ i, i < W → nextColumns R W i = G i) :
    MiddleSecondCases (U 1) (V 1) (R 1) (G 1)
      (carry U (K - 2)) (carry R (W - 2)) := by
  obtain ⟨_, hUout, hUemit, hUpen⟩ :=
    nongrowth_front U K hUa (by omega) hUz
  rw [hUV 0 (by omega), hU0, hV0] at hUout
  have hUhigh : carry U (K - 1) = 0 := by omega
  have hUrange : U 1 + carry U (K - 2) < 10 := by omega
  have hUmod : U 1 % 10 = U 1 := Nat.mod_eq_of_lt (by omega)
  have hUmod' : (U 1 + carry U (K - 2)) % 10 = U 1 + carry U (K - 2) :=
    Nat.mod_eq_of_lt hUrange
  rw [hUV 1 (by omega), hUmod, hUmod'] at hUemit
  have hUlinear : V 1 = 2 * U 1 + carry U (K - 2) := by omega
  have hVlow : carry V 1 = 1 := by
    simp only [carry, Nat.add_zero, hV0]
  have hVtwo : carry V 2 = (V 1 + 1) / 10 := by
    change (V 1 + carry V 1) / 10 = _
    rw [hVlow]
  have hVpen := (folded_carry_transition V K 1 (by omega) hVa.2.2.2.1).2
  have hidx : K - 1 - 1 = K - 2 := by omega
  rw [hidx] at hVpen
  have hVemit := next_column_overflow_interior V K 1
    (by decide) (by omega) hVa.2.2.2.1 hVg
  have hlast : K - 1 + 1 = K := by omega
  simp only [Nat.sub_self, hlast, hVtwo, hVg, hVlow, hV0,
    hVpen, hVR 1 (by omega)] at hVemit
  obtain ⟨_, _, hRemit, _⟩ := nongrowth_front R W hRa (by omega) hRz
  rw [hRG 1 (by omega)] at hRemit
  exact scalar_middle_second_cases (U 1) (V 1) (R 1) (G 1)
    (carry U (K - 2)) (carry V (K - 2)) (carry R (W - 2))
    (hVa.2.2.1 1 (by omega))
    (carry_bounded U K hUa.2.2.1 (K - 2) (by omega))
    (carry_bounded V K hVa.2.2.1 (K - 2) (by omega))
    (carry_bounded R W hRa.2.2.1 (W - 2) (by omega))
    hR1 hG1 hUlinear hVemit hRemit

#check middle_second_columns

theorem full_leaf_middle_second_clock010_prefix_pairs
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) ∧
    (columnSum e L 0 = 2 → columnSum e L 1 = 4 →
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) ∧
    ((columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 3 ∨ columnSum g W 1 = 4 ∨ columnSum g W 1 = 5)) →
      ∃ (u v r : Nat → Nat) (K : Nat),
        3 ≤ K ∧ W = K + 1 ∧
        Canonical (orbit 196 (t - 6)) u K ∧
        Canonical (orbit 196 (t - 5)) v K ∧
        Canonical (orbit 196 (t - 4)) r W ∧
        carry (columnSum u K) K = 0 ∧
        carry (columnSum v K) K = 1 ∧
        carry (columnSum r W) W = 0 ∧
        columnSum u K 0 = 7 ∧ columnSum v K 0 = 14 ∧ columnSum r W 0 = 5 ∧
        (columnSum r W 1 = 11 ∨ columnSum r W 1 = 12) ∧
        (∀ i, i < K →
          nextColumns (columnSum u K) K i = columnSum v K i) ∧
        (∀ i, i < W →
          nextColumns (columnSum v K) K i = columnSum r W i) ∧
        (∀ i, i < W →
          nextColumns (columnSum r W) W i = columnSum g W i) ∧
        MiddleSecondCases (columnSum u K 1) (columnSum v K 1)
          (columnSum r W 1) (columnSum g W 1)
          (carry (columnSum u K) (K - 2)) (carry (columnSum r W) (W - 2))) := by
  obtain ⟨hheads, hforward, hhistory⟩ :=
    full_leaf_middle_second_clock010 t L W d e g
      ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine
  refine ⟨hheads, hforward, ?_⟩
  intro hguard
  obtain ⟨u, v, r, K, hK, hW, hu, hv, hr, hUz, hVg, hRz,
    hU0, hV0, hR0, hR1, hUV, hVR, hRG⟩ := hhistory hguard
  have hUa := NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) u K hu
  have hVa := NormalizationBridge.canonical_admissible (orbit 196 (t - 5)) v K hv
  have hRa := NormalizationBridge.canonical_admissible (orbit 196 (t - 4)) r W hr
  have hjoined := middle_second_columns
    (columnSum u K) (columnSum v K) (columnSum r W) (columnSum g W) K W
    hK hW hUa hVa hRa hUz hVg hRz hU0 hV0 hR1 hguard.2 hUV hVR hRG
  exact ⟨u, v, r, K, hK, hW, hu, hv, hr, hUz, hVg, hRz,
    hU0, hV0, hR0, hR1, hUV, hVR, hRG, hjoined⟩

#print axioms full_leaf_middle_second_clock010_prefix_pairs


/-! SOURCE_ONLY_UNCOMPILED extension.
The remaining outer11/second0-or2 branch is split using the SAME actual
three predecessors. The000 branch reuses the original accepted residual,
while the010 branch retains four joined second-column/deeper-carry tuples.
No head branch is asserted impossible or reachable. -/

/-- Four joined tuples for the actual010 history, in the order
(U1,V1,R1,G1,carryU(K-2)). The separate physical conclusion keeps carryR(W-2)=0. -/
def ZeroTwoGrowingCases (a b c z du : Nat) : Prop :=
  (c = 10 ∧ z = 0 ∧
    ((a = 2 ∧ b = 5 ∧ du = 1) ∨
     (a = 7 ∧ b = 14 ∧ du = 0))) ∨
  (c = 11 ∧ z = 2 ∧
    ((a = 3 ∧ b = 6 ∧ du = 0) ∨
     (a = 7 ∧ b = 15 ∧ du = 1)))

/-- The complete000/010 alternatives for the same U,V,R,G rows.
The000 residual is the existing owner92 theorem transported through the
three actual finite-column edges; the010 alternatives retain both widths. -/
def ZeroTwoHistoryCases (t : Nat) (u U V R G : Nat → Nat) (K W : Nat) : Prop :=
  (carry V K = 0 ∧ W = K ∧
    U 0 = 1 ∧ V 0 = 2 ∧ U 1 = 7 ∧ V 1 = 15 ∧
    carry U (K - 2) = 1 ∧
    ((G 1 = 0 ∧ R 1 = 10 ∧ carry V (K - 2) = 0 ∧
      (U 2 = 10 ∨ U 2 = 11) ∧
      G 2 ∈ [4,5,6,7,10,13,14,15,16] ∧
      5 ≤ K ∧ (U 2 = 11 → 4 ≤ U 3)) ∨
     (G 1 = 2 ∧ R 1 = 11 ∧ carry V (K - 2) = 1 ∧
      4 ≤ K ∧ U 2 = 15 ∧ U 3 ∈ [10,11,14] ∧ G 2 = 7 ∧
      ∃ (p : Nat → Nat) (P : Nat),
        Canonical (orbit 196 (t - 7)) p P ∧
        step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
        Canonical (step (orbit 196 (t - 7))) u K ∧
        (∀ i, i < K →
          nextColumns (columnSum p P) P i = U i) ∧
        P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
          (columnSum p P) P K (U 3)))) ∨
  (carry V K = 1 ∧ W = K + 1 ∧
    U 0 = 7 ∧ V 0 = 14 ∧
    ZeroTwoGrowingCases (U 1) (V 1) (R 1) (G 1) (carry U (K - 2)))

private theorem nongrowth_second_at_least_ten
    (b p a : Nat) (hb : b ≤ 18) (hp : p ≤ 1)
    (hhigh : (b + p) / 10 = 1)
    (hemit : a = b % 10 + (b + p) % 10)
    (ha : 10 ≤ a) :
    15 ≤ b := by
  have hhi := Nat.mod_add_div (b + p) 10
  rw [hhigh] at hhi
  by_cases hb10 : 10 ≤ b
  · have hq : b / 10 = 1 := by omega
    have hlo := Nat.mod_add_div b 10
    rw [hq] at hlo
    omega
  · have hmod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hemit
    omega

#check nongrowth_second_at_least_ten

private theorem scalar_zero_two_growing_cases
    (a b c z du dv dr : Nat)
    (hb : b ≤ 18) (hdu : du ≤ 1) (hdv : dv ≤ 1) (hdr : dr ≤ 1)
    (hc : c = 10 ∨ c = 11) (hz : z = 0 ∨ z = 2)
    (hu : b = 2 * a + du)
    (hv : c + 10 * ((b + 1) / 10 + 1) = b + 14 + 1 + (b + dv) / 10)
    (hr : z = c % 10 + (c + dr) % 10) :
    ZeroTwoGrowingCases a b c z du := by
  have hbc : (c = 10 ∧ (b = 5 ∨ b = 14)) ∨
      (c = 11 ∧ (b = 6 ∨ b = 15)) := by
    by_cases h8 : b ≤ 8
    · have hq1 : (b + 1) / 10 = 0 := by omega
      have hq2 : (b + dv) / 10 = 0 := by omega
      rw [hq1, hq2] at hv
      rcases hc with h10 | h11
      · exact Or.inl ⟨h10, Or.inl (by omega)⟩
      · exact Or.inr ⟨h11, Or.inl (by omega)⟩
    · by_cases h9 : b = 9
      · have hq1 : (b + 1) / 10 = 1 := by omega
        have hq2 : (b + dv) / 10 ≤ 1 := by omega
        rw [hq1] at hv
        rcases hc with h10 | h11 <;> omega
      · have hq1 : (b + 1) / 10 = 1 := by omega
        have hq2 : (b + dv) / 10 = 1 := by omega
        rw [hq1, hq2] at hv
        rcases hc with h10 | h11
        · exact Or.inl ⟨h10, Or.inr (by omega)⟩
        · exact Or.inr ⟨h11, Or.inr (by omega)⟩
  unfold ZeroTwoGrowingCases
  rcases hbc with ⟨h10, hbcase⟩ | ⟨h11, hbcase⟩
  · have hzero : z = 0 := by
      rw [h10] at hr
      omega
    refine Or.inl ⟨h10, hzero, ?_⟩
    rcases hbcase with h5 | h14
    · exact Or.inl ⟨by omega, h5, by omega⟩
    · exact Or.inr ⟨by omega, h14, by omega⟩
  · have htwo : z = 2 := by
      rw [h11] at hr
      omega
    refine Or.inr ⟨h11, htwo, ?_⟩
    rcases hbcase with h6 | h15
    · exact Or.inl ⟨by omega, h6, by omega⟩
    · exact Or.inr ⟨by omega, h15, by omega⟩

#check scalar_zero_two_growing_cases

private theorem zero_two_growing_columns
    (U V R G : Nat → Nat) (K W : Nat)
    (hK : 3 ≤ K) (hW : W = K + 1)
    (hUa : Admissible K U) (hVa : Admissible K V) (hRa : Admissible W R)
    (hUz : carry U K = 0) (hVg : carry V K = 1) (hRz : carry R W = 0)
    (hU0 : U 0 = 7) (hV0 : V 0 = 14)
    (hR1 : R 1 = 10 ∨ R 1 = 11)
    (hG1 : G 1 = 0 ∨ G 1 = 2)
    (hUV : ∀ i, i < K → nextColumns U K i = V i)
    (hVR : ∀ i, i < W → nextColumns V K i = R i)
    (hRG : ∀ i, i < W → nextColumns R W i = G i) :
    ZeroTwoGrowingCases (U 1) (V 1) (R 1) (G 1)
      (carry U (K - 2)) := by
  obtain ⟨_, hUout, hUemit, hUpen⟩ :=
    nongrowth_front U K hUa (by omega) hUz
  rw [hUV 0 (by omega), hU0, hV0] at hUout
  have hUhigh : carry U (K - 1) = 0 := by omega
  have hUrange : U 1 + carry U (K - 2) < 10 := by omega
  have hUmod : U 1 % 10 = U 1 := Nat.mod_eq_of_lt (by omega)
  have hUmod' : (U 1 + carry U (K - 2)) % 10 = U 1 + carry U (K - 2) :=
    Nat.mod_eq_of_lt hUrange
  rw [hUV 1 (by omega), hUmod, hUmod'] at hUemit
  have hUlinear : V 1 = 2 * U 1 + carry U (K - 2) := by omega
  have hVlow : carry V 1 = 1 := by
    simp only [carry, Nat.add_zero, hV0]
  have hVtwo : carry V 2 = (V 1 + 1) / 10 := by
    change (V 1 + carry V 1) / 10 = _
    rw [hVlow]
  have hVpen := (folded_carry_transition V K 1 (by omega) hVa.2.2.2.1).2
  have hidx : K - 1 - 1 = K - 2 := by omega
  rw [hidx] at hVpen
  have hVemit := next_column_overflow_interior V K 1
    (by decide) (by omega) hVa.2.2.2.1 hVg
  have hlast : K - 1 + 1 = K := by omega
  simp only [Nat.sub_self, hlast, hVtwo, hVg, hVlow, hV0,
    hVpen, hVR 1 (by omega)] at hVemit
  obtain ⟨_, _, hRemit, _⟩ := nongrowth_front R W hRa (by omega) hRz
  rw [hRG 1 (by omega)] at hRemit
  exact scalar_zero_two_growing_cases (U 1) (V 1) (R 1) (G 1)
    (carry U (K - 2)) (carry V (K - 2)) (carry R (W - 2))
    (hVa.2.2.1 1 (by omega))
    (carry_bounded U K hUa.2.2.1 (K - 2) (by omega))
    (carry_bounded V K hVa.2.2.1 (K - 2) (by omega))
    (carry_bounded R W hRa.2.2.1 (W - 2) (by omega))
    hR1 hG1 hUlinear hVemit hRemit

#check zero_two_growing_columns

private theorem actual_three_zero_zero_two_residual
    (t W : Nat) (g u : Nat → Nat)
    (ht : 110 ≤ t) (hpal : Palindrome (orbit 196 (t + 1)))
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hu : Canonical (orbit 196 (t - 6)) u W) (hW : 3 ≤ W)
    (hUz : carry (columnSum u W) W = 0)
    (hTz : carry (nextColumns (columnSum u W) W) W = 0)
    (hRz : carry (nextColumns (nextColumns (columnSum u W) W) W) W = 0)
    (hagree : ∀ i, i < W →
      nextColumns (nextColumns (nextColumns (columnSum u W) W) W) W i =
        columnSum g W i)
    (hG0 : columnSum g W 0 = 11)
    (hG02 : columnSum g W 1 = 0 ∨ columnSum g W 1 = 2) :
    (columnSum g W 1 = 0 ∧
      columnSum u W 0 = 1 ∧ columnSum u W 1 = 7 ∧
      (columnSum u W 2 = 10 ∨ columnSum u W 2 = 11) ∧
      columnSum g W 2 ∈ [4,5,6,7,10,13,14,15,16]) ∨
    (columnSum g W 1 = 2 ∧
      4 ≤ W ∧ columnSum u W 0 = 1 ∧ columnSum u W 1 = 7 ∧
      columnSum u W 2 = 15 ∧ columnSum u W 3 ∈ [10,11,14] ∧
      columnSum g W 2 = 7 ∧
      ∃ (p : Nat → Nat) (P : Nat),
        Canonical (orbit 196 (t - 7)) p P ∧
        step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
        Canonical (step (orbit 196 (t - 7))) u W ∧
        (∀ i, i < W →
          nextColumns (columnSum p P) P i = columnSum u W i) ∧
        P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
          (columnSum p P) P W (columnSum u W 3)) := by
  let U : Nat → Nat := columnSum u W
  let S : Nat → Nat :=
    P196.Actual196NongrowthAdjacency.OuterElevenSupport.Q U W
  have hSg : ∀ i, i < W → S i = columnSum g W i := hagree
  have hS0 : S 0 = 11 := (hSg 0 (by omega)).trans hG0
  have hScarry : carry S W = 1 :=
    (carry_congr_upto S (columnSum g W) W hSg W (Nat.le_refl _)).trans hgrow
  have hwidth0 : nextWidth S W = W + 1 := by
    unfold nextWidth
    rw [hScarry]
    rfl
  obtain ⟨f0, hf0, hrep0, hzero0⟩ :=
    next_actual_zero t (t - 3) W g S hg
      (fun i hi => (hSg i hi).symm) (by omega) (by omega) hlater
  rw [hwidth0] at hf0 hrep0 hzero0
  let V0 : Nat → Nat := nextColumns S W
  have hz0 : carry V0 (W + 1) = 0 := hzero0
  have hwidth1 : nextWidth V0 (W + 1) = W + 1 := by
    unfold nextWidth
    rw [hz0]
    rfl
  obtain ⟨f1, hf1, hrep1, hzero1⟩ :=
    next_actual_zero t (t - 3 + 1) (W + 1) f0 V0 hf0
      hrep0 (by omega) (by omega) hlater
  rw [hwidth1] at hf1 hrep1 hzero1
  let V1 : Nat → Nat := nextColumns V0 (W + 1)
  have hz1 : carry V1 (W + 1) = 0 := hzero1
  have hwidth2 : nextWidth V1 (W + 1) = W + 1 := by
    unfold nextWidth
    rw [hz1]
    rfl
  obtain ⟨f2, hf2, hrep2, hzero2⟩ :=
    next_actual_zero t (t - 3 + 1 + 1) (W + 1) f1 V1 hf1
      hrep1 (by omega) (by omega) hlater
  rw [hwidth2] at hf2 hrep2 hzero2
  let V2 : Nat → Nat := nextColumns V1 (W + 1)
  have hz2 : carry V2 (W + 1) = 0 := hzero2
  have hpal7 : Palindrome (orbit 196 (t - 6 + 7)) := by
    rw [show t - 6 + 7 = t + 1 by omega]
    exact hpal
  have hres :=
    P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual.actual196_0001000_residual
      (t - 6) (by omega) u W hu hW hUz hTz hRz hS0 hScarry
      hz0 hz1 hz2 hpal7
  rcases hres with hzero | htwo | hnine
  · rcases hzero with ⟨hz, hU0, hU1, hU2, hG2⟩
    refine Or.inl ⟨(hSg 1 (by omega)).symm.trans hz, hU0, hU1, hU2, ?_⟩
    rw [← hSg 2 (by omega)]
    exact hG2
  · rcases htwo with ⟨hz, hWfour, hU0, hU1, hU2, hU3⟩
    have htime : t - 7 + 1 = t - 6 := by omega
    have horbit := LychrelCertificates.orbit_add 196 (t - 7) 1
    rw [htime] at horbit
    have hstep : step (orbit 196 (t - 7)) = orbit 196 (t - 6) := by
      change orbit (orbit 196 (t - 7)) 1 = orbit 196 (t - 6)
      exact horbit.symm
    obtain ⟨p, P, hp⟩ := canonical_exists
      (orbit 196 (t - 7)) (orbit_positive 196 (by decide) (t - 7))
    have htarget : Canonical (step (orbit 196 (t - 7))) u W := by
      rw [hstep]
      exact hu
    have hpal7steps : Palindrome (step (step (step (step (step (step (step (orbit 196 (t - 6))))))))) := by
      simpa only [
        show t - 6 + 7 = ((((((t - 6 + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        orbit] using hpal7
    have hpal8 : Palindrome (step (step (step (step (step (step (step (step (orbit 196 (t - 7)))))))))) := by
      simpa only [hstep] using hpal7steps
    have hS2 : S 2 = 7 :=
      P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
        (orbit 196 (t - 7)) p u P W hp htarget hW hUz hTz hRz hS0
        hScarry hz0 hz1 hz2 hpal8 hz
    have hprevious : Canonical (orbit 196 (t - 6 - 1)) p P := by
      rw [show t - 6 - 1 = t - 7 by omega]
      exact hp
    have hU3le : columnSum u W 3 ≤ 17 := by
      have hthree := hU3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hthree
      rcases hthree with hten | heleven | hfourteen
      · rw [hten]
        decide
      · rw [heleven]
        decide
      · rw [hfourteen]
        decide
    have hincoming :=
      P196.Direct196Nongrowth.Prefix1715SamePredecessor.actual196_same_predecessor
        (t - 6) p u P W hprevious hu hWfour hU0 hU1 hU2 hU3le
    have hpu := (canonical_step_columns
      (orbit 196 (t - 7)) P W p u hp htarget).2
    exact Or.inr ⟨(hSg 1 (by omega)).symm.trans hz,
      hWfour, hU0, hU1, hU2, hU3, (hSg 2 (by omega)).symm.trans hS2,
      p, P, hp, hstep, htarget, hpu, hincoming⟩
  · have hbad : columnSum g W 1 = 9 := (hSg 1 (by omega)).symm.trans hnine
    rcases hG02 with hzero | htwo <;> omega

#check actual_three_zero_zero_two_residual

/-- The complete original eleven-premise leaf on the SAME tuple.
For outer11 and second0-or2, the actual U,V,R predecessors have either
clock000 with the accepted residual restrictions, or clock010 with four
joined second-column tuples. Every other original head case is retained. -/
theorem full_leaf_zero_two_joined_history
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) ∧
    (columnSum e L 0 = 2 → columnSum e L 1 = 4 →
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) ∧
    ((columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 0 ∨ columnSum g W 1 = 2)) →
      ∃ (u v r : Nat → Nat) (K : Nat),
        3 ≤ K ∧
        Canonical (orbit 196 (t - 6)) u K ∧
        Canonical (orbit 196 (t - 5)) v K ∧
        Canonical (orbit 196 (t - 4)) r W ∧
        carry (columnSum u K) K = 0 ∧
        carry (columnSum r W) W = 0 ∧
        columnSum r W 0 = 5 ∧ carry (columnSum r W) (W - 2) = 0 ∧
        (∀ i, i < K →
          nextColumns (columnSum u K) K i = columnSum v K i) ∧
        (∀ i, i < W →
          nextColumns (columnSum v K) K i = columnSum r W i) ∧
        (∀ i, i < W →
          nextColumns (columnSum r W) W i = columnSum g W i) ∧
        ZeroTwoHistoryCases t u (columnSum u K) (columnSum v K)
          (columnSum r W) (columnSum g W) K W) := by
  obtain ⟨hheads, hforward, r, R, hr, hR, hcases, hforced⟩ :=
    full_leaf_predecessor_refinement t L W d e g
      ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine
  refine ⟨hheads, hforward, ?_⟩
  rintro ⟨hG0, hG02⟩
  let A := columnSum r R
  change PredecessorCases A R g W at hcases
  have hAz : carry A R = 0 := hforced (Or.inl hG0)
  rcases hcases with ⟨hA1b, hAdeeper, hAG, hbranches⟩
  have hAd : W = R ∧ A 0 = 5 ∧ carry A (R - 2) = 0 ∧
      ((columnSum g W 1 = 0 ∧ A 1 = 10) ∨
       (columnSum g W 1 = 2 ∧ A 1 = 11)) := by
    rcases hbranches with hz | ho
    · rcases hz with ⟨_, hWR, hA0, _, _, _, _, _, hx⟩
      rcases hx with hx | hx
      · have hbad := hx.1
        omega
      · rcases hx with ⟨_, _, hy⟩
        rcases hy with hy | hy
        · rcases hy with ⟨_, _, hbad⟩
          omega
        · rcases hy with ⟨hlo, heq⟩
          refine ⟨hWR, hA0, ?_, ?_⟩
          · rcases hG02 with hz | ht <;> omega
          · rcases hG02 with hz | ht
            · exact Or.inl ⟨hz, by omega⟩
            · exact Or.inr ⟨ht, by omega⟩
    · have hbad := ho.1
      omega
  obtain ⟨hWR, hA0, hAdeep0, hA02⟩ := hAd
  subst R
  have hAten : columnSum g W 1 = 0 → A 1 = 10 := by
    intro hz
    rcases hA02 with ⟨_, ha⟩ | ⟨hbad, _⟩
    · exact ha
    · omega
  have hAeleven : columnSum g W 1 = 2 → A 1 = 11 := by
    intro ht
    rcases hA02 with ⟨hbad, _⟩ | ⟨_, ha⟩
    · omega
    · exact ha
  have hA1 : A 1 = 10 ∨ A 1 = 11 := by
    rcases hA02 with hz | ht
    · exact Or.inl hz.2
    · exact Or.inr ht.2
  obtain ⟨v, V, hv, hVlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 5)
  have hV : 3 ≤ V := by omega
  have hrstep : Canonical (step (orbit 196 (t - 5))) r W := by
    change Canonical (orbit 196 (t - 5 + 1)) r W
    rw [show t - 5 + 1 = t - 4 by omega]
    exact hr
  obtain ⟨hVW, hBA⟩ := canonical_step_columns
    (orbit 196 (t - 5)) V W v r hv hrstep
  let B := columnSum v V
  change nextWidth B V = W at hVW
  have hBad : Admissible V B :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 5)) v V hv
  have hBhead : nextColumns B V 0 = 5 := (hBA 0 (by omega)).trans hA0
  have hBsecond : nextColumns B V 1 = A 1 := hBA 1 (by omega)
  obtain ⟨u, U, hu, hUlower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 6)
  have hU : 3 ≤ U := by omega
  have hvstep : Canonical (step (orbit 196 (t - 6))) v V := by
    change Canonical (orbit 196 (t - 6 + 1)) v V
    rw [show t - 6 + 1 = t - 5 by omega]
    exact hv
  obtain ⟨hUV, hCB⟩ := canonical_step_columns
    (orbit 196 (t - 6)) U V u v hu hvstep
  let C := columnSum u U
  change nextWidth C U = V at hUV
  have hCad : Admissible U C :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) u U hu
  rcases actual_overflow_cases v V hv.2.1 with hBz | hBgrow
  · change carry B V = 0 at hBz
    have hVW' : V = W := by
      simpa only [nextWidth, hBz, if_true] using hVW
    rw [hVW'] at hUV
    subst V
    obtain ⟨_, hBout, hBemit, hBpen⟩ :=
      nongrowth_front B W hBad (by omega) hBz
    have hBhigh := carry_bounded B W hBad.2.2.1 (W - 1) (by omega)
    have hBdeep := carry_bounded B W hBad.2.2.1 (W - 2) (by omega)
    have hB1b := hBad.2.2.1 1 (by omega)
    have hB0 : B 0 = 2 := by omega
    have hBhigh1 : carry B (W - 1) = 1 := by omega
    have hBlarge : 15 ≤ B 1 :=
      nongrowth_second_at_least_ten (B 1) (carry B (W - 2)) (A 1)
        hB1b hBdeep (hBpen.symm.trans hBhigh1)
        (hBsecond.symm.trans hBemit) (by rcases hA1 with ha | ha <;> omega)
    have hChead : nextColumns C U 0 = 2 := (hCB 0 (by omega)).trans hB0
    have hCsecond : nextColumns C U 1 = B 1 := hCB 1 (by omega)
    have hCz : carry C U = 0 := by
      rcases actual_overflow_cases u U hu.2.1 with hz | ho
      · exact hz
      · have hbound := growth_small_head_second_bound C U hCad (by omega) ho
          (by rw [hChead]; decide)
        rw [hChead, hCsecond] at hbound
        omega
    have hUW : U = W := by
      simpa only [nextWidth, hCz, if_true] using hUV
    subst U
    have hTz : carry (nextColumns C W) W = 0 :=
      (carry_congr_upto _ _ W hCB W (Nat.le_refl W)).trans hBz
    have hCA : ∀ i, i < W →
        nextColumns (nextColumns C W) W i = A i := by
      intro i hi
      exact (nongrowth_columns_congr (nextColumns C W) B W hTz hBz hCB i hi).trans
        (hBA i hi)
    have hRz : carry (nextColumns (nextColumns C W) W) W = 0 :=
      (carry_congr_upto _ _ W hCA W (Nat.le_refl W)).trans hAz
    have hCG : ∀ i, i < W →
        nextColumns (nextColumns (nextColumns C W) W) W i = columnSum g W i := by
      intro i hi
      exact (nongrowth_columns_congr (nextColumns (nextColumns C W) W) A W
        hRz hAz hCA i hi).trans (hAG i hi)
    have hdata := actual_three_zero_zero_two_residual t W g u
      ht hpal hg hgrow hlater hu (by omega) hCz hTz hRz hCG hG0 hG02
    have hC0 : C 0 = 1 := by
      rcases hdata with hz | ht
      · exact hz.2.1
      · exact ht.2.2.1
    have hC1 : C 1 = 7 := by
      rcases hdata with hz | ht
      · exact hz.2.2.1
      · exact ht.2.2.2.1
    have hCdeep := carry_bounded C W hCad.2.2.1 (W - 2) (by omega)
    have hCemit := (nongrowth_front C W hCad (by omega) hCz).2.2.1
    rw [hCB 1 (by omega), hC1] at hCemit
    have hB1 : B 1 = 15 := by omega
    have hCdeep1 : carry C (W - 2) = 1 := by
      have hscalar (c : Nat) (hc : c ≤ 1)
          (he : 15 = 7 % 10 + (7 + c) % 10) : c = 1 := by omega
      exact hscalar _ hCdeep (hB1.symm.trans hCemit)
    rw [hBA 1 (by omega), hB1] at hBemit
    refine ⟨u, v, r, W, by omega, hu, hv, hr, hCz, hAz, hA0, hAdeep0,
      hCB, hBA, hAG, ?_⟩
    unfold ZeroTwoHistoryCases
    refine Or.inl ⟨hBz, rfl, hC0, hB0, hC1, hB1, hCdeep1, ?_⟩
    rcases hdata with hz | ht
    · rcases hz with ⟨hzero, _, _, hU2, hG2⟩
      have ha10 := hAten hzero
      have hWfive : 5 ≤ W := by
        rcases hU2 with hten | heleven
        · exact DecimalPrefixObstruction.prefix_width_ge_five C W 1 7 10
            hCad ⟨hV, hC0, hC1, hten⟩ (by decide) (by decide)
        · exact DecimalPrefixObstruction.prefix_width_ge_five C W 1 7 11
            hCad ⟨hV, hC0, hC1, heleven⟩ (by decide) (by decide)
      have hUfour : C 2 = 11 → 4 ≤ C 3 := by
        intro heleven
        have htime : t - 7 + 1 = t - 6 := by omega
        have horbit := LychrelCertificates.orbit_add 196 (t - 7) 1
        rw [htime] at horbit
        have hstep : step (orbit 196 (t - 7)) = orbit 196 (t - 6) := by
          change orbit (orbit 196 (t - 7)) 1 = orbit 196 (t - 6)
          exact horbit.symm
        obtain ⟨p, P, hp⟩ := canonical_exists
          (orbit 196 (t - 7)) (orbit_positive 196 (by decide) (t - 7))
        have htarget : Canonical (step (orbit 196 (t - 7))) u W := by
          rw [hstep]
          exact hu
        exact P196.Actual196NongrowthAdjacency.Incoming1711FourthLower.canonical_output_fourth_ge_four
          (orbit 196 (t - 7)) p u P W hp htarget hV hC0 hC1 heleven
      have hBdeep0 : carry B (W - 2) = 0 := by
        have hscalar (b : Nat) (hb : b ≤ 1)
            (he : 10 = 15 % 10 + (15 + b) % 10) : b = 0 := by omega
        exact hscalar _ hBdeep (ha10.symm.trans hBemit)
      exact Or.inl ⟨hzero, ha10, hBdeep0, hU2, hG2, hWfive, hUfour⟩
    · rcases ht with ⟨htwo, hWfour, _, _, hU2, hU3, hG2, hincoming⟩
      have ha11 := hAeleven htwo
      have hBdeep1 : carry B (W - 2) = 1 := by
        have hscalar (b : Nat) (hb : b ≤ 1)
            (he : 11 = 15 % 10 + (15 + b) % 10) : b = 1 := by omega
        exact hscalar _ hBdeep (ha11.symm.trans hBemit)
      exact Or.inr ⟨htwo, ha11, hBdeep1, hWfour, hU2, hU3, hG2, hincoming⟩
  · change carry B V = 1 at hBgrow
    have hBhigh := carry_bounded B V hBad.2.2.1 (V - 1) (by omega)
    have hB0bound := hBad.2.2.1 0 (by omega)
    have hBlo : carry B 1 = B 0 / 10 := by simp only [carry, Nat.add_zero]
    have hBlast := (folded_carry_transition B V 0 (by omega) hBad.2.2.2.1).2
    simp only [Nat.sub_zero, hBgrow] at hBlast
    have hBout := next_column_overflow_outer B V (by omega) hBgrow
    rw [hBhead, hBlo] at hBout
    have hB0 : B 0 = 14 := by omega
    have hWV : W = V + 1 := by
      simpa only [nextWidth, hBgrow, Nat.one_ne_zero, if_false] using hVW.symm
    have hChead : nextColumns C U 0 = 14 := (hCB 0 (by omega)).trans hB0
    have hCz : carry C U = 0 := by
      rcases actual_overflow_cases u U hu.2.1 with hz | ho
      · exact hz
      · have hC0bound := hCad.2.2.1 0 (by omega)
        have hClo : carry C 1 = C 0 / 10 := by simp only [carry, Nat.add_zero]
        have hCout := next_column_overflow_outer C U (by omega) ho
        rw [hChead, hClo] at hCout
        omega
    have hUV' : U = V := by
      simpa only [nextWidth, hCz, if_true] using hUV
    subst U
    have hCout := (nongrowth_front C V hCad (by omega) hCz).2.1
    have hChigh := carry_bounded C V hCad.2.2.1 (V - 1) (by omega)
    have hC0 : C 0 = 7 := by omega
    have hAad : Admissible W A :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 4)) r W hr
    have hfour := zero_two_growing_columns C B A (columnSum g W) V W hV hWV
      hCad hBad hAad hCz hBgrow hAz hC0 hB0 hA1 hG02 hCB hBA hAG
    refine ⟨u, v, r, V, hV, hu, hv, hr, hCz, hAz, hA0, hAdeep0,
      hCB, hBA, hAG, ?_⟩
    exact Or.inr ⟨hBgrow, hWV, hC0, hB0, hfour⟩

#print axioms full_leaf_zero_two_joined_history
end Direct196Nongrowth.K3NotNineHighSecondAncestry
