import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupportScalar
import P196.Prefixes.DecimalPair.AllWidth.Obstructions

/-! Extremal one-step outer-one rigidity. The original numerical predecessor,
its actual recursive carries, and every short width are retained.
This source is a pending proof attempt, not a P196 decision. -/
namespace P196.Direct196Nongrowth.OuterOneExtremal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOneSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem scalar_extremal_coordinates (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1)
    (he : scalarFirst x c = scalarSecond x c u + 2) :
    c = 0 ∧ u = 0 ∧ 10 ≤ x ∧ x = scalarFirst x c + 8 := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · unfold scalarFirst scalarSecond at he
    unfold scalarFirst
    simp only [Nat.add_zero] at he ⊢
    by_cases hsmall : x < 9
    · omega
    · by_cases hnine : x = 9
      · omega
      · have hten : 10 ≤ x := by omega
        have hm : x % 10 = x - 10 := by omega
        have hm1 : (x + 1) % 10 = x - 9 := by omega
        have hd : x / 10 = 1 := by omega
        rw [hm, hm1, hd] at he
        refine ⟨True.intro, ?_, hten, ?_⟩
        · omega
        · rw [hm1, hd]
          omega
  · unfold scalarFirst scalarSecond at he
    have hd : (x + 1) / 10 ≤ 1 := by omega
    omega

theorem overflow_extremal_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 1)
    (hext : nextColumns q L 1 = nextColumns q L 2 + 2) :
    7 ≤ L ∧ q 0 = 10 ∧ q 1 = nextColumns q L 1 + 8 ∧ q 2 = 9 ∧
      carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (L-2) = 0 ∧ carry q (L-3) = 0 ∧
      9 ≤ nextColumns q L 3 := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0pos := ha.2.1
  have hq0b := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hq1b := ha.2.2.1 1 (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have hidx1 : L-1-1 = L-2 := by omega
  rw [hidx1] at ht1 hd1
  change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
  rw [hq0] at hd0
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  have hdelay0 : extended q L (L-1) = carry q (L-1) := by omega
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [hc1, hdelay0, ht1] at he1
  have hfirst : nextColumns q L 1 = scalarFirst (q 1) (carry q (L-2)) := by
    simpa only [scalarFirst] using he1
  have he2 : nextColumns q L 2 =
      extended q L 2 + extended q L (L-2) := by
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    rw [show L+1-1-2 = L-2 by omega]
  have hsecond : nextColumns q L 2 =
      scalarSecond (q 1) (carry q (L-2)) (extended q L 2) := by
    simpa only [scalarSecond, hd1] using he2
  have heq : scalarFirst (q 1) (carry q (L-2)) =
      scalarSecond (q 1) (carry q (L-2)) (extended q L 2) + 2 := by
    rw [← hfirst, ← hsecond]
    exact hext
  have hs := scalar_extremal_coordinates (q 1) (carry q (L-2))
    (extended q L 2) hq1b hb2 heq
  have hback2 : carry q (L-2) = 0 := hs.1
  have hzero : extended q L 2 = 0 := hs.2.1
  have hq1lo : 10 ≤ q 1 := hs.2.2.1
  have hq1 : q 1 = nextColumns q L 1 + 8 := by
    rw [hfirst]
    exact hs.2.2.2
  have hL3 : 3 ≤ L := by
    by_cases h : 3 ≤ L
    · exact h
    · have hi : ¬ 2 < L := by omega
      have hone : extended q L 2 = 1 := by simp [extended, hi, hg]
      omega
  have hi2 : 2 < L := by omega
  have hc2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hc1]
    omega
  have hz2 : (q 2 + 1) % 10 = 0 := by
    simpa only [extended, if_pos hi2, output, hc2] using hzero
  have hq2b := ha.2.2.1 2 hi2
  have hq2 : q 2 = 9 := by
    have hsplit := Nat.mod_add_div (q 2 + 1) 10
    have hbound : (q 2 + 1) / 10 ≤ 1 := by omega
    have hcases : (q 2 + 1) / 10 = 0 ∨ (q 2 + 1) / 10 = 1 := by omega
    rcases hcases with hzero | hone <;> omega
  have hc3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hc2]
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have ht2 := (folded_carry_transition q L 2 hi2 ha.2.2.2.1).2
  have hidx2 : L-1-2 = L-3 := by omega
  rw [hidx2, hback2, hq2] at ht2
  have hback3 : carry q (L-3) = 0 := by omega
  have hwide : 7 ≤ L := by
    by_cases h : 7 ≤ L
    · exact h
    · have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
      rcases hcases with h3 | h4 | h5 | h6
      · have hidx : L-2 = 1 := by omega
        rw [hidx, hc1] at hback2
        omega
      · have hidx : L-2 = 2 := by omega
        rw [hidx, hc2] at hback2
        omega
      · have hidx : L-2 = 3 := by omega
        rw [hidx, hc3] at hback2
        omega
      · have hidx : L-3 = 3 := by omega
        rw [hidx, hc3] at hback3
        omega
  have hd2 := folded_delay_update q L 2 hi2 ha.2.2.2.1
  rw [hidx2] at hd2
  change extended q L (L-3) = (q 2 + carry q (L-3)) % 10 at hd2
  have hhigh : extended q L (L-3) = 9 := by
    rw [hq2, hback3] at hd2
    exact hd2
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  rw [hhigh] at he3
  have hthird : 9 ≤ nextColumns q L 3 := by omega
  exact ⟨hwide,hq0,hq1,hq2,hc1,hc2,hc3,hback2,hback3,hthird⟩

theorem output_extremal_rigidity (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1)
    (hext : nextColumns q L 1 = nextColumns q L 2 + 2) :
    8 ≤ nextWidth q L ∧ 9 ≤ nextColumns q L 3 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have ho := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
    omega
  · have hg : carry q L = 1 := by omega
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
    have hs := overflow_extremal_source q L ha (by omega) hg h0 hext
    exact ⟨by omega, hs.2.2.2.2.2.2.2.2.2⟩

theorem canonical_extremal_rigidity
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1)
    (hext : columnSum e N 1 = columnSum e N 2 + 2) :
    8 ≤ N ∧ 9 ≤ columnSum e N 3 := by
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f,hf,hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q W) N hf htarget
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hzero : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega), h0]
  have hequal : nextColumns q W 1 = nextColumns q W 2 + 2 := by
    rw [hagree 1 (by omega), hagree 2 (by omega)]
    exact hext
  have hs := output_extremal_rigidity q W ha (by omega) hzero hequal
  have hwide : 8 ≤ N := by omega
  refine ⟨hwide, ?_⟩
  rw [← hagree 3 (by omega)]
  exact hs.2

theorem numeric_after_one_extremal
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 1)
    (hext : columnSum d L 1 = columnSum d L 2 + 2) :
    8 ≤ L ∧ 9 ≤ columnSum d L 3 := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  obtain ⟨e,W,hsource⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← he]
    exact hd
  exact canonical_extremal_rigidity (orbit n (t-1)) e d W L
    hsource htarget hL h0 hext

theorem actual196_extremal
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 1)
    (hext : columnSum d L 1 = columnSum d L 2 + 2) :
    8 ≤ L ∧ 9 ≤ columnSum d L 3 :=
  numeric_after_one_extremal 196 t (by decide) ht d L hd hL h0 hext

#print axioms scalar_extremal_coordinates
#print axioms overflow_extremal_source
#print axioms output_extremal_rigidity
#print axioms canonical_extremal_rigidity
#print axioms numeric_after_one_extremal
#print axioms actual196_extremal
end P196.Direct196Nongrowth.OuterOneExtremal
