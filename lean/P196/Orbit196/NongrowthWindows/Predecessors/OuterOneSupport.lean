import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupportWitness
import P196.Prefixes.DecimalPair.AllWidth.Obstructions

/-! Complete one-step outer-one support with the original physical carries.
The lower inequality was first isolated by researcher10; the full scalar
representation supplies additional restrictions and constructive exactness.
No first-palindrome timing or actual196 occurrence is asserted. -/
namespace P196.Direct196Nongrowth.OuterOneSupport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem overflow_scalar_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 1) :
    ∃ x c u : Nat, x ≤ 18 ∧ c ≤ 1 ∧ u < 10 ∧
      nextColumns q L 1 = scalarFirst x c ∧
      nextColumns q L 2 = scalarSecond x c u := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0pos := ha.2.1
  have hq0bound := ha.2.2.1 0 ha.1
  have hq0 : q 0 = 10 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0]
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  have hidx : L-1-1 = L-2 := by omega
  rw [hidx] at ht1 hd1
  change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
  rw [hq0] at hd0
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  have hdelay0 : extended q L (L-1) = carry q (L-1) := by omega
  rw [hc1, hdelay0, ht1] at he1
  have he2 : nextColumns q L 2 =
      extended q L 2 + extended q L (L-2) := by
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    rw [show L+1-1-2 = L-2 by omega]
  have hu : extended q L 2 < 10 := by
    by_cases hi : 2 < L
    · simp only [extended, if_pos hi]
      have hb := output_bounded q 2
      omega
    · simp [extended, hi, hg]
  refine ⟨q 1, carry q (L-2), extended q L 2, hq1, hb2, hu, ?_, ?_⟩
  · simpa only [scalarFirst] using he1
  · simpa only [scalarSecond, hd1] using he2

theorem output_support (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) :
    Support (nextColumns q L 1) (nextColumns q L 2) := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have houter := DecimalPrefixObstruction.no_overflow_outer_ge_two q L ha hz
    omega
  · have hg : carry q L = 1 := by omega
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
    obtain ⟨x,c,u,hx,hc,hu,hfirst,hsecond⟩ :=
      overflow_scalar_coordinates q L ha (by omega) hg h0
    rw [hfirst, hsecond]
    exact scalar_sound x c u hx hc hu

theorem canonical_output_support
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 3 ≤ N) (h0 : columnSum e N 0 = 1) :
    Support (columnSum e N 1) (columnSum e N 2) := by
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
  have hs := output_support q W ha (by omega) hzero
  rw [hagree 1 (by omega), hagree 2 (by omega)] at hs
  exact hs

theorem numeric_after_one_support
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 1) :
    Support (columnSum d L 1) (columnSum d L 2) := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  obtain ⟨e,W,hsource⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← he]
    exact hd
  exact canonical_output_support (orbit n (t-1)) e d W L hsource htarget hL h0

theorem actual196_prefix_support
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (h0 : columnSum d L 0 = 1) :
    Support (columnSum d L 1) (columnSum d L 2) :=
  numeric_after_one_support 196 t (by decide) ht d L hd hL h0

/-- Every retained pair occurs after one ordinary step from a positive
seven-digit canonical source. No earlier ancestry is asserted. -/
theorem support_iff_seven_digit_witness (a b : Nat) :
    Support a b ↔
    ∃ n d e, 0 < n ∧ Canonical n d 7 ∧ Canonical (step n) e 8 ∧
      columnSum e 8 0 = 1 ∧ columnSum e 8 1 = a ∧ columnSum e 8 2 = b := by
  constructor
  · intro h
    obtain ⟨x,c,u,hx,hc,hu,ha,hb⟩ := scalar_complete a b h
    obtain ⟨n,d,e,hn,hd,he,h0,h1,h2⟩ := scalar_numeric_witness x c u hx hc hu
    exact ⟨n,d,e,hn,hd,he,h0,h1.trans ha.symm,h2.trans hb.symm⟩
  · rintro ⟨n,d,e,_hn,hd,he,h0,h1,h2⟩
    have hs := canonical_output_support n d e 7 8 hd he (by decide) h0
    rwa [h1,h2] at hs

/-- Exact support over all ordinary positive predecessors and all canonical
target widths at least three. Canonical digits stay tied to the same step. -/
theorem support_iff_one_step (a b : Nat) :
    Support a b ↔
    ∃ n d e W N, 0 < n ∧ Canonical n d W ∧ Canonical (step n) e N ∧
      3 ≤ N ∧ columnSum e N 0 = 1 ∧ columnSum e N 1 = a ∧
      columnSum e N 2 = b := by
  constructor
  · intro h
    obtain ⟨n,d,e,hn,hd,he,h0,h1,h2⟩ :=
      (support_iff_seven_digit_witness a b).mp h
    exact ⟨n,d,e,7,8,hn,hd,he,by decide,h0,h1,h2⟩
  · rintro ⟨n,d,e,W,N,_hn,hd,he,hN,h0,h1,h2⟩
    have hs := canonical_output_support n d e W N hd he hN h0
    rwa [h1,h2] at hs

#print axioms support_iff_seven_digit_witness
#print axioms support_iff_one_step
#print axioms overflow_scalar_coordinates
#print axioms output_support
#print axioms canonical_output_support
#print axioms numeric_after_one_support
#print axioms actual196_prefix_support
end P196.Direct196Nongrowth.OuterOneSupport
