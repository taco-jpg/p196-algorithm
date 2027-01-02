import P196.OriginalMotifScalarCoreMiddlePacket

/-!
Uniform true-width cuts for the scalar-core middle-packet theorem.
No original196 entry or safety is transferred by scalarCore.
The coefficient width and the canonical decimal width differ by at most one.
Consequently the fixed cut S = left.length + 1 works for every m <= k.
The returned theorem derives Ready from the original projected full edges and
uses one fixed cut at every phase of the supplied return.

power_length and edge_scalar_target are literal private adapters from
qualified GeometricValue6a039101 and ScalarTwoPrefixObstructionbad2754.
left_length_constant is the literal short rigid-left adapter in
ScalarPrefixMinimal445d52; its underlying public rigidity theorem is qualified.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarCoreUniformCuts

open DecimalDigits
open DecimalQuantitativeMass (decimalLength decimalLength_of_canonical)
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarCoreMiddlePacket

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp only [motifPower, List.length_nil, Nat.mul_zero]
  | succ n ih =>
      simp only [motifPower, List.length_append, ih, Nat.mul_succ]
      exact Nat.add_comm _ _

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem left_length_constant
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) :
    ∀ j, j ≤ p → (f j).left.length = (f 0).left.length := by
  intro j
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    have hs := (returning_cycle_rigid_left p f e hreturn j (by omega)).1
    exact hs.trans (ih (by omega))

private theorem ready_canonical_width (w : Word) (hReady : Ready w) :
    ∃ (d : Nat → Nat) (W : Nat),
      Canonical (V w) d W ∧ width w ≤ W ∧ W ≤ width w + 1 := by
  have hbound : ∀ i, i < width w → columns w i ≤ 18 := by
    intro i hi
    exact hReady.2.2.1 ⟨i, hi⟩
  have hlead : 0 < columns w (width w - 1) := by
    have hs : columns w 0 = columns w (width w - 1) := by
      simpa only [Nat.sub_zero] using hReady.2.2.2.1 ⟨0, hReady.1⟩
    rw [← hs]
    exact hReady.2.1
  have hcarry := carry_bounded (columns w) (width w) hbound
    (width w) (Nat.le_refl _)
  by_cases hzero : carry (columns w) (width w) = 0
  · refine ⟨output (columns w), width w, ?_, by omega, by omega⟩
    refine ⟨hReady.1, fun i _ => output_bounded _ i, ?_, ?_⟩
    · have hi : width w - 1 + 1 = width w := by
        have hw : 0 < width w := hReady.1
        omega
      have hnext : carry (columns w) (width w - 1 + 1) = 0 := by
        simpa only [hi] using hzero
      change (columns w (width w - 1) +
        carry (columns w) (width w - 1)) / 10 = 0 at hnext
      change 0 < (columns w (width w - 1) +
        carry (columns w) (width w - 1)) % 10
      omega
    · change value (output (columns w)) (width w) =
        value (columns w) (width w)
      have hv := value_output (columns w) (width w)
      simpa only [hzero, Nat.zero_mul, Nat.add_zero] using hv
  · have hone : carry (columns w) (width w) = 1 := by omega
    refine ⟨extended (columns w) (width w), width w + 1,
      ?_, by omega, by omega⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hil : i < width w
      · simp only [extended, if_pos hil]
        exact output_bounded _ i
      · simp [extended, hil, hone]
    · simp [extended, hone]
    · change value (extended (columns w) (width w)) (width w + 1) =
        value (columns w) (width w)
      rw [value_extended, value_output]

private theorem scalar_core_width (f : Frame) (q k : Nat)
    (hm : f.motif = [q]) :
    width ((scalarCore f).word k) =
      2 * (f.left.length + (k+1)) + (scalarCore f).center.toList.length := by
  unfold width fullCoefficients Frame.word scalarCore
  simp only [List.length_append, List.length_reverse, List.length_nil,
    List.length_cons, power_length, hm, Nat.add_zero, Nat.one_mul]
  omega

/-- Fixed cuts and the actual canonical width require only m <= k. -/
theorem scalar_core_middle_packets_zero_uniform
    (f : Frame) (q k m K : Nat)
    (hq : q = 6 ∨ q = 12) (hm : f.motif = [q])
    (hReady : Ready ((scalarCore f).word k)) (hk : m ≤ k) :
    middlePacket m (f.left.length+1) K
      (decimalLength (V ((scalarCore f).word k)))
      (V ((scalarCore f).word k)) = 0 ∧
    middlePacket m (f.left.length+1) K
      (decimalLength (V ((scalarCore f).word k)))
      (Lychrel196.reverse10 (V ((scalarCore f).word k))) = 0 := by
  obtain ⟨d, W, hcanonical, hlow, hhigh⟩ :=
    ready_canonical_width ((scalarCore f).word k) hReady
  have hwidth := scalar_core_width f q k hm
  have hcut : (f.left.length+1)+m ≤ W-(f.left.length+1) := by omega
  have hhi : W-(f.left.length+1) ≤
      width ((scalarCore f).word k)-f.left.length := by omega
  have hz := scalar_core_middle_packets_zero f q k
    (V ((scalarCore f).word k)) m (f.left.length+1) K W d
    hq hm hReady rfl hcanonical (Nat.le_refl _) hcut hhi
  have hW := decimalLength_of_canonical
    (V ((scalarCore f).word k)) d W hcanonical
  rw [hW]
  exact hz

/-- Every phase of a supplied full return has vanishing middle coefficients
with the same fixed cut. Ready, true width and both cut inequalities are derived. -/
theorem returned_scalar_core_middle_packets_zero
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j, j < p → ∀ k m K, m ≤ k →
      middlePacket m ((f 0).left.length+1) K
        (decimalLength (V ((scalarCore (f j)).word k)))
        (V ((scalarCore (f j)).word k)) = 0 ∧
      middlePacket m ((f 0).left.length+1) K
        (decimalLength (V ((scalarCore (f j)).word k)))
        (Lychrel196.reverse10 (V ((scalarCore (f j)).word k))) = 0 := by
  obtain ⟨g, v, hgreturn, hg, hedge⟩ :=
    returned_scalar_core_projection p f e hreturn hinitial
  have hm : ∀ j, j ≤ p →
      (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact fun _ => hinitial
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h6 | h12
      · exact Or.inr (edge_scalar_target (e j (by omega))
          6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j (by omega))
          12 (Or.inr rfl) h12)
  have hlength := left_length_constant p f e hreturn
  intro j hj k m K hk
  have hReady := (motif_edge_sound (v j hj) k).1
  rw [hg j] at hReady
  have hl := hlength j (by omega)
  rcases hm j (by omega) with h6 | h12
  · have hz := scalar_core_middle_packets_zero_uniform
      (f j) 6 k m K (Or.inl rfl) h6 hReady hk
    simpa only [hl] using hz
  · have hz := scalar_core_middle_packets_zero_uniform
      (f j) 12 k m K (Or.inr rfl) h12 hReady hk
    simpa only [hl] using hz

end P196.OriginalMotifScalarCoreUniformCuts

#print axioms P196.OriginalMotifScalarCoreUniformCuts.scalar_core_middle_packets_zero_uniform
#print axioms P196.OriginalMotifScalarCoreUniformCuts.returned_scalar_core_middle_packets_zero
