import P196.Original196FirstCountFourModEleven
import P196.OriginalArithmeticGuard.Numeric
import P196.PalindromePrefixAncestry.DelayWitnesses.Witness4456

/-!
A same-chain obstruction to a clocked, rank-dependent ancestry selector.
The complete literal196 prefix through clock35 is retained exactly.
Every later retained vertex obeys both checkpoint35 potential bounds,
the exact next-value mod9 phase, Ready, and full-value divisibility by11.

The existing Witness4456 first-hit theorem supplies the delayed palindrome.
Its 261-step computation is not repeated. The independent witness's
numeric clock j is assigned selector clock j+36; this is not a connection
to the literal196 word at clock35.
-/

namespace P196.OriginalCountObserver.ClockedRankWindowBoundary

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def actualWord (k : Nat) : Word :=
  foldPrefix (iterPairs seed196Columns 3 k).1
    (iterPairs seed196Columns 3 k).2

def clockRank (w : Word) : Nat :=
  2 * width w + outerPotential (columns w 0)

/-- Exact complete prefix; after35, use the strongest two potential
reset constants attained by that supplied prefix. -/
def Vertex (k : Nat) (w : Word) : Prop :=
  Ready w ∧
  if k ≤ 35 then w = actualWord k
  else
    V w % 11 = 0 ∧
    V w % 9 = (7 * 2 ^ (k + 1)) % 9 ∧
    clockRank w ≤ k + 2 ∧
    k + 36 + DecimalWidthGrowth.lowerPotential (columns w 0) ≤ 4 * width w

def windowDepth (k : Nat) (w : Word) : Nat :=
  min (k - 5) (max 10 (clockRank w - 9))

/-- One path supplies every age, residue, potential, and original edge. -/
def Window (k : Nat) (w : Word) : Prop :=
  ∃ p : Nat → Word,
    p (windowDepth k w) = w ∧
    (∀ i, i ≤ windowDepth k w →
      Vertex (k - windowDepth k w + i) (p i)) ∧
    (∀ i, i < windowDepth k w → stepWord (p i) = p (i + 1))

def Selector (k : Nat) (w : Word) : Prop :=
  Ready w ∧ if k ≤ 35 then w = actualWord k else Window k w

def SafeSelector (k : Nat) (w : Word) : Prop :=
  Selector k w ∧ ¬ FiniteBad w

private abbrev witnessSeed : Nat := Sprint.Agent05.W4456.seed
private abbrev witnessTarget : Nat := Sprint.Agent05.W4456.target
private def witnessDigits (i : Nat) : Nat :=
  Sprint.Agent05.digitAt witnessSeed i
private def initialColumns : Nat → Nat := columnSum witnessDigits 19
private def state (j : Nat) : Nat × (Nat → Nat) :=
  iterPairs initialColumns 19 j
private def shadow (j : Nat) : Word :=
  foldPrefix (state j).1 (state j).2

private theorem seed_canonical :
    Canonical witnessSeed witnessDigits 19 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

private theorem state_admissible (j : Nat) :
    Admissible (state j).1 (state j).2 :=
  iterPairs_admissible initialColumns 19 j
    (NormalizationBridge.canonical_admissible witnessSeed witnessDigits 19
      seed_canonical)

private theorem fold_width (L : Nat) (q : Nat → Nat) :
    width (foldPrefix L q) = L := by
  by_cases h : L % 2 = 0 <;>
    simp [width, fullCoefficients, foldPrefix, inputCenter, h] <;> omega

private theorem fold_head (L : Nat) (q : Nat → Nat) (hL : 2 ≤ L) :
    columns (foldPrefix L q) 0 = q 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Nat, L / 2 = m + 1 :=
    ⟨L / 2 - 1, by omega⟩
  simp [columns, fullCoefficients, foldPrefix, hm, List.ofFn_succ]

private theorem state_width_lower (j : Nat) : 19 ≤ (state j).1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 19 ≤ nextWidth (state j).2 (state j).1
    unfold nextWidth
    split <;> omega

private theorem shadow_ready (j : Nat) : Ready (shadow j) :=
  P196.OriginalArithmeticGuard.ready_foldPrefix (state_admissible j)

private theorem shadow_step (j : Nat) :
    stepWord (shadow j) = shadow (j + 1) := by
  change stepWord (foldPrefix (state j).1 (state j).2) =
    foldPrefix (nextWidth (state j).2 (state j).1)
      (nextColumns (state j).2 (state j).1)
  exact P196.OriginalArithmeticGuard.stepWord_foldPrefix (state_admissible j)

private theorem shadow_width (j : Nat) :
    width (shadow j) = (state j).1 :=
  fold_width _ _

private theorem shadow_head (j : Nat) :
    columns (shadow j) 0 = (state j).2 0 :=
  fold_head _ _ (by have := state_width_lower j; omega)

private theorem shadow_value (j : Nat) :
    V (shadow j) = Lychrel196.orbit witnessSeed (j + 1) := by
  change V (foldPrefix (state j).1 (state j).2) = _
  rw [P196.OriginalArithmeticGuard.V_foldPrefix (state_admissible j)]
  obtain ⟨e, he, hr⟩ := iterPairs_representation witnessSeed witnessDigits
    initialColumns 19 j seed_canonical (fun _ _ => rfl)
  exact (step_eq_word_value (Lychrel196.orbit witnessSeed j) e
    (state j).2 (state j).1 he hr).symm

private theorem shadow_upper (j : Nat) :
    2 * (state j).1 + outerPotential ((state j).2 0) ≤ j + 38 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hs := outer_potential_step (state j).2 (state j).1
      (state_admissible j)
    change 2 * nextWidth (state j).2 (state j).1 +
      outerPotential (nextColumns (state j).2 (state j).1 0) ≤ j + 1 + 38
    unfold nextWidth
    by_cases hc : carry (state j).2 (state j).1 = 0
    · simp only [if_pos hc] at hs ⊢
      omega
    · simp only [if_neg hc] at hs ⊢
      omega

private theorem shadow_lower (j : Nat) :
    j + 72 + DecimalWidthGrowth.lowerPotential ((state j).2 0) ≤
      4 * (state j).1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hs := DecimalWidthGrowth.lower_potential_step
      (state j).2 (state j).1 (state_admissible j)
    change j + 1 + 72 +
      DecimalWidthGrowth.lowerPotential (nextColumns (state j).2 (state j).1 0) ≤
        4 * nextWidth (state j).2 (state j).1
    omega

private theorem shifted_phase (j : Nat) :
    Lychrel196.orbit witnessSeed j % 9 = (7 * 2 ^ (j + 36)) % 9 := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      Lychrel196.orbit witnessSeed (j + 1) % 9 =
          (2 * Lychrel196.orbit witnessSeed j) % 9 :=
        Lychrel196.step_mod9 _
      _ = (2 * (7 * 2 ^ (j + 36))) % 9 := by
        rw [Nat.mul_mod, ih, ← Nat.mul_mod]
      _ = (7 * 2 ^ (j + 1 + 36)) % 9 := by
        rw [show j + 1 + 36 = (j + 36) + 1 by omega, Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem shadow_vertex (j : Nat) (hj : 5 ≤ j) :
    Vertex (j + 36) (shadow j) := by
  unfold Vertex
  refine ⟨shadow_ready j, ?_⟩
  rw [if_neg (by omega : ¬ j + 36 ≤ 35)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shadow_value]
    exact AstraModular.orbit_mod11_eq_zero_of_six_le witnessSeed (j + 1)
      (by decide) (by omega)
  · rw [shadow_value]
    have h := shifted_phase (j + 1)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · unfold clockRank
    rw [shadow_width, shadow_head]
    have h := shadow_upper j
    omega
  · rw [shadow_width, shadow_head]
    have h := shadow_lower j
    omega

private theorem shadow_window (j : Nat)
    (hd : windowDepth (j + 36) (shadow j) ≤ j - 5)
    (hj : 5 ≤ j) :
    Window (j + 36) (shadow j) := by
  let d := windowDepth (j + 36) (shadow j)
  have hdn : d ≤ j - 5 := hd
  refine ⟨fun i => shadow (j - d + i), ?_, ?_, ?_⟩
  · change shadow (j - d + d) = shadow j
    exact congrArg shadow (by omega)
  · intro i hi
    change Vertex (j + 36 - d + i) (shadow (j - d + i))
    have he : j + 36 - d + i = (j - d + i) + 36 := by omega
    rw [he]
    exact shadow_vertex _ (by omega)
  · intro i _
    change stepWord (shadow (j - d + i)) = shadow (j - d + (i + 1))
    simpa only [Nat.add_assoc] using shadow_step (j - d + i)

/-- The existing checked witness supplies the endpoint and its canonical
target representation. Its orbit computation remains in the imported owner. -/
private theorem imported_target :
    Lychrel196.orbit witnessSeed 261 = witnessTarget ∧
    Canonical witnessTarget (Sprint.Agent05.digitAt witnessTarget) 119 := by
  have h := Sprint.Agent05.W4456.w_ok.1
  simp only [Sprint.Agent05.witnessOK, Sprint.Agent05.W4456.w,
    Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, he⟩, _⟩, _⟩, hp⟩, hv⟩, _⟩, _⟩ := h
  refine ⟨he, by decide, ?_, hp, hv⟩
  intro i _
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

/-- The existing no-overflow last-step bridge identifies the complete
coefficient word, including its true odd center. -/
private theorem terminal_word :
    shadow 260 = foldPrefix 119 (Sprint.Agent05.digitAt witnessTarget) := by
  obtain ⟨ht, hCan⟩ := imported_target
  obtain ⟨e, he, hr⟩ := iterPairs_representation witnessSeed witnessDigits
    initialColumns 19 260 seed_canonical (fun _ _ => rfl)
  have hStep : Lychrel196.step (Lychrel196.orbit witnessSeed 260) =
      witnessTarget := ht
  have hPal : Lychrel196.Palindrome witnessTarget := by
    rw [← ht]
    exact Sprint.Agent05.W4456.first_hit.1
  obtain ⟨hWidth, _, hPair, _⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_last_step
      he hCan hStep hPal (by decide)
  calc
    shadow 260 =
        foldPrefix (state 260).1 (Sprint.Agent05.digitAt witnessTarget) := by
      apply foldPrefix_congr
      intro i hi
      exact (hr i hi).symm.trans (hPair i hi)
    _ = foldPrefix 119 (Sprint.Agent05.digitAt witnessTarget) := by
      rw [hWidth]

/-- Only the displayed119-digit endpoint is reduced here, not its orbit. -/
private theorem terminal_checked :
    width (shadow 260) = 119 ∧
    clockRank (shadow 260) = 239 ∧ FiniteBad (shadow 260) := by
  rw [terminal_word]
  decide +kernel

private theorem bad_value_palindrome (w : Word) (hr : Ready w)
    (hb : FiniteBad w) : Lychrel196.Palindrome (V w) := by
  have ha := ready_admissible hr
  obtain ⟨n, d, _, hc, he⟩ := valid_word_realizable
    (columns w) (width w) ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  have hbad :
      (∀ i, i < width w → columnSum d (width w) i ≤ 9) ∨
      (columnSum d (width w) 0 = 11 ∧
        ∀ i, i < width w →
          columnSum d (width w) i = 0 ∨ columnSum d (width w) i = 11) := by
    rcases finiteBad_sound hb with hl | ⟨hh, hl⟩
    · exact Or.inl (fun i hi => by rw [he i hi]; exact hl i hi)
    · exact Or.inr ⟨(he 0 ha.1).trans hh,
        fun i hi => by rw [he i hi]; exact hl i hi⟩
  have hp : Lychrel196.Palindrome (Lychrel196.step n) := by
    rw [← hc.2.2.2]
    exact (step_palindrome_iff d (width w) hc.1 hc.2.1 hc.2.2.1).mpr hbad
  have hv : Lychrel196.step n = V w :=
    step_eq_word_value n d (columns w) (width w) hc he
  rwa [hv] at hp

private theorem prior_not_bad : ¬ FiniteBad (shadow 259) := by
  intro hb
  have hp := bad_value_palindrome _ (shadow_ready 259) hb
  rw [shadow_value] at hp
  exact Sprint.Agent05.W4456.first_hit.2 260 (by decide) hp

private theorem prior_rank_bound : clockRank (shadow 259) ≤ 241 := by
  have ht : (state 260).1 = 119 := by
    simpa only [shadow_width] using terminal_checked.1
  have hm : (state 259).1 ≤ (state 260).1 := by
    change (state 259).1 ≤ nextWidth (state 259).2 (state 259).1
    unfold nextWidth
    split <;> omega
  have hb := outerPotential_bounded ((state 259).2 0)
  unfold clockRank
  rw [shadow_width, shadow_head]
  omega

/-- Both endpoints use one genuine witness orbit and one common clock shift.
The Bad endpoint's230 retained edges start at clock66, after the exact
startup branch; no connection to actual196 at clock35 is asserted. -/
theorem clocked_selector_counteredge :
    ∃ u v : Word,
      stepWord u = v ∧
      SafeSelector 295 u ∧ Selector 296 v ∧ FiniteBad v ∧
      clockRank v = 239 ∧ windowDepth 296 v = 230 ∧
      296 - windowDepth 296 v = 66 := by
  have hdU : windowDepth (259 + 36) (shadow 259) ≤ 259 - 5 := by
    have h := prior_rank_bound
    unfold windowDepth
    omega
  have hdV : windowDepth 296 (shadow 260) = 230 := by
    unfold windowDepth
    rw [terminal_checked.2.1]
    decide
  have hU : Selector 295 (shadow 259) := by
    unfold Selector
    refine ⟨shadow_ready 259, ?_⟩
    rw [if_neg (by decide : ¬ 295 ≤ 35)]
    exact shadow_window 259 hdU (by decide)
  have hV : Selector 296 (shadow 260) := by
    unfold Selector
    refine ⟨shadow_ready 260, ?_⟩
    rw [if_neg (by decide : ¬ 296 ≤ 35)]
    exact shadow_window 260 (by rw [hdV]; decide) (by decide)
  exact ⟨shadow 259, shadow 260, shadow_step 259,
    ⟨hU, prior_not_bad⟩, hV, terminal_checked.2.2,
    terminal_checked.2.1, hdV, by rw [hdV]⟩

theorem safe_selector_not_forward_closed :
    ¬ (∀ k w, SafeSelector k w → SafeSelector (k + 1) (stepWord w)) := by
  intro h
  obtain ⟨u, v, hs, hu, _, hb, _⟩ := clocked_selector_counteredge
  have hv := h 295 u hu
  rw [hs] at hv
  exact hv.2 hb

#print axioms clocked_selector_counteredge
#print axioms safe_selector_not_forward_closed

end P196.OriginalCountObserver.ClockedRankWindowBoundary
