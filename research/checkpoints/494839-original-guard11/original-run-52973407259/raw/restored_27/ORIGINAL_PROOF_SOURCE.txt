import P196.OriginalArithmeticGuard.TwoStepNormalForm
import P196.OriginalArithmeticGuard.OddNearFullFirstEdge

/-!
Odd near-full entry inside the exact original two-step normal form.
The source is recovered from H2 on the SAME accepted terminal word.
No supplied-history, width-template or universal-arrival premise is added.
-/
namespace P196.OriginalArithmeticGuard.OddTwoStepNormalForm

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.TwoStepRefinement
open P196.OriginalArithmeticGuard.OddNearFullBranches
open P196.OriginalArithmeticGuard.OddNearFullFirstEdge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The literal odd terminal shape at its actual pair count. -/
def OddNearFull18At (v : Word) (m : Nat) : Prop :=
  3 ≤ m ∧ v.center ≠ none ∧ v.pairs.length = m ∧
    ∀ i : Nat, 1 ≤ i → i < m - 1 → v.pairs[i]? = some 18

/-- The odd analogue of the existing even foldPrefix shape elimination. -/
theorem oddNearFull18_foldPrefix_elim (L : Nat) (q : Nat → Nat) (m : Nat)
    (h : OddNearFull18At (foldPrefix L q) m) :
    L = 2 * m + 1 ∧
      ∀ i : Nat, 1 ≤ i → i < m - 1 → q i = 18 := by
  rcases h with ⟨hm, hc, hl, hr⟩
  have hhalf : L / 2 = m := by
    simpa only [foldPrefix, List.length_ofFn] using hl
  have hodd : L % 2 ≠ 0 := by
    intro he
    apply hc
    simp only [foldPrefix, inputCenter, if_pos he]
  refine ⟨by omega, ?_⟩
  intro i hi1 hi
  have hi' : i < L / 2 := by omega
  have hget := hr i hi1 hi
  have heq : some (q i) = some 18 := by
    simpa only [foldPrefix, List.getElem?_ofFn, dif_pos hi'] using hget
  exact Option.some.inj heq

private theorem seed_pair_lengths :
    seedWord.pairs.length = 1 ∧ (stepWord seedWord).pairs.length = 1 := by
  constructor <;> rfl

/-- All provenance and cuts belong to this same H2 source w. In particular,
the source is accepted by M; acceptance by the refined DFA is not assumed. -/
structure OddEntryProvenance {N : Nat} (M : DFA N)
    (v : Word) (m : Nat) (w : Word) : Prop where
  source_ready : Ready w
  source_accepted : M.accepts w
  source_guarded : G w
  image : v = stepWord (stepWord w)
  terminal_width :
    nextWidth (nextColumns (columns w) (width w))
      (nextWidth (columns w) (width w)) = 2 * m + 1
  terminal_run : ∀ i : Nat, 1 ≤ i → i < m - 1 →
    nextColumns (nextColumns (columns w) (width w))
      (nextWidth (columns w) (width w)) i = 18
  first_edge : FirstEdgeProfile (columns w) (width w) m
  odd_stock_cases : (m - 2) % 2 = 1 →
    carry (nextColumns (columns w) (width w))
        (nextWidth (columns w) (width w)) = 0 ∧
      ((carry (columns w) (width w) = 0 ∧
          OddCaps (nextColumns (columns w) (width w) 0)
            (nextColumns (columns w) (width w) (m - 1))
            (nextColumns (columns w) (width w) m)) ∨
        (carry (columns w) (width w) = 1 ∧ width w = 2 * m ∧
          UpperCaps (nextColumns (columns w) (width w) 0)
            (nextColumns (columns w) (width w) (m - 1))
            (nextColumns (columns w) (width w) m)))

/-- The two one-pair exceptions cannot supply this terminal shape. Every
remaining H2 word supplies its actual Ready/G/accepted two-step source. -/
theorem H2_odd_entry_provenance {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v : Word) (m : Nat)
    (hv : H2 M v) (hshape : OddNearFull18At v m) :
    ∃ w : Word, OddEntryProvenance M v m w := by
  have hm : 3 ≤ m := hshape.1
  rcases hv with h | h | ⟨w, hr, haw, hg, heq⟩
  · have hl := hshape.2.2.1
    rw [h, seed_pair_lengths.1] at hl
    omega
  · have hl := hshape.2.2.1
    rw [h, seed_pair_lengths.2] at hl
    omega
  · have had := ready_admissible hr
    have htwo : stepWord (stepWord w) =
        foldPrefix (nextWidth (nextColumns (columns w) (width w))
          (nextWidth (columns w) (width w)))
          (nextColumns (nextColumns (columns w) (width w))
            (nextWidth (columns w) (width w))) := by
      exact stepWord_foldPrefix
        (NormalizationBridge.admissible_next (columns w) (width w) had)
    have hshape' := hshape
    rw [heq, htwo] at hshape'
    obtain ⟨hwidth, hrun⟩ :=
      oddNearFull18_foldPrefix_elim _ _ m hshape'
    have p := closed_safe_guarded_two_step_odd_first_edge
      M hc hs (columns w) (width w) m had
      (by simpa only [ready_fold hr] using haw)
      (by simpa only [ready_fold hr] using hg)
      hm hwidth hrun
    exact ⟨w, {
      source_ready := hr
      source_accepted := haw
      source_guarded := hg
      image := heq
      terminal_width := hwidth
      terminal_run := hrun
      first_edge := p
      odd_stock_cases := fun hn => odd_transition_cases (columns w) (width w) m p hn }⟩

/-- A hypothetical original Closed/Safe seed DFA has a two-step normal form
whose accepted odd near-full words carry the same-source FF/GF restrictions.
This theorem makes no universal entry or nonexistence claim. -/
theorem original_odd_two_step_normal_form {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) :
    ∃ K : Nat, ∃ P : DFA K,
      Closed P ∧ Safe P ∧ P.accepts (⟨[7], some 18⟩ : Word) ∧
      (∀ v : Word, P.accepts v ↔ H2 M v) ∧
      (∀ v : Word, P.accepts v →
        Ready v ∧ G v ∧ ¬ NearFull18 v) ∧
      ∀ (v : Word) (m : Nat), P.accepts v → OddNearFull18At v m →
        ∃ w : Word, OddEntryProvenance M v m w := by
  obtain ⟨K, P, hcP, hsP, hseedP, hP, hgood⟩ :=
    original_two_step_normal_form M hc hs hseed
  refine ⟨K, P, hcP, hsP, hseedP, hP, hgood, ?_⟩
  intro v m hv hshape
  exact H2_odd_entry_provenance M hc hs v m ((hP v).mp hv) hshape

#print axioms oddNearFull18_foldPrefix_elim
#print axioms H2_odd_entry_provenance
#print axioms original_odd_two_step_normal_form

end P196.OriginalArithmeticGuard.OddTwoStepNormalForm
