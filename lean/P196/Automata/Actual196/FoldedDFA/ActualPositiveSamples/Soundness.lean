import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core
import P196.Orbit196.PalindromeExclusions.RepeatedDigitFamilies.EightFamilies
import P196.Dynamics.Predecessors.DigitSplitting.NumericFibers
import P196.Dynamics.RepunitQuotients.Predecessors.DecimalBridge
import P196.Automata.FoldedTransducer.ExactGraph.TransducerOutput

/-! Transfer already proved numerical checkpoints to the original full-word
DFA closure interface. The numerical orbit, its canonical representation,
and decimal/base-generic agreement are existing canonical theorems. -/
namespace Agent104.DFASafety.ActualPositiveSamples
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent119.EightFamilies FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem initial_fold :
    foldPrefix (V 0).1 (V 0).2 = ⟨[7], some 18⟩ := by
  decide +kernel

theorem accepted_symbolic_orbit {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) (t : Nat) :
    M.accepts (foldPrefix (V t).1 (V t).2) := by
  induction t with
  | zero =>
      rwa [initial_fold]
  | succ t ih =>
      simpa only [V_succ_fst, V_succ_snd] using
        hc (V t).1 (V t).2 (V_adm t) ih

theorem accepted_canonical_orbit {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) (t : Nat)
    {d : Nat → Nat} {L : Nat}
    (hcan : Canonical (Lychrel196.orbit 196 t) d L) :
    M.accepts (foldPrefix L (columnSum d L)) := by
  obtain ⟨e, he, hcolumns⟩ := V_rep t
  obtain ⟨hwidth, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hcan
  have hq : ∀ i, i < (V t).1 →
      (V t).2 i = columnSum d L i := by
    intro i hi
    rw [← hcolumns i hi]
    unfold columnSum reflected
    rw [hdigits i hi,
      hdigits ((V t).1 - 1 - i) (by omega), hwidth]
  have hfold : foldPrefix (V t).1 (V t).2 =
      foldPrefix L (columnSum d L) := by
    calc
      _ = foldPrefix (V t).1 (columnSum d L) :=
        foldPrefix_congr (V t).1 (V t).2 (columnSum d L) hq
      _ = _ := by rw [hwidth]
  rw [← hfold]
  exact accepted_symbolic_orbit M hc hseed t

/-- Units-first literal digits, folded with the existing decimal definition. -/
def literalWord (ds : List Nat) : Word :=
  foldPrefix ds.length (columnSum (Agent101.digitFn ds) ds.length)

theorem accepted_literal_digits {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) (t : Nat) (ds : List Nat)
    (hd : Agent101.canonicalDigits ds)
    (hv : Agent120.Neutral.orbit 10 196 t = Agent101.natValue ds) :
    M.accepts (literalWord ds) := by
  apply accepted_canonical_orbit M hc hseed t
  have ho : Lychrel196.orbit 196 t = Agent101.natValue ds :=
    (PaperX07Predecessors.decimal_orbit_eq 196 t).trans hv
  rw [ho]
  exact (Agent101.canonicalDigits_iff ds).mp hd

#print axioms initial_fold
#print axioms accepted_symbolic_orbit
#print axioms accepted_canonical_orbit
#print axioms accepted_literal_digits
end Agent104.DFASafety.ActualPositiveSamples
