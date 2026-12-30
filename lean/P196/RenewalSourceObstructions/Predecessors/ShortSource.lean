import P196.RenewalSourceObstructions.Predecessors.Actual
import P196.RenewalSourceObstructions.Predecessors.ShortBlocks
import P196.RenewalSourceObstructions.Predecessors.ShortCertificates
import P196.RenewalSourceObstructions.SourceRigidity.Main

/-! Every genuine three-addition larger-guard return has one of the three
necessary signed outer prefixes used in the finite predecessor calculation. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity Lychrel196 DecimalQuantitativeMass

theorem three_return_prefix (h q k Q : Nat)
    (hh : 8 ≤ h) (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    prefixOf q ∈ shortCandidates := by
  have hlen := exit_full_width h q hg hexit
  have hd := actual_exit_data h q hg hexit hn
  obtain ⟨_, _, _, hδ5, x, _, hxlo, hxhi, hxpal, hx⟩ :=
    three_addition_classification h q k Q hg hexit hn hk hQ hreturn
  let A := 10 ^ h - q
  let δ := paddedReverse h A - A
  have hA : A < 10 ^ h := hd.2.2.1
  have hδ : δ + A = paddedReverse h A := by
    have hp : A < paddedReverse h A := hd.2.2.2.1
    dsimp only [δ]
    exact Nat.sub_add_cancel (Nat.le_of_lt hp)
  obtain ⟨b, c, htest⟩ := actual_short_test h A δ x hh hA hδ hδ5 hxlo hxhi hxpal hx
  have hv : Valid (outer h A) := by
    apply outer_valid h A (by omega)
    have ha := complement_strict_leading q hg.1 hg.2.2
    simpa only [complementOf, hlen, A] using ha
  have hmem := short_test_candidates (outer h A) b c hv htest
  simpa only [prefixOf, complementOf, hlen, A] using hmem

#print axioms three_return_prefix

end PaperX07Predecessors
