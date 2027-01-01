import P196.Original196FirstCountFourModEleven

/-!
An all-time domain for the exact literal196 trajectory.
The late domain is the physical image of admissible coefficient words
whose full numeric value is zero modulo11.
The six startup words are kept explicitly.
This is a domain-membership theorem, not a safety certificate.
-/

namespace Agent107.FoldedTransducer.ModElevenHistoryDomain

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer.FirstCountFourModEleven

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original physical image of an admissible mod11-valid source.
The residue is the full coefficient value, not the alternating pair scan. -/
def ModElevenImage (w : Word) : Prop :=
  ∃ L : Nat, ∃ q : Nat → Nat,
    Admissible L q ∧ value q L % 11 = 0 ∧
    foldPrefix (nextWidth q L) (nextColumns q L) = w

/-- Exact target stages0 through5 of the literal196 column process. -/
def startup : List Word :=
  [⟨[7], some 18⟩,
   ⟨[15], some 16⟩,
   ⟨[6, 13], none⟩,
   ⟨[13, 7], none⟩,
   ⟨[4, 11], some 14⟩,
   ⟨[9, 3], some 10⟩]

def HistoryDomain (w : Word) : Prop :=
  w ∈ startup ∨ ModElevenImage w

/-- Any canonical representation of196 enters the exact mod11-valid
source image by target stage6. No fixed-alias exclusion is assumed. -/
theorem canonical_after_six
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 6 ≤ k) :
    ModElevenImage
      (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) := by
  have ha : Admissible L q := NormalizationBridge.admissible_congr
    L (columnSum d L) q
    (NormalizationBridge.canonical_admissible 196 d L hCan) hRep
  refine ⟨(iterPairs q L (k - 1)).1, (iterPairs q L (k - 1)).2,
    CarryHistory.iterPairs_admissible q L (k - 1) ha,
    original196_source_mod11_after_five d q L (k - 1) hCan hRep (by omega),
    ?_⟩
  change foldPrefix (iterPairs q L ((k - 1) + 1)).1
      (iterPairs q L ((k - 1) + 1)).2 =
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2
  have hIndex : (k - 1) + 1 = k := by omega
  rw [hIndex]

/-- Closed literal seed entry; the public canonical supplier is reused. -/
theorem literal_after_six (k : Nat) (hk : 6 ≤ k) :
    ModElevenImage
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) :=
  canonical_after_six DecimalWidthGrowth.digits196 seed196Columns 3 k
    seed196_canonical (fun _ _ => rfl) hk

/-- Only the six stated startup stages are decided computationally. -/
theorem startup_checked :
    ∀ i : Fin 6,
      foldPrefix (iterPairs seed196Columns 3 i.val).1
        (iterPairs seed196Columns 3 i.val).2 ∈ startup := by
  decide

/-- Every actual literal196 state belongs to the stated history domain.
A future observer certificate must still establish safety inside this domain. -/
theorem literal_all_times (k : Nat) :
    HistoryDomain
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) := by
  by_cases hk : 6 ≤ k
  · exact Or.inr (literal_after_six k hk)
  · exact Or.inl (startup_checked ⟨k, by omega⟩)

#print axioms canonical_after_six
#print axioms literal_after_six
#print axioms startup_checked
#print axioms literal_all_times

end Agent107.FoldedTransducer.ModElevenHistoryDomain
