import P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSixthTransfer
import P196.Actual196NongrowthAdjacency.SixteenNineFourNineEighteenExclusion

/-!
Use the exact retained earlier g/J witness to contradict [16,9,4,9,18].
The supplied-witness endpoints keep the complete old EarlierWitness and
SixthTransfer inputs. No predecessor, width, bit, or clock is reselected.
The fifth-nine wrapper calls the original full sixth-transfer theorem once.
All source dependencies remain subject to their own native gates.
-/
namespace P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierContradiction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierHistory
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSixthTransfer

set_option autoImplicit false
set_option Elab.async false

theorem supplied_earlier_witness_impossible
    (t L : Nat) (d f : Nat → Nat) (K : Nat) (g : Nat → Nat) (J : Nat)
    (earlier : EarlierWitness t L d f K g J) : False := by
  obtain ⟨_step,_wordF,_rawF,_portF,_forwardF,canG,_nextG,_joinG,
    _modeG,_widthG,_headG,_tailG,roomG,wordG,_tailFiveG,
    _portFourG,_portFiveG,_forwardG⟩ := earlier
  exact P196.Actual196NongrowthAdjacency.SixteenNineFourNineEighteenExclusion.actual_sixteen_nine_four_nine_eighteen_impossible
    ((t-1)-1) J g roomG canG wordG

theorem supplied_earlier_history_impossible
    (t L : Nat) (d : Nat → Nat) (earlier : EarlierHistory t L d) : False := by
  obtain ⟨_can,_room,_word,f,K,g,J,witness⟩ := earlier
  have supplied : EarlierWitness t L d f K g J := witness
  exact supplied_earlier_witness_impossible t L d f K g J supplied

theorem supplied_growing_sixth_record_impossible
    (t W K : Nat) (d e f : Nat → Nat) (L : Nat) (g : Nat → Nat) (J : Nat)
    (record : SameGrowingFour t W K d e ∧
      EarlierWitness (t-1) K e f L g J ∧ SixthTransfer d W e K f L) : False := by
  exact supplied_earlier_witness_impossible (t-1) K e f L g J record.2.1

theorem same_growing_fifth_nine_earlier_impossible
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e)
    (fifth : columnSum d L 4=9) : False := by
  have original := growing_fifth_nine_sixth_transfer t L K d e history fifth
  obtain ⟨f,W,g,J,earlier,transfer⟩ := original.2
  exact supplied_growing_sixth_record_impossible t L K d e f W g J
    ⟨original.1.1.1,earlier,transfer⟩

#print axioms supplied_earlier_witness_impossible
#print axioms supplied_earlier_history_impossible
#print axioms supplied_growing_sixth_record_impossible
#print axioms same_growing_fifth_nine_earlier_impossible
end P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierContradiction
