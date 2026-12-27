import P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111
import P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom

/- This consumer uses the original current six-column prefix and the SAME
   supplied canonical F/A witnesses. It adds no F-prefix or growth premise.
   The future U/T/R clocks and palindrome assumptions of the larger actual13
   parent are not needed for this earlier-history consequence. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open DecimalZeroGap
open P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem retained_six_prefix
    (f : Nat → Nat)
    (hPairs : ([9,16,11,9,13],wordPrefix f 5) ∈
      ElevenGrandparentGrowth.retainedPairs) :
    f 0=18 ∧ (f 1=7 ∨ f 1=16) ∧ (f 2=4 ∨ f 2=13) ∧
      (f 3=5 ∨ f 3=14) ∧ (f 4=8 ∨ f 4=17) := by
  have hChecked : ElevenGrandparentGrowth.retainedPairs.all (fun p =>
      decide (p.1=[9,16,11,9,13] →
        p.2[0]! = 18 ∧ (p.2[1]! = 7 ∨ p.2[1]! = 16) ∧
        (p.2[2]! = 4 ∨ p.2[2]! = 13) ∧
        (p.2[3]! = 5 ∨ p.2[3]! = 14) ∧
        (p.2[4]! = 8 ∨ p.2[4]! = 17)))=true := by
    decide
  have hRow := of_decide_eq_true ((List.all_eq_true.mp hChecked)
    ([9,16,11,9,13],wordPrefix f 5) hPairs)
  have hShape := hRow rfl
  change f 0=18 ∧ (f 1=7 ∨ f 1=16) ∧ (f 2=4 ∨ f 2=13) ∧
    (f 3=5 ∨ f 3=14) ∧ (f 4=8 ∨ f 4=17) at hShape
  exact hShape

theorem actual196_eleven_six_growing_seventeen_zero_room
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6≤L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]=[1,7,15,11,6,14])
    (f a : Nat → Nat) (F A : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A) (v : Nat)
    (hRoom : v+2<A) (hSeventeen : columnSum a A (v+1)=17)
    (hZero : columnSum a A (v+2)=0) :
    columnSum f F v=7 ∧ columnSum f F (v+1)=9 ∧ columnSum f F (v+2)=10 ∧
    carry (columnSum f F) (v+1)=0 ∧ carry (columnSum f F) (v+2)=0 ∧
    carry (columnSum f F) (v+3)=1 ∧
    backCarry (columnSum f F) F v=0 ∧ backCarry (columnSum f F) F (v+1)=1 ∧
    backCarry (columnSum f F) F (v+2)=1 ∧
    v+2<F ∧ 5≤v ∧ v+7<F ∧
    (columnSum a A v=11 → 6≤v ∧
      columnSum f F (v-1)=4+9*carry (columnSum f F) v ∧
      backCarry (columnSum f F) F (v-1)=carry (columnSum f F) v) := by
  have hCurrent := congrArg (List.take 5) hp
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4]=[1,7,15,11,6] at hCurrent
  obtain ⟨b,X,hb⟩ := canonical_exists (orbit 196 (t-4))
    (orbit_positive 196 (by decide) (t-4))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨_hHistory,hAPrefix,hF,_hOuter,hfg,hAF,_hLF,hPairs,_⟩ :=
    ActualElevenFifthIncomingClock0111.actual196_incoming_clock0111
      t b f a e d X F A E L 6 hb hf ha he hd hL (by decide) (by decide) hCurrent
  rw [hAPrefix] at hPairs
  change ([9,16,11,9,13],wordPrefix (columnSum f F) 5) ∈
    ElevenGrandparentGrowth.retainedPairs at hPairs
  have hPrefix := retained_six_prefix (columnSum f F) hPairs
  have hfAdm : Admissible F (columnSum f F) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf
  obtain ⟨g,N,hg,_hLower,hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-3)
  obtain ⟨hWidth,_hColumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (t-3)) g f N F hg hf
  have ht4 : 4≤t := by omega
  have hShift : t-3+1=t-2 := by omega
  have hStep : step (orbit 196 (t-3))=orbit 196 (t-2) := by
    change orbit 196 (t-3+1)=orbit 196 (t-2)
    rw [hShift]
  have haStep : Canonical (step (orbit 196 (t-3))) a A := by
    rw [hStep]
    exact ha
  obtain ⟨gNext,hgNext,hRep⟩ := representation_next (orbit 196 (t-3)) f
    (columnSum f F) F hf (fun _ _ => rfl)
  obtain ⟨hWidthNext,hColumnsNext⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit 196 (t-3))) gNext a (nextWidth (columnSum f F) F) A hgNext haStep
  have hfa : ∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j := by
    intro j hj
    have hjNext : j<nextWidth (columnSum f F) F := by omega
    exact (hRep j hjNext).symm.trans (hColumnsNext j hjNext)
  exact growing_seventeen_zero_retained_prefix_room (columnSum f F)
    (columnSum a A) F A v hfAdm hAF hfg hfa hRoom hSeventeen hZero hPrefix

#print axioms actual196_eleven_six_growing_seventeen_zero_room
end P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom
