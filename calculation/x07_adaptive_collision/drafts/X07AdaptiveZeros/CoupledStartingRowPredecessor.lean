import P196.X07AdaptiveZeros.CoupledRankThreeStepWitness
import P196.Agent104P620Witness.ActualPrefix
import P196.PaperBandBudgets.Main

/-!
Every actual predecessor of the supplied three-step starting paired row
has outer prefix1,10,4, which is absent from the saved width-three mask.
The finite calculation uses the existing executable inverse on exactly
one displayed eight-column target. Its actual projection theorem binds
the same complete source word and its real carries.

This excludes masked predecessors of this starting-row specification.
It does not exclude every history of the critical frontier1,6,2,0.
-/
namespace X07AdaptiveZeros.CoupledStartingRowPredecessor
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets SevenColumnProjection
open CoupledRankThreeStepWitness

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The existing inverse has exactly one retained eight-column source
for this one target prefix; no new inverse relation is introduced. -/
theorem starting_prefix_inverse :
    SevenColumn.prefixPredecessors (wordPrefix initialColumns 8)=
      [[1,10,4,5,2,5,3,0]] := by
  decide +kernel

theorem predecessor_prefix_outside_mask :
    ¬Agent124.Forward.Mem Agent124.FwdW3.fset [1,10,4] := by
  have hc : SevenColumn.Certificate.wordCode [1,10,4]=7414 := by
    decide +kernel
  unfold Agent124.Forward.Mem
  rw [hc]
  decide +kernel

/-- Every admissible complete predecessor of the literal60-column row
has the same excluded outer prefix, regardless of its width branch. -/
theorem actual_predecessor_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hw : nextWidth q L=60)
    (he : ∀ i, i<60 → nextColumns q L i=initialColumns i) :
    wordPrefix q 3=[1,10,4] := by
  have hL : 8≤L := by
    unfold nextWidth at hw
    split at hw <;> omega
  have htarget : wordPrefix (nextColumns q L) 8=wordPrefix initialColumns 8 := by
    change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,
      nextColumns q L 6,nextColumns q L 7]=
      [initialColumns 0,initialColumns 1,initialColumns 2,initialColumns 3,
        initialColumns 4,initialColumns 5,initialColumns 6,initialColumns 7]
    rw [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide),
      he 4 (by decide),he 5 (by decide),he 6 (by decide),he 7 (by decide)]
  have hm := actual_mem_prefixPredecessors q L 8 ha (by decide) hL
  rw [htarget,starting_prefix_inverse] at hm
  have h8 : wordPrefix q 8=[1,10,4,5,2,5,3,0] := by
    simpa only [List.mem_singleton] using hm
  have h3 := congrArg (fun w : List Nat => w.take 3) h8
  change wordPrefix q 3=[1,10,4] at h3
  exact h3

theorem masked_predecessor_impossible (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hw : nextWidth q L=60)
    (he : ∀ i, i<60 → nextColumns q L i=initialColumns i)
    (hmask : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    False := by
  have hm := hmask
  rw [actual_predecessor_prefix q L ha hw he] at hm
  exact predecessor_prefix_outside_mask hm

/-- The same obstruction for ordinary integers. Both canonical rows
belong to the actual equality step(m)=n, and the existing ordinary
column-transport theorem supplies the complete physical predecessor. -/
theorem ordinary_masked_predecessor_impossible
    (m n L : Nat) (e d : Nat → Nat)
    (hm : DecimalDigits.Canonical m e L)
    (hn : DecimalDigits.Canonical n d 60)
    (hrep : ∀ i, i<60 → columnSum d 60 i=initialColumns i)
    (hstep : Lychrel196.step m=n)
    (hmask : Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (columnSum e L) 3)) : False := by
  have ht : DecimalDigits.Canonical (Lychrel196.orbit m 1) d 60 := by
    change DecimalDigits.Canonical (Lychrel196.step m) d 60
    rw [hstep]
    exact hn
  obtain ⟨hwidth,hcols⟩ :=
    PaperBandBudgets.ordinary_iter_columns m e d L 60 1 hm ht
  have hw : nextWidth (columnSum e L) L=60 := by
    change 60=nextWidth (columnSum e L) L at hwidth
    exact hwidth.symm
  have he : ∀ i, i<60 →
      nextColumns (columnSum e L) L i=initialColumns i := by
    intro i hi
    have hc := hcols i hi
    change columnSum d 60 i=nextColumns (columnSum e L) L i at hc
    exact hc.symm.trans (hrep i hi)
  exact masked_predecessor_impossible (columnSum e L) L
    (NormalizationBridge.canonical_admissible m e L hm) hw he hmask

#print axioms starting_prefix_inverse
#print axioms predecessor_prefix_outside_mask
#print axioms actual_predecessor_prefix
#print axioms masked_predecessor_impossible
#print axioms ordinary_masked_predecessor_impossible
end X07AdaptiveZeros.CoupledStartingRowPredecessor
