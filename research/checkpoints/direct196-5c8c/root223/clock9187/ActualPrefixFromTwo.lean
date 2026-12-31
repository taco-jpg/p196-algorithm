import P196.Direct196Overflow.ForwardPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
Direct actual-orbit continuation of the existing held seed2 insight in
FoldedPrefix4194 (0b69b2ae). The accepted 4194 closure and generic invariant
are reused without recomputation. The exact second iterate supplies a
four-column canonical seed, removing the clock100 restriction for actual
canonical prefixes. This supplies no palindrome or P196 conclusion.
-/
namespace Direct196Overflow.ActualPrefixFromTwo
open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization NormalizationBridge
open SevenColumnProjection SevenColumn.Certificate
open SevenColumnKernel.PalindromeBridge
open Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def dTwo (i : Nat) : Nat := [5,7,6,1].getD i 0

private theorem canonicalTwo : Canonical 1675 dTwo 4 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  have indexCases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases indexCases with rfl | rfl | rfl | rfl <;> decide

private theorem orbit196_two : orbit 196 2=1675 := by decide

private def qTwo : Nat → Nat := columnSum dTwo 4

private theorem qTwo_prefix : wordPrefix qTwo 3=[6,13,13] := by
  rw [wordPrefix_eq_range_map]
  rfl

set_option maxHeartbeats 0 in
/-- The single seed lookup already isolated in the held folded-word source. -/
theorem second_prefix_member :
    Mem Agent124.FwdW3.fset [6,13,13] := by
  show (lookupC Agent124.FwdW3.fset (wordCode [6,13,13])).isSome = true
  decide +kernel

/-- Every canonical actual196 row from clock2 belongs to the original
three-column invariant. The four-column lower bound is retained. -/
theorem actual_prefix_mem_from_two
    (t L : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d L) (afterTwo : 2≤t) :
    4≤L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3) := by
  obtain ⟨s, rfl⟩ : ∃ s, t=2+s := ⟨t-2,by omega⟩
  have canSeed : Canonical (orbit 1675 s) d L := by
    simpa only [LychrelCertificates.orbit_add,orbit196_two] using can
  have admissibleSeed : Admissible 4 qTwo :=
    canonical_admissible 1675 dTwo 4 canonicalTwo
  obtain ⟨e,canIter,represented⟩ :=
    iterPairs_representation 1675 dTwo qTwo 4 s canonicalTwo
      (fun _ _ => rfl)
  obtain ⟨sameWidth,sameDigit⟩ := canonical_unique canSeed canIter
  have room : 4≤L := by
    have lower := iterPairs_width_ge qTwo 4 s
    omega
  have sameColumns : ∀ i,i<L →
      columnSum d L i=(iterPairs qTwo 4 s).2 i := by
    intro i hi
    have reflectedInside : L-1-i<L := by omega
    calc
      columnSum d L i=columnSum e L i := by
        simp only [columnSum,reflected]
        rw [sameDigit i hi,sameDigit (L-1-i) reflectedInside]
      _=(iterPairs qTwo 4 s).2 i := by
        have atIndex := represented i (by omega)
        simpa only [←sameWidth] using atIndex
  have samePrefix :
      wordPrefix (columnSum d L) 3=wordPrefix (iterPairs qTwo 4 s).2 3 := by
    simp only [wordPrefix_eq_range_map]
    apply List.map_congr_left
    intro i hi
    apply sameColumns
    have inside := List.mem_range.mp hi
    omega
  have initial : Mem Agent124.FwdW3.fset (wordPrefix qTwo 3) := by
    rw [qTwo_prefix]
    exact second_prefix_member
  have preserved := invariant (by decide : 0<3) (by decide : 3≤32)
    Agent124.FwdW3.closed qTwo 4 admissibleSeed (by decide) initial s
  refine ⟨room,?_⟩
  rw [samePrefix]
  exact preserved

#print axioms second_prefix_member
#print axioms actual_prefix_mem_from_two
end Direct196Overflow.ActualPrefixFromTwo
