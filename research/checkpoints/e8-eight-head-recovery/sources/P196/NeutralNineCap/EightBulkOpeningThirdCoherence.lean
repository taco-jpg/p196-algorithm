import P196.NeutralNineCap.EightBulkOpeningSecondTrace
import P196.NeutralNineCap.EightBulkShiftOneHeadCoherence

/-! The saved opening second-cell trace has no coherent third-cell lift.

Only sources2 through6 and complete edges2 through5 are used. Their first
two free coefficients are fixed by the saved trace; every third cell and
remaining suffix belongs to its own actual source. Dropping the known
first bulk cell from the eleven-cell prefix gives the existing ten-cell
middle-four relation, whose contradiction is imported unchanged.

The statement does not classify every cropped head15 or force a complete
copy of the eight-cell band.
-/
namespace NeutralNineCap.EightBulkOpeningThirdCoherence

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkOpeningSecondTrace
open NeutralNineCap.EightBulkShiftOneHeadCoherence

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bulk_length (t : Nat) : (word t).length = 8 := by
  simpa only [EightBulkCuts.wordAt, word, Nat.add_zero, shift, Nat.mod_mod]
    using EightBulkWidth.wordAt_length 0 t

private theorem no_crop : ∀ i : Fin 4,
    (rightFrameAt (2 + i.val)).targetLeft = [] := by
  decide +kernel

/-- The same third cell and same deeper inlet are used on both sides.
This compares prefixes, not modified physical cap transitions. -/
private theorem prefix_drop_table : ∀ i : Fin 4, ∀ z : Fin 10, ∀ d : Fin 2,
    (prefixFrame (rightFrameAt (2 + i.val))
      (word (2 + i.val) ++ [sourceHead (2 + i.val), column (2 + i.val), z.val])
      d.val).tail =
    prefixFrame (rightFrameAt (10 + i.val))
      (word (10 + i.val) ++ [middleHead i.val, z.val]) d.val := by
  decide +kernel

private theorem target_drop (i : Fin 4) (z : Nat) :
    (word (3 + i.val) ++
      [sourceHead (3 + i.val), column (3 + i.val), z]).tail =
      word (11 + i.val) ++ [middleHead (i.val + 1), z] := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> simp only [hi] <;> rfl

/-- The exact eleven-cell equations reduce to the existing middle-four
obstruction. The scalar growth argument is not reproved here. -/
theorem no_opening_third_prefix_lift (z d : Nat → Nat)
    (hbit : ∀ i, i < 4 → d i < 2)
    (hcarry : ∀ i, i < 5 → (z i + d i) / 10 = 0)
    (hprefix : ∀ i, i < 4 →
      prefixFrame (rightFrameAt (2 + i))
        (word (2 + i) ++ [sourceHead (2 + i), column (2 + i), z i]) (d i) =
        word (3 + i) ++ [sourceHead (3 + i), column (3 + i), z (i + 1)]) :
    False := by
  apply no_middle_prefix_lift z d hbit hcarry
  intro i hi
  have hs : z i + d i < 10 := by
    have hc := hcarry i (by omega)
    omega
  have hd := prefix_drop_table ⟨i, hi⟩ ⟨z i, by omega⟩ ⟨d i, hbit i hi⟩
  dsimp only at hd
  have he := congrArg (fun W : List Nat => W.tail) (hprefix i hi)
  dsimp only at he
  rw [hd, target_drop ⟨i, hi⟩ (z (i + 1))] at he
  exact he

private theorem take_bulk_three (W : List Nat) (hW : W.length = 8)
    (x y z : Nat) (U V : List Nat) :
    ((W ++ (x :: y :: z :: U)) ++ V).take 11 = W ++ [x,y,z] := by
  have he : (W ++ (x :: y :: z :: U)) ++ V =
      (W ++ [x,y,z]) ++ (U ++ V) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl : (W ++ [x,y,z]).length = 11 := by simp [hW]
  rw [he, List.take_append_of_le_length (by omega)]
  exact List.take_of_length_le (by omega)

private theorem actual_prefix (i : Fin 4) (z w : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt (2 + i.val))
      (word (2 + i.val) ++
        (sourceHead (2 + i.val) :: column (2 + i.val) :: z :: T))
      (word (3 + i.val) ++
        (sourceHead (3 + i.val) :: column (3 + i.val) :: w :: U))) :
    prefixFrame (rightFrameAt (2 + i.val))
      (word (2 + i.val) ++ [sourceHead (2 + i.val), column (2 + i.val), z])
      (exitCarry T.reverse (rightFrameAt (2 + i.val)).highIn) =
      word (3 + i.val) ++ [sourceHead (3 + i.val), column (3 + i.val), w] := by
  have hi : (word (2 + i.val) ++
      [sourceHead (2 + i.val), column (2 + i.val), z]) ++ T =
      word (2 + i.val) ++
        (sourceHead (2 + i.val) :: column (2 + i.val) :: z :: T) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hp := take_window_prefix (rightFrameAt (2 + i.val))
    (word (2 + i.val) ++ [sourceHead (2 + i.val), column (2 + i.val), z]) T
  rw [hi, ha.2.2.1] at hp
  simp only [List.length_append, List.length_cons, List.length_nil,
    bulk_length, no_crop i, List.nil_append] at hp
  rw [take_bulk_three _ (bulk_length _)] at hp
  exact hp.symm

/-- Four complete accepted physical edges cannot realize this exact
third-cell lift of the saved opening trace. Each zero carry is the exit
of the SAME z::T source tail used in its prefix calculation. The five
rows are independent, the third coefficient is explicit, and T may be
empty. No return, earlier crop, or later accepted edge is assumed. -/
theorem no_actual_opening_third_lift (R : Nat → List Nat) (z : Nat → Nat)
    (T : Nat → List Nat)
    (hrows : ∀ i, i < 5 → R (2 + i) =
      sourceHead (2 + i) :: column (2 + i) :: z i :: T i)
    (hedges : ∀ i, i < 4 → Accept (rightFrameAt (2 + i))
      (word (2 + i) ++ R (2 + i)) (word (3 + i) ++ R (3 + i)))
    (htails : ∀ i, i < 5 →
      exitCarry (z i :: T i).reverse (rightFrameAt (2 + i)).highIn = 0) :
    False := by
  let d : Nat → Nat := fun i =>
    exitCarry (T i).reverse (rightFrameAt (2 + i)).highIn
  have edges (i : Nat) (hi : i < 4) : Accept (rightFrameAt (2 + i))
      (word (2 + i) ++
        (sourceHead (2 + i) :: column (2 + i) :: z i :: T i))
      (word (3 + i) ++
        (sourceHead (3 + i) :: column (3 + i) :: z (i + 1) :: T (i + 1))) := by
    have hn : R (3 + i) =
        sourceHead (3 + i) :: column (3 + i) :: z (i + 1) :: T (i + 1) := by
      simpa only [show 2 + (i + 1) = 3 + i by omega]
        using hrows (i + 1) (by omega)
    simpa only [hrows i (by omega), hn] using hedges i hi
  apply no_opening_third_prefix_lift z d
  · intro i hi
    have ha := edges i hi
    have hf := N76UniformCapGluing.table_shape ((2 + i) % 76) (Nat.mod_lt _ (by decide))
    have hhi : (rightFrameAt (2 + i)).highIn ≤ 1 := hf.highIn
    have hT : ∀ a ∈ (T i).reverse, a ≤ 18 := by
      intro a hmem
      exact ha.1 a (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_reverse.mp hmem)))))
    have hb := exit_bound (T i).reverse (rightFrameAt (2 + i)).highIn hhi hT
    dsimp only [d]
    omega
  · intro i hi
    simpa only [d, List.reverse_cons, exit_append, exitCarry] using htails i hi
  · intro i hi
    exact actual_prefix ⟨i, hi⟩ (z i) (z (i + 1)) (T i) (T (i + 1)) (edges i hi)

#print axioms no_opening_third_prefix_lift
#print axioms no_actual_opening_third_lift

end NeutralNineCap.EightBulkOpeningThirdCoherence
