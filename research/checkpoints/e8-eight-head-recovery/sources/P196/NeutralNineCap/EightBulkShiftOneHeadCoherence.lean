import P196.NeutralNineCap.EightBulkShiftOneHeadTrace
import P196.NeutralNineCap.EightBulkWidth

/-! The displayed shift1 scalar trace cannot have coherent second cells.

Only sources10 through14 and the four edges10 through13 are used. The
same second coefficient and deeper reverse carry determine both the
zero tail carry and the exact ten-cell prefix. The physical endpoint
keeps complete Accept hypotheses and explicit two-cell decompositions;
the remaining source tails may be empty. No return is assumed.
-/
namespace NeutralNineCap.EightBulkShiftOneHeadCoherence

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkShiftOneHeadTrace

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The five source heads are the middle of the saved scalar trace:
1,1,3,3,7. No new head sequence is chosen. -/
def middleHead (i : Nat) : Nat := chosenHead (i + 2)

private theorem bulk_length (t : Nat) : (word t).length = 8 := by
  simpa only [EightBulkCuts.wordAt, word, Nat.add_zero, shift, Nat.mod_mod]
    using EightBulkWidth.wordAt_length 0 t

private theorem no_crop : ∀ i : Fin 4,
    (rightFrameAt (10 + i.val)).targetLeft = [] := by
  decide +kernel

/-- An exact prefix identity, with the same y and b in the carry
condition and the output. This evaluates only the four stated phases. -/
private theorem second_prefix_table : ∀ i : Fin 4, ∀ y : Fin 10, ∀ b : Fin 2,
    y.val + b.val < 10 →
    prefixFrame (rightFrameAt (10 + i.val))
      (word (10 + i.val) ++ [middleHead i.val, y.val]) b.val =
      word (11 + i.val) ++ [middleHead (i.val + 1),
        if i.val % 2 = 0 then y.val + middleHead i.val else 2 * y.val + b.val] := by
  decide +kernel

/-- The four exact ten-cell prefixes cannot share second coefficients
with five zero reverse carries. No earlier edge or temporal closure is
needed, and the next deeper inlets remain independent binary values. -/
theorem no_middle_prefix_lift (y b : Nat → Nat)
    (hbit : ∀ i, i < 4 → b i < 2)
    (hcarry : ∀ i, i < 5 → (y i + b i) / 10 = 0)
    (hprefix : ∀ i, i < 4 →
      prefixFrame (rightFrameAt (10 + i))
        (word (10 + i) ++ [middleHead i, y i]) (b i) =
        word (11 + i) ++ [middleHead (i + 1), y (i + 1)]) : False := by
  have hsum (i : Nat) (hi : i < 5) : y i + b i < 10 := by
    have h := hcarry i hi
    omega
  have update (i : Fin 4) : y (i.val + 1) =
      if i.val % 2 = 0 then y i.val + middleHead i.val else 2 * y i.val + b i.val := by
    have hs := hsum i.val (by omega)
    have ht := second_prefix_table i ⟨y i.val, by omega⟩
      ⟨b i.val, hbit i.val i.isLt⟩ hs
    dsimp only at ht
    have he := List.append_cancel_left (ht.symm.trans (hprefix i.val i.isLt))
    have ht' := (List.cons.inj he).2
    exact (List.cons.inj ht').1.symm
  have u0 := update (0 : Fin 4)
  have u1 := update (1 : Fin 4)
  have u2 := update (2 : Fin 4)
  have u3 := update (3 : Fin 4)
  change y 1 = y 0 + 1 at u0
  change y 2 = 2 * y 1 + b 1 at u1
  change y 3 = y 2 + 3 at u2
  change y 4 = 2 * y 3 + b 3 at u3
  have h4 := hsum 4 (by decide)
  omega

private theorem take_bulk_two (W : List Nat) (hW : W.length = 8)
    (x y : Nat) (U V : List Nat) :
    ((W ++ (x :: y :: U)) ++ V).take 10 = W ++ [x,y] := by
  have he : (W ++ (x :: y :: U)) ++ V = (W ++ [x,y]) ++ (U ++ V) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl : (W ++ [x,y]).length = 10 := by simp [hW]
  rw [he, List.take_append_of_le_length (by omega)]
  exact List.take_of_length_le (by omega)

private theorem actual_prefix (i : Fin 4) (y z : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt (10 + i.val))
      (word (10 + i.val) ++ (middleHead i.val :: y :: T))
      (word (11 + i.val) ++ (middleHead (i.val + 1) :: z :: U))) :
    prefixFrame (rightFrameAt (10 + i.val))
      (word (10 + i.val) ++ [middleHead i.val, y])
      (exitCarry T.reverse (rightFrameAt (10 + i.val)).highIn) =
      word (11 + i.val) ++ [middleHead (i.val + 1), z] := by
  have hi : (word (10 + i.val) ++ [middleHead i.val,y]) ++ T =
      word (10 + i.val) ++ (middleHead i.val :: y :: T) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hp := take_window_prefix (rightFrameAt (10 + i.val))
    (word (10 + i.val) ++ [middleHead i.val,y]) T
  rw [hi, ha.2.2.1] at hp
  simp only [List.length_append, List.length_cons, List.length_nil,
    bulk_length, no_crop i, List.nil_append] at hp
  rw [take_bulk_two _ (bulk_length _)] at hp
  exact hp.symm

/-- Four complete accepted physical edges and the five stated actual
tail carries cannot realize this middle segment of the scalar trace.
The same explicit y::T supplies the carry and prefix at each source.
All five cap rows are independently indexed; no row return is asserted. -/
theorem no_actual_middle_lift (R : Nat → List Nat) (y : Nat → Nat)
    (T : Nat → List Nat)
    (hrows : ∀ i, i < 5 → R (10 + i) = middleHead i :: y i :: T i)
    (hedges : ∀ i, i < 4 → Accept (rightFrameAt (10 + i))
      (word (10 + i) ++ R (10 + i)) (word (11 + i) ++ R (11 + i)))
    (htails : ∀ i, i < 5 →
      exitCarry (y i :: T i).reverse (rightFrameAt (10 + i)).highIn = 0) : False := by
  let b : Nat → Nat := fun i => exitCarry (T i).reverse (rightFrameAt (10 + i)).highIn
  have edges (i : Nat) (hi : i < 4) : Accept (rightFrameAt (10 + i))
      (word (10 + i) ++ (middleHead i :: y i :: T i))
      (word (11 + i) ++ (middleHead (i + 1) :: y (i + 1) :: T (i + 1))) := by
    have hn : R (11 + i) = middleHead (i + 1) :: y (i + 1) :: T (i + 1) := by
      simpa only [show 10 + (i + 1) = 11 + i by omega]
        using hrows (i + 1) (by omega)
    simpa only [hrows i (by omega), hn] using hedges i hi
  apply no_middle_prefix_lift y b
  · intro i hi
    have ha := edges i hi
    have hf := N76UniformCapGluing.table_shape ((10 + i) % 76) (Nat.mod_lt _ (by decide))
    have hhi : (rightFrameAt (10 + i)).highIn ≤ 1 := hf.highIn
    have hb := exit_bound (T i).reverse (rightFrameAt (10 + i)).highIn hhi
      (fun z hz => ha.1 z (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hz)))))
    dsimp only [b]
    omega
  · intro i hi
    simpa only [b, List.reverse_cons, exit_append, exitCarry] using htails i hi
  · intro i hi
    exact actual_prefix ⟨i,hi⟩ (y i) (y (i + 1)) (T i) (T (i + 1)) (edges i hi)

#print axioms no_middle_prefix_lift
#print axioms no_actual_middle_lift

end NeutralNineCap.EightBulkShiftOneHeadCoherence
