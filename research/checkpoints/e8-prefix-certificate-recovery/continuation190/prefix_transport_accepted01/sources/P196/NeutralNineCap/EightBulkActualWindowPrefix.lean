import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Exact finite-window interface for the original E8 prefix relation.
Only the displayed window is required. Its targetLeft crop, original
304-phase frame and the reverse carry of the SAME omitted source tail
are retained. No right-cap return or Native625 incidence is assumed or
established. Finite-state cycle extraction is a separate theorem.
-/
namespace NeutralNineCap.EightBulkActualWindowPrefix

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixLift

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The exact seven-prefix edge is equivalent to the first fifteen
coefficients of the original framed window. The target crop is still
present; the source inlet is calculated from the actual omitted tail.
Neither complete Accept guards nor a complete target/right return are
premises. -/
theorem actual_window_seven_step_iff (t : Nat) (R Z : List Nat)
    (hR : 7 <= R.length) (hZ : 7 <= Z.length) :
    Step (EightBulkTwoColumnGraph.clock t) (R.take 7) (Z.take 7)
      (exitCarry (R.drop 7).reverse (rightFrameAt t).highIn) <->
    (frameWindow (rightFrameAt t) (word t ++ R)).take 15 =
      ((rightFrameAt t).targetLeft ++ word (t+1) ++ Z).take 15 := by
  have hRlen : (R.take 7).length = 7 := by
    simp only [List.length_take, Nat.min_eq_left hR]
  have hZlen : (Z.take 7).length = 7 := by
    simp only [List.length_take, Nat.min_eq_left hZ]
  have hp := take_window_prefix (rightFrameAt t)
    (word t ++ R.take 7) (R.drop 7)
  rw [List.append_assoc, List.take_append_drop] at hp
  have hlen : (word t ++ R.take 7).length = 15 := by
    simp only [List.length_append, existingPrefixWordLength, hRlen, Nat.reduceAdd]
  rw [hlen] at hp
  have ht :
      ((rightFrameAt t).targetLeft ++ word (t+1) ++ Z).take 15 =
      ((rightFrameAt t).targetLeft ++ word (t+1) ++ Z.take 7).take 15 := by
    calc
      _ = (((rightFrameAt t).targetLeft ++ word (t+1) ++ Z.take 7) ++
          Z.drop 7).take 15 := by
        simp only [List.append_assoc, List.take_append_drop]
      _ = _ := List.take_append_of_le_length (by
        simp only [List.length_append, existingPrefixWordLength, hZlen]
        omega)
  change
    (prefixFrame (rightFrameAt (t%304)) (word (t%304) ++ R.take 7)
        (exitCarry (R.drop 7).reverse (rightFrameAt t).highIn) =
      ((rightFrameAt (t%304)).targetLeft ++
        word (EightBulkRotation.next (t%304)) ++ Z.take 7).take
          (8+(R.take 7).length)) <-> _
  rw [existingPrefixFrameClock t, existingPrefixWordClock t,
    existingPrefixNextWordClock t, hRlen]
  rw [hp, ht]

/-- A finite actual E8 window trace supplies every well-formed prefix
state and every exact Step needed by a separate cycle-extraction
argument. Endpoint prefix equality, omitted-carry equality, and a full
physical return are not needed here. The displayed head is the actual
head, so a wrong-head hypothesis is preserved without translation. -/
theorem finite_actual_window_prefix_trace (n : Nat) (R : Nat -> List Nat)
    (hwidth : forall t, t <= n -> 7 <= (R t).length)
    (hbound : forall t, t <= n -> bounded (R t))
    (hwindow : forall t, t < n ->
      (frameWindow (rightFrameAt t) (word t ++ R t)).take 15 =
        ((rightFrameAt t).targetLeft ++ word (t+1) ++ R (t+1)).take 15) :
    (forall t, t <= n ->
      ((R t).take 7).length = 7 /\
      bounded ((R t).take 7) /\
      exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn <= 1 /\
      ((R t).take 7).headD 0 = (R t).headD 0) /\
    (forall t, t < n ->
      Step (EightBulkTwoColumnGraph.clock t) ((R t).take 7)
        ((R (t+1)).take 7)
        (exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn)) := by
  constructor
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_take, Nat.min_eq_left (hwidth t ht)]
    · intro x hx
      exact hbound t ht x (List.mem_of_mem_take hx)
    · exact exit_bound _ _
        (table_shape (t%76) (Nat.mod_lt _ (by decide))).highIn
        (fun x hx => hbound t ht x
          (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
    · cases (R t) <;> rfl
  · intro t ht
    exact (actual_window_seven_step_iff t (R t) (R (t+1))
      (hwidth t (by omega)) (hwidth (t+1) (by omega))).mpr (hwindow t ht)

#print axioms actual_window_seven_step_iff
#print axioms finite_actual_window_prefix_trace

end NeutralNineCap.EightBulkActualWindowPrefix
