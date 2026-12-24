import P196.Periodic.Bulk.BulkLinearCharges.Updates
import P196.Bands.MultiCounterJunction.Transducer

/-! The symbolic cyclic equations follow from the original schoolbook
TStep relation. Thus the multiplier laws apply to actual cyclic carries,
without assuming their signed update formula. -/

namespace PaperBulkLinearCharges

open MovingCorridorFlux PaperAffineRuns MultiCounterJunction

def ActualBulk (b m : Nat) (g : Bool) (P V a d : Nat → Nat) : Prop :=
  (∀ i, i < m → (P i + a i) / b = a (next m i)) ∧
  (∀ i, i < m → (P i + d i) / b = d (prev m i)) ∧
  ∀ i, i < m → V i = (P i + a i) % b +
    (if g then (P (prev m i) + d (prev m i)) % b else (P i + d i) % b)

theorem tstep_cyclic_data (b m : Nat) (g : Bool) (P V : Nat → Nat) (s : Nat → TState)
    (h : ∀ i, i < m → TStep b (if g then 1 else 0) (P i) (V i) (s i) (s (next m i)))
    (i : Nat) (hi : i < m) :
    (P i + (s i).a) / b = (s (next m i)).a ∧
    (P i + (s (next m i)).h) / b = (s i).h ∧
    (s (next m i)).z = (P i + (s (next m i)).h) % b ∧
    V i = (P i + (s i).a) % b +
      (if g then (s i).z else (P i + (s (next m i)).h) % b) := by
  obtain ⟨r, _, hh, hv, hs⟩ := h i hi
  have ha := congrArg TState.a hs
  have hr := congrArg TState.h hs
  have hz := congrArg TState.z hs
  dsimp only at ha hr hz
  rw [← hr] at hh hv hz
  refine ⟨ha.symm, hh, hz, ?_⟩
  cases g <;> simpa using hv

theorem actual_of_tsteps (b m : Nat) (hm : 0 < m) (g : Bool)
    (P V : Nat → Nat) (s : Nat → TState)
    (h : ∀ i, i < m → TStep b (if g then 1 else 0) (P i) (V i) (s i) (s (next m i))) :
    ActualBulk b m g P V (fun i => (s i).a) (fun i => (s (next m i)).h) := by
  have hd := tstep_cyclic_data b m g P V s h
  refine ⟨fun i hi => (hd i hi).1, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [next_prev m i hm hi]
    exact (hd i hi).2.1
  · intro i hi
    have hp := (hd (prev m i) (prev_lt m i hm)).2.2.1
    rw [next_prev m i hm hi] at hp
    have hv := (hd i hi).2.2.2
    dsimp only
    rw [next_prev m i hm hi]
    rwa [hp] at hv

theorem digit_balance (b x c out : Nat) (h : (x + c) / b = out) :
    (((x + c) % b : Nat) : Int) = (x : Int) + c - (b : Int) * out := by
  have hh := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div (x + c) b)
  dsimp only at hh
  rw [h] at hh
  simp only [Int.natCast_add, Int.natCast_mul] at hh
  omega

theorem actual_bulk_formula (b m : Nat) (hm : 0 < m) (g : Bool)
    (P V a d : Nat → Nat) (h : ActualBulk b m g P V a d) (i : Nat) (hi : i < m) :
    (V i : Int) = bulk b m g (fun j => (P j : Int))
      (fun j => (a j : Int)) (fun j => (d j : Int)) i := by
  have hl := digit_balance b (P i) (a i) (a (next m i)) (h.1 i hi)
  have hr := digit_balance b (P i) (d i) (d (prev m i)) (h.2.1 i hi)
  have hp := digit_balance b (P (prev m i)) (d (prev m i))
    (d (prev m (prev m i))) (h.2.1 (prev m i) (prev_lt m i hm))
  have hv := congrArg (fun n : Nat => (n : Int)) (h.2.2 i hi)
  dsimp only at hv
  cases g <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    Int.natCast_add] at hv ⊢
  · unfold bulk bulk0
    simp only [Bool.false_eq_true, if_false]
    rw [hv, hl, hr, Int.mul_add]
    omega
  · unfold bulk bulk1
    simp only [Bool.true_eq, if_true]
    rw [hv, hl, hp, Int.mul_add]
    omega

theorem actual_bulk_multiplier (b m : Nat) (hm : 0 < m) (g : Bool)
    (M : Int) (q : Nat → Int) (hq : Cancellation b M m q)
    (P V a d : Nat → Nat) (h : ActualBulk b m g P V a d) :
    Cong M (dot m q (fun i => (V i : Int)))
      ((if g then (b : Int) + 1 else 2) * dot m q (fun i => (P i : Int))) := by
  have he : dot m q (fun i => (V i : Int)) =
      dot m q (bulk b m g (fun i => (P i : Int)) (fun i => (a i : Int)) (fun i => (d i : Int))) := by
    apply sum_congr
    intro i hi
    exact congrArg (q i * ·) (actual_bulk_formula b m hm g P V a d h i hi)
  rw [he]
  cases g with
  | false =>
    simpa only [bulk, Bool.false_eq_true, if_false] using
      multiplier_zero hm hq (fun i => (P i : Int)) (fun i => (a i : Int)) (fun i => (d i : Int))
  | true =>
    simpa only [bulk, Bool.true_eq, if_true] using
      multiplier_one hm hq (fun i => (P i : Int)) (fun i => (a i : Int)) (fun i => (d i : Int))

/-- Direct source bridge: genuine cyclic schoolbook transitions imply
the charge law; no signed coefficient update is a caller premise. -/
theorem cyclic_tstep_multiplier (b m : Nat) (hm : 0 < m) (g : Bool)
    (M : Int) (q : Nat → Int) (hq : Cancellation b M m q)
    (P V : Nat → Nat) (s : Nat → TState)
    (h : ∀ i, i < m → TStep b (if g then 1 else 0) (P i) (V i) (s i) (s (next m i))) :
    Cong M (dot m q (fun i => (V i : Int)))
      ((if g then (b : Int) + 1 else 2) * dot m q (fun i => (P i : Int))) :=
  actual_bulk_multiplier b m hm g M q hq P V _ _ (actual_of_tsteps b m hm g P V s h)

#print axioms actual_of_tsteps
#print axioms actual_bulk_formula
#print axioms actual_bulk_multiplier
#print axioms cyclic_tstep_multiplier

end PaperBulkLinearCharges
