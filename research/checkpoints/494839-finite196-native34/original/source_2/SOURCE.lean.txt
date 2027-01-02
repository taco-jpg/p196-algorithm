import P196.OriginalMotifScalarSignDebtCountersegments

/-!
Exact obstruction to inverting uniform right padding from positive endpoint
stock alone. Reuse the two original complete countersegment growth edges.
After removing the first matched source right-cap coefficient, the exposed
15/3 cannot be read at any original scalar-six/twelve loop port.
Thus the peeled input has no complete outgoing edge to ANY target.
This is a local obstruction, not a complete returned-cycle counterexample.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarRightPeelObstruction

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifScalarSignDebtCountersegments

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem initial_path_low {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  exact hl

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private theorem edge_scalar_carries {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port.low = q / 10 ∧ e.port.high = q / 10 := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hl := initial_path_low e.prefixPath
  have hlo := congrArg State.low he.2.2.2.2
  change e.port.low = (q + e.port.low) / 10 at hlo
  have hhi := he.2.2.1
  have hhigh := he.2.2.2.1
  rcases hq with rfl | rfl <;> constructor <;> omega

private theorem head_transition
    {s t : State} {r : Nat} {rs ys : List Nat}
    (hp : PairPath s (r :: rs) ys t) :
    ∃ u : State, Transition s r u := by
  cases hp with
  | cons he ht => exact ⟨_, he⟩

private theorem alias_head_no_edge
    {a b : Frame} (e : MotifEdge a b) (q : Nat)
    (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (R : List Nat)
    (hr : a.right = (if q = 6 then 15 else 3) :: R) : False := by
  have hc := (edge_scalar_carries e q hq hm).2
  have hp : PairPath e.port ((if q = 6 then 15 else 3) :: R)
      e.outRight e.finish := by
    simpa only [hr] using e.suffix
  rcases hq with rfl | rfl
  · change PairPath e.port (15 :: R) e.outRight e.finish at hp
    obtain ⟨u, he⟩ := head_transition hp
    have hu := he.2.2.1
    have hh := he.2.2.2.1
    change e.port.high = 0 at hc
    omega
  · change PairPath e.port (3 :: R) e.outRight e.finish at hp
    obtain ⟨u, he⟩ := head_transition hp
    have hu := he.2.2.1
    have hh := he.2.2.2.1
    change e.port.high = 1 at hc
    omega

theorem positive_right_stock_does_not_allow_peeling :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[10,5,15,6], [6], [6,15,1], some 4⟩ : Frame) ∧
      b = (⟨[1,6,11,12], [12], [12,7,5], none⟩ : Frame) ∧
      0 < (a.right.takeWhile (fun q => decide (q = 6))).length ∧
      0 < (b.right.takeWhile (fun q => decide (q = 12))).length ∧
      ∀ z : Frame,
        MotifEdge (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame) z →
        False := by
  obtain ⟨u, v, a, b, w, e0, e1, e, e3, hu, hv, ha, hb, hrest⟩ :=
    positive_birth_sign_switch_without_flat_debt
  refine ⟨a, b, e, ha, hb, ?_, ?_, ?_⟩
  · rw [ha]
    decide
  · rw [hb]
    decide
  · intro z he
    have hm :
        (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame).motif = [6] := by
      rw [ha]
    have hr :
        (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame).right =
          (if (6 : Nat) = 6 then 15 else 3) :: [1] := by
      rw [ha] <;> rfl
    exact alias_head_no_edge he 6 (Or.inl rfl) hm [1] hr

theorem negative_right_stock_does_not_allow_peeling :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[13,10,3,12], [12], [12,3,17], some 6⟩ : Frame) ∧
      b = (⟨[4,5,4,6], [6], [6,11,14], none⟩ : Frame) ∧
      0 < (a.right.takeWhile (fun q => decide (q = 12))).length ∧
      0 < (b.right.takeWhile (fun q => decide (q = 6))).length ∧
      ∀ z : Frame,
        MotifEdge (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame) z →
        False := by
  obtain ⟨u, v, a, b, w, e0, e1, e, e3, hu, hv, ha, hb, hrest⟩ :=
    negative_birth_sign_switch_without_flat_debt
  refine ⟨a, b, e, ha, hb, ?_, ?_, ?_⟩
  · rw [ha]
    decide
  · rw [hb]
    decide
  · intro z he
    have hm :
        (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame).motif = [12] := by
      rw [ha]
    have hr :
        (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame).right =
          (if (12 : Nat) = 6 then 15 else 3) :: [17] := by
      rw [ha] <;> rfl
    exact alias_head_no_edge he 12 (Or.inr rfl) hm [17] hr

#print axioms P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling
#print axioms P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling

end P196.OriginalMotifScalarRightPeelObstruction
