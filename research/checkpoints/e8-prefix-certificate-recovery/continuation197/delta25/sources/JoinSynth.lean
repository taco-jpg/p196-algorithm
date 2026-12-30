import Crossing
import LapOrbit

/-! Exact split synthesis for T80. Neither donor need complete a physical lap:
the first supplies exterior strips, the second supplies the central strips.
Only their interface traces, partial seam equalities and final splice must
match. The actual merged word is checked by the original Lap semantics. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

def joinRow (A B : Nat → List Nat) (u v k : Nat) : List Nat :=
  splice (offset (k+1)+u) (offset (k+1)+v) (A k) (B k)

def OuterMatch (a : Nat) (X Y : List Nat) : Prop :=
  X.take a = Y.take a ∧ X.drop (X.length-a) = Y.drop (Y.length-a)

theorem join_steps (A B : Nat → List Nat) (u v k : Nat)
    (ha : offset (k+1)+u ≤ (A k).length)
    (hb : 2*(offset (k+1)+v)+2 ≤ (B k).length)
    (hp : ∀ i, i < 8 →
      record i (place (k+1) i+u) (run (A k) i) =
        record i (place (k+1) i+v) (run (B k) i))
    (i : Nat) (hi : i ≤ 8) :
    run (joinRow A B u v k) i =
      splice (place (k+1) i+u) (place (k+1) i+v) (run (A k) i) (run (B k) i) := by
  induction i with
  | zero =>
    rw [run,run,run]
    have h1 : place (k+1) 0+u = 20*1+(offset (k+1)+u) := by unfold place; omega
    have h2 : place (k+1) 0+v = 20*1+(offset (k+1)+v) := by unfold place; omega
    rw [h1,h2,splice_frame 1 ha (by omega)]
    rfl
  | succ i ih =>
    have hh := hp i (by omega)
    have h1 : place (k+1) i+u < (run (A k) i).length := by
      rw [run_length]
      unfold place
      omega
    have h2 : 2*(place (k+1) i+v) < (run (B k) i).length := by
      rw [run_length]
      unfold place
      omega
    rw [run,ih (by omega),run,run,place_step,
      show place (k+1) i+moveAt i+u = place (k+1) i+u+moveAt i by omega,
      show place (k+1) i+moveAt i+v = place (k+1) i+v+moveAt i by omega]
    exact inside_splice i (by unfold place; omega) h1 (by unfold place; omega) h2 hh

theorem join_edge (A B : Nat → List Nat) (u v k : Nat)
    (ha : offset (k+1)+u ≤ (A k).length)
    (hb : 2*(offset (k+1)+v)+2 ≤ (B k).length)
    (ha' : offset (k+2)+u ≤ (A (k+1)).length)
    (hb' : 2*(offset (k+2)+v) ≤ (B (k+1)).length)
    (hp : ∀ i, i < 8 →
      record i (place (k+1) i+u) (run (A k) i) =
        record i (place (k+1) i+v) (run (B k) i))
    (ho : OuterMatch (place (k+1) 8+u) (run (A k) 8)
      (frame (1+gain (k+1)) (A (k+1))))
    (hc : coreAt (place (k+1) 8+v) (run (B k) 8) =
      coreAt (place (k+1) 8+v) (frame (1+gain (k+1)) (B (k+1)))) :
    run (joinRow A B u v k) 8 = frame (1+gain (k+1)) (joinRow A B u v (k+1)) := by
  rw [join_steps A B u v k ha hb hp 8 (by decide)]
  have he : splice (place (k+1) 8+u) (place (k+1) 8+v) (run (A k) 8) (run (B k) 8) =
      splice (place (k+1) 8+u) (place (k+1) 8+v) (frame (1+gain (k+1)) (A (k+1)))
        (frame (1+gain (k+1)) (B (k+1))) := by
    unfold OuterMatch at ho
    unfold splice
    rw [ho.1,ho.2,hc]
  rw [he,place_end,
    show 20*(1+gain (k+1))+offset (k+1+1)+u =
      20*(1+gain (k+1))+(offset (k+2)+u) by rw [Nat.add_assoc],
    show 20*(1+gain (k+1))+offset (k+1+1)+v =
      20*(1+gain (k+1))+(offset (k+2)+v) by rw [Nat.add_assoc],
    splice_frame _ ha' hb']
  rfl

theorem join_lap (A B : Nat → List Nat) (u v : Nat)
    (ha : ∀ k, k ≤ 10 → offset (k+1)+u ≤ (A k).length)
    (hb : ∀ k, k ≤ 10 → 2*(offset (k+1)+v)+2 ≤ (B k).length)
    (hp : ∀ k, k < 10 → ∀ i, i < 8 →
      record i (place (k+1) i+u) (run (A k) i) =
        record i (place (k+1) i+v) (run (B k) i))
    (ho : ∀ k, k < 10 → OuterMatch (place (k+1) 8+u) (run (A k) 8)
      (frame (1+gain (k+1)) (A (k+1))))
    (hc : ∀ k, k < 10 → coreAt (place (k+1) 8+v) (run (B k) 8) =
      coreAt (place (k+1) 8+v) (frame (1+gain (k+1)) (B (k+1))))
    (hclose : joinRow A B u v 10 = joinRow A B u v 0) :
    Lap (joinRow A B u v 0) (joinRow A B u v 0) := by
  have h (k : Nat) (hk : k ≤ 10) : sweep (joinRow A B u v 0) k = (joinRow A B u v k,true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sweep,ih (by omega),join_edge A B u v k (ha k (by omega))
        (hb k (by omega)) (ha (k+1) hk) (by have := hb (k+1) hk; change 2*(offset (k+2)+v)+2 ≤ (B (k+1)).length at this; omega)
        (hp k (by omega)) (ho k (by omega)) (hc k (by omega)),
        strip_frame]
      simp
  exact (h 10 (by decide)).trans (congrArg (fun x => (x,true)) hclose)

theorem join_parity (A B : Nat → List Nat) (u v : Nat)
    (ha : u ≤ (A 0).length) (hb : 2*v ≤ (B 0).length) :
    (joinRow A B u v 0).length % 2 = (B 0).length % 2 := by
  have h : (joinRow A B u v 0).length + 2*v = (B 0).length + 2*u := by
    unfold joinRow
    rw [show offset (0+1) = 0 by decide, Nat.zero_add, Nat.zero_add]
    exact splice_length ha hb
  omega

theorem joined_seed {A B : Nat → List Nat} {u v : Nat}
    (hl : Lap (joinRow A B u v 0) (joinRow A B u v 0))
    (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q (joinRow A B u v 0)) ∧
      Lychrel 10 (val 10 (template 0 q (joinRow A B u v 0))) ∧
      wordIter 80 (template 0 q (joinRow A B u v 0)) =
        template 0 (q+1) (joinRow A B u v 0) := by
  have ht := (trial_split _).mpr (Or.inl hl)
  exact ⟨(trial_seed ht q hq).1,(trial_seed ht q hq).2,
    lap_actual hl (lap_target hl).1 q hq⟩

end Rec0Rotation
