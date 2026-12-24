import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootDomain
import Lean

/-! Stronger necessary RIGHT root heads from the actual first eight edges.
The accepted phases0--3 prefix theorem is referenced unchanged. New work
covers phases4--7 and their joint scalar consequence. Arbitrary free tails,
their actual reverse carries, and all684 independently indexed rows remain.
This source is an uncompiled draft; no cap or exclusion is asserted. -/
namespace PeriodicCapReturn.RightRootEight
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Names for the already accepted arithmetic definitions, not new checks. -/
private def previousNext : Nat → Nat → Nat → Nat → Nat := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootDomain
      `PeriodicCapReturn.RightRootDomain.openingNext
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private def previousGuard : Nat → Nat → Nat → Prop := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootDomain
      `PeriodicCapReturn.RightRootDomain.openingGuard
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private def nextHead (s t x b : Nat) : Nat :=
  if t<4 then previousNext s t x b else
  match t with
  | 4 =>
      let u := ([14,16,6] : List Nat).getD s 0
      (x+u/10)%10+(u+(x+b)/10)%10
  | 5 => (x+1)%10+(x+b)%10
  | _ => x%10+([4,6,8] : List Nat).getD s 0+(x+b)/10

private def headGuard (t x b : Nat) : Prop :=
  if t<4 then previousGuard t x b else
    if t=5 then (x+b)/10=1 else True

private instance (t x b : Nat) : Decidable (headGuard t x b) := by
  change Decidable (if t<4 then
    (if t=1 then (x+b)/10=1 else if t=3 then (x+b)/10=0 else True)
      else if t=5 then (x+b)/10=1 else True)
  infer_instance

def phase7Head (s : Nat) : Nat := ([10,14,12] : List Nat).getD s 0

def rootHeads (s : Nat) : List Nat :=
  ([[6,15],
    [4,6,8,9,13,15,17],
    [2,3,4,6,7,9,11,12,13,15,16,18]] : List (List Nat)).getD s []

/-- Reuse the accepted bound for the SAME remaining-word carry. -/
private theorem source_bounds (t s x : Nat) (T Z : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++(x::T)) Z) :
    x≤18 ∧ exitCarry T.reverse (rightFrameAt t s).highIn≤1 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootDomain
      `PeriodicCapReturn.RightRootDomain.source_bounds
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)
      $(Lean.mkIdent `t) $(Lean.mkIdent `s) $(Lean.mkIdent `x)
      $(Lean.mkIdent `T) $(Lean.mkIdent `Z) $(Lean.mkIdent `h)))

/-- The old four prefix checks are consumed, never rerun in this module. -/
private theorem initial_step (s : Fin 3) (t : Fin 4) (x y : Nat)
    (T U : List Nat)
    (h : Accept (rightFrameAt t.val s.val) (word t.val s.val++(x::T))
      (word (t.val+1) s.val++(y::U))) :
    y=nextHead s.val t.val x
        (exitCarry T.reverse (rightFrameAt t.val s.val).highIn) ∧
      headGuard t.val x
        (exitCarry T.reverse (rightFrameAt t.val s.val).highIn) := by
  have ho : y=previousNext s.val t.val x
        (exitCarry T.reverse (rightFrameAt t.val s.val).highIn) ∧
      previousGuard t.val x
        (exitCarry T.reverse (rightFrameAt t.val s.val).highIn) := by
    run_tac
      let n := Lean.mkPrivateNameCore `P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootDomain
        `PeriodicCapReturn.RightRootDomain.opening_step
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)
        $(Lean.mkIdent `s) $(Lean.mkIdent `t) $(Lean.mkIdent `x) $(Lean.mkIdent `y)
        $(Lean.mkIdent `T) $(Lean.mkIdent `U) $(Lean.mkIdent `h)))
  simpa only [nextHead,headGuard,if_pos t.isLt] using ho

/- Only342 new local prefix cases: phases4,5,6, three cuts, one coefficient
and the actual binary carry from the unenumerated remaining free word. -/
private theorem later_prefix_checked :
    ∀ s : Fin 3, ∀ t : Fin 3, ∀ x : Fin 19, ∀ b : Fin 2,
      let u := 4+t.val
      let P := prefixFrame (rightFrameAt u s.val) (word u s.val++[x.val]) b.val
      P.getD 3 0=nextHead s.val u x.val b.val ∧
        (P.take 3=word (u+1) s.val → headGuard u x.val b.val) := by
  decide +kernel

/- The moved target fixes all four inspected cells at phase7. -/
private theorem phase7_prefix_checked :
    ∀ s : Fin 3, ∀ x : Fin 19, ∀ b : Fin 2,
      prefixFrame (rightFrameAt 7 s.val) (word 7 s.val++[x.val]) b.val =
        [cell 8 (s.val+2)]++word 8 s.val →
      x.val=phase7Head s.val ∧ b.val=1 := by
  decide +kernel

private def Scalar (s : Nat) : Prop :=
  ∀ x : Fin 19, ∀ b0 b1 b2 b3 b4 b5 b6 : Fin 2,
    let x1 := nextHead s 0 x.val b0.val
    let x2 := nextHead s 1 x1 b1.val
    let x3 := nextHead s 2 x2 b2.val
    let x4 := nextHead s 3 x3 b3.val
    let x5 := nextHead s 4 x4 b4.val
    let x6 := nextHead s 5 x5 b5.val
    let x7 := nextHead s 6 x6 b6.val
    headGuard 1 x1 b1.val → headGuard 3 x3 b3.val →
      headGuard 5 x5 b5.val → x7=phase7Head s → x.val∈rootHeads s

private instance (s : Nat) : Decidable (Scalar s) := by
  unfold Scalar
  infer_instance

/- The new joint implication is split by cut:2432 scalar assignments each.
These are local necessary equations, not full-word trajectory intervals. -/
private theorem scalar0 : Scalar 0 := by decide +kernel
private theorem scalar1 : Scalar 1 := by decide +kernel
private theorem scalar2 : Scalar 2 := by decide +kernel

private theorem scalar_checked (s : Fin 3) : Scalar s.val := by
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
  rcases hs with hs|hs|hs
  · rw [hs]; exact scalar0
  · rw [hs]; exact scalar1
  · rw [hs]; exact scalar2

private theorem later_step (s : Fin 3) (t : Fin 3) (x y : Nat)
    (T U : List Nat)
    (h : Accept (rightFrameAt (4+t.val) s.val) (word (4+t.val) s.val++(x::T))
      (word (4+t.val+1) s.val++(y::U))) :
    y=nextHead s.val (4+t.val) x
        (exitCarry T.reverse (rightFrameAt (4+t.val) s.val).highIn) ∧
      headGuard (4+t.val) x
        (exitCarry T.reverse (rightFrameAt (4+t.val) s.val).highIn) := by
  have hb := source_bounds (4+t.val) s.val x T _ h
  have hs : (word (4+t.val) s.val++[x])++T=word (4+t.val) s.val++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt (4+t.val) s.val)
    (word (4+t.val) s.val++[x]) T
  rw [hs,h.2.2.1] at hp
  have hl : (word (4+t.val) s.val++[x]).length=4 := rfl
  rw [hl] at hp
  have ht : (((rightFrameAt (4+t.val) s.val).targetLeft++
      (word (4+t.val+1) s.val++(y::U))++
      (rightFrameAt (4+t.val) s.val).targetRight).take 4) =
      word (4+t.val+1) s.val++[y] := by
    have he : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases he with he|he|he <;> simp only [he] <;> rfl
  rw [ht] at hp
  have hc := later_prefix_checked s t ⟨x,by omega⟩
    ⟨exitCarry T.reverse (rightFrameAt (4+t.val) s.val).highIn,by omega⟩
  dsimp only at hc
  have hg := congrArg (fun A : List Nat => A.getD 3 0) hp
  have htake := congrArg (List.take 3) hp
  dsimp only at hg htake
  have hget : (word (4+t.val+1) s.val++[y]).getD 3 0=y := rfl
  have hprefix : (word (4+t.val+1) s.val++[y]).take 3=word (4+t.val+1) s.val := rfl
  rw [hget] at hg
  rw [hprefix] at htake
  exact ⟨hg.trans hc.1,hc.2 htake.symm⟩

/-- The actual phase7 edge pins its first free source cell and tail carry. -/
theorem phase7_source_head (s : Fin 3) (x : Nat) (T Z : List Nat)
    (h : Accept (rightFrameAt 7 s.val) (word 7 s.val++(x::T))
      (word 8 s.val++Z)) :
    x=phase7Head s.val ∧ exitCarry T.reverse (rightFrameAt 7 s.val).highIn=1 := by
  have hb := source_bounds 7 s.val x T _ h
  have hs : (word 7 s.val++[x])++T=word 7 s.val++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt 7 s.val) (word 7 s.val++[x]) T
  rw [hs,h.2.2.1] at hp
  have hl : (word 7 s.val++[x]).length=4 := rfl
  rw [hl] at hp
  have ht : (((rightFrameAt 7 s.val).targetLeft++
      (word 8 s.val++Z)++(rightFrameAt 7 s.val).targetRight).take 4) =
      [cell 8 (s.val+2)]++word 8 s.val := by
    have he : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
    rcases he with he|he|he <;> simp only [he] <;> rfl
  rw [ht] at hp
  exact phase7_prefix_checked s ⟨x,by omega⟩
    ⟨exitCarry T.reverse (rightFrameAt 7 s.val).highIn,by omega⟩ hp.symm

/-- All eight premises share the actual successive rows. No suffix or
remaining-word carry is selected independently of its physical source. -/
theorem head_of_eight_edges (s : Fin 3) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat)
    (T0 T1 T2 T3 T4 T5 T6 T7 Z8 : List Nat)
    (h0 : Accept (rightFrameAt 0 s.val) (word 0 s.val++(x0::T0))
      (word 1 s.val++(x1::T1)))
    (h1 : Accept (rightFrameAt 1 s.val) (word 1 s.val++(x1::T1))
      (word 2 s.val++(x2::T2)))
    (h2 : Accept (rightFrameAt 2 s.val) (word 2 s.val++(x2::T2))
      (word 3 s.val++(x3::T3)))
    (h3 : Accept (rightFrameAt 3 s.val) (word 3 s.val++(x3::T3))
      (word 4 s.val++(x4::T4)))
    (h4 : Accept (rightFrameAt 4 s.val) (word 4 s.val++(x4::T4))
      (word 5 s.val++(x5::T5)))
    (h5 : Accept (rightFrameAt 5 s.val) (word 5 s.val++(x5::T5))
      (word 6 s.val++(x6::T6)))
    (h6 : Accept (rightFrameAt 6 s.val) (word 6 s.val++(x6::T6))
      (word 7 s.val++(x7::T7)))
    (h7 : Accept (rightFrameAt 7 s.val) (word 7 s.val++(x7::T7))
      (word 8 s.val++Z8)) :
    x0∈rootHeads s.val ∧ x7=phase7Head s.val ∧
      exitCarry T7.reverse (rightFrameAt 7 s.val).highIn=1 := by
  have b0 := source_bounds 0 s.val x0 T0 _ h0
  have b1 := source_bounds 1 s.val x1 T1 _ h1
  have b2 := source_bounds 2 s.val x2 T2 _ h2
  have b3 := source_bounds 3 s.val x3 T3 _ h3
  have b4 := source_bounds 4 s.val x4 T4 _ h4
  have b5 := source_bounds 5 s.val x5 T5 _ h5
  have b6 := source_bounds 6 s.val x6 T6 _ h6
  have e0 := initial_step s (0 : Fin 4) x0 x1 T0 T1 h0
  have e1 := initial_step s (1 : Fin 4) x1 x2 T1 T2 h1
  have e2 := initial_step s (2 : Fin 4) x2 x3 T2 T3 h2
  have e3 := initial_step s (3 : Fin 4) x3 x4 T3 T4 h3
  have e4 := later_step s (0 : Fin 3) x4 x5 T4 T5 h4
  have e5 := later_step s (1 : Fin 3) x5 x6 T5 T6 h5
  have e6 := later_step s (2 : Fin 3) x6 x7 T6 T7 h6
  have e7 := phase7_source_head s x7 T7 Z8 h7
  have hc := scalar_checked s ⟨x0,by omega⟩
    ⟨exitCarry T0.reverse (rightFrameAt 0 s.val).highIn,by omega⟩
    ⟨exitCarry T1.reverse (rightFrameAt 1 s.val).highIn,by omega⟩
    ⟨exitCarry T2.reverse (rightFrameAt 2 s.val).highIn,by omega⟩
    ⟨exitCarry T3.reverse (rightFrameAt 3 s.val).highIn,by omega⟩
    ⟨exitCarry T4.reverse (rightFrameAt 4 s.val).highIn,by omega⟩
    ⟨exitCarry T5.reverse (rightFrameAt 5 s.val).highIn,by omega⟩
    ⟨exitCarry T6.reverse (rightFrameAt 6 s.val).highIn,by omega⟩
  dsimp only at hc e0 e1 e2 e3 e4 e5 e6
  change x1=nextHead s.val 0 x0
      (exitCarry T0.reverse (rightFrameAt 0 s.val).highIn) ∧
    headGuard 0 x0 (exitCarry T0.reverse (rightFrameAt 0 s.val).highIn) at e0
  change x2=nextHead s.val 1 x1
      (exitCarry T1.reverse (rightFrameAt 1 s.val).highIn) ∧
    headGuard 1 x1 (exitCarry T1.reverse (rightFrameAt 1 s.val).highIn) at e1
  change x3=nextHead s.val 2 x2
      (exitCarry T2.reverse (rightFrameAt 2 s.val).highIn) ∧
    headGuard 2 x2 (exitCarry T2.reverse (rightFrameAt 2 s.val).highIn) at e2
  change x4=nextHead s.val 3 x3
      (exitCarry T3.reverse (rightFrameAt 3 s.val).highIn) ∧
    headGuard 3 x3 (exitCarry T3.reverse (rightFrameAt 3 s.val).highIn) at e3
  change x5=nextHead s.val 4 x4
      (exitCarry T4.reverse (rightFrameAt 4 s.val).highIn) ∧
    headGuard 4 x4 (exitCarry T4.reverse (rightFrameAt 4 s.val).highIn) at e4
  change x6=nextHead s.val 5 x5
      (exitCarry T5.reverse (rightFrameAt 5 s.val).highIn) ∧
    headGuard 5 x5 (exitCarry T5.reverse (rightFrameAt 5 s.val).highIn) at e5
  change x7=nextHead s.val 6 x6
      (exitCarry T6.reverse (rightFrameAt 6 s.val).highIn) ∧
    headGuard 6 x6 (exitCarry T6.reverse (rightFrameAt 6 s.val).highIn) at e6
  rw [←e0.1,←e1.1,←e2.1,←e3.1,←e4.1,←e5.1,←e6.1] at hc
  exact ⟨hc e1.2 e3.2 e5.2 e7.1,e7⟩

private theorem rows_nonempty (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s.val) R) (h0 : R 0≠[])
    (t : Nat) (ht : t<684) : R t≠[] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootDomain
      `PeriodicCapReturn.RightRootDomain.rows_nonempty
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)
      $(Lean.mkIdent `s) $(Lean.mkIdent `R) $(Lean.mkIdent `h)
      $(Lean.mkIdent `h0) $(Lean.mkIdent `t) $(Lean.mkIdent `ht)))

/-- Arbitrary-width original684 caps satisfy the stronger root alphabet.
The original premise retains the genuine683-to0 edge and independent rows. -/
theorem returning_right_root_head684 (s : Fin 3) (R : Nat → List Nat)
    (x : Nat) (T : List Nat) (hz : R 0=x::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    x∈rootHeads s.val ∧ (R 7).headD 0=phase7Head s.val ∧
      exitCarry (R 7).tail.reverse (rightFrameAt 7 s.val).highIn=1 := by
  have hn : R 0≠[] := by rw [hz]; simp
  obtain ⟨x1,T1,h1⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 1 (by decide))
  obtain ⟨x2,T2,h2⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 2 (by decide))
  obtain ⟨x3,T3,h3⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 3 (by decide))
  obtain ⟨x4,T4,h4⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 4 (by decide))
  obtain ⟨x5,T5,h5⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 5 (by decide))
  obtain ⟨x6,T6,h6⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 6 (by decide))
  obtain ⟨x7,T7,h7⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 7 (by decide))
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  have e6 := h 6 (by decide)
  have e7 := h 7 (by decide)
  change Accept (rightFrameAt 0 s.val) (word 0 s.val++R 0) (word 1 s.val++R 1) at e0
  change Accept (rightFrameAt 1 s.val) (word 1 s.val++R 1) (word 2 s.val++R 2) at e1
  change Accept (rightFrameAt 2 s.val) (word 2 s.val++R 2) (word 3 s.val++R 3) at e2
  change Accept (rightFrameAt 3 s.val) (word 3 s.val++R 3) (word 4 s.val++R 4) at e3
  change Accept (rightFrameAt 4 s.val) (word 4 s.val++R 4) (word 5 s.val++R 5) at e4
  change Accept (rightFrameAt 5 s.val) (word 5 s.val++R 5) (word 6 s.val++R 6) at e5
  change Accept (rightFrameAt 6 s.val) (word 6 s.val++R 6) (word 7 s.val++R 7) at e6
  change Accept (rightFrameAt 7 s.val) (word 7 s.val++R 7) (word 8 s.val++R 8) at e7
  rw [hz,h1] at e0
  rw [h1,h2] at e1
  rw [h2,h3] at e2
  rw [h3,h4] at e3
  rw [h4,h5] at e4
  rw [h5,h6] at e5
  rw [h6,h7] at e6
  rw [h7] at e7
  have hh := head_of_eight_edges s x x1 x2 x3 x4 x5 x6 x7
    T T1 T2 T3 T4 T5 T6 T7 (R 8) e0 e1 e2 e3 e4 e5 e6 e7
  simpa only [h7,List.headD_cons,List.tail_cons] using hh

theorem checked_right_root_head684 (s : Fin 3) (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t s.val) left right=true)
    (x : Nat) (T : List Nat) (hz : right.getD 0 []=x::T) :
    x∈rootHeads s.val ∧ (right.getD 7 []).headD 0=phase7Head s.val ∧
      exitCarry (right.getD 7 []).tail.reverse (rightFrameAt 7 s.val).highIn=1 :=
  returning_right_root_head684 s (fun t=>right.getD t []) x T hz
    (PeriodicCapReturn.capsB_sound 684 (fun t=>tile t s.val) left right h).2

#print axioms later_prefix_checked
#print axioms phase7_prefix_checked
#print axioms scalar0
#print axioms scalar1
#print axioms scalar2
#print axioms phase7_source_head
#print axioms head_of_eight_edges
#print axioms returning_right_root_head684
#print axioms checked_right_root_head684
end PeriodicCapReturn.RightRootEight
