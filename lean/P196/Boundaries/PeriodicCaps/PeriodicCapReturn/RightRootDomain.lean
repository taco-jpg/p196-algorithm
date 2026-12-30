import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Width
import P196.Boundaries.Seam228.SpatialThreeBulk.Caps
import P196.Boundaries.Seam152.CarrySeparation.RenewalPrefixBarrier

/-! Necessary boundaries of complete 684-edge spatial-three RIGHT caps.
The closing predecessor is row683, and all rows stay independently indexed.
Only short physical prefixes and bounded scalar carry equations are checked.
This source is UNCOMPILED; no cap, exclusion, or native census is asserted. -/
namespace PeriodicCapReturn.RightRootDomain
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk PeriodicCapGluing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def rootHeads (s : Nat) : List Nat :=
  ([[5,6,7,9,14,15,16],
    [3,4,5,6,7,8,9,12,13,14,15,16,17,18],
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]] :
      List (List Nat)).getD s []

private def openingNext (s t x b : Nat) : Nat :=
  match t with
  | 0 => x%10+([4,6,8] : List Nat).getD s 0+(x+b)/10
  | 1 => (x+1)%10+(x+b)%10
  | 2 =>
      let u := ([6,2,10] : List Nat).getD s 0
      (x+u/10)%10+(u+(x+b)/10)%10
  | _ => x%10+(x+b)%10

private def openingGuard (t x b : Nat) : Prop :=
  if t=1 then (x+b)/10=1 else if t=3 then (x+b)/10=0 else True

private instance (t x b : Nat) : Decidable (openingGuard t x b) := by
  unfold openingGuard
  infer_instance

/- This is only the four-cell prefix of one original edge, for its actual
binary remaining-word carry. It is not a trajectory or root-word census. -/
private theorem opening_prefix_checked :
    ∀ s : Fin 3, ∀ t : Fin 4, ∀ x : Fin 19, ∀ b : Fin 2,
      let P := prefixFrame (rightFrameAt t.val s.val)
        (word t.val s.val++[x.val]) b.val
      P.getD 3 0=openingNext s.val t.val x.val b.val ∧
        (P.take 3=word (t.val+1) s.val → openingGuard t.val x.val b.val) := by
  decide +kernel

/- At the actual closing phase the four-cell target prefix is fixed.
There are 3*19*2 local coefficient/carry cases, with no suffix enumeration. -/
private theorem closing_prefix_checked :
    ∀ s : Fin 3, ∀ x : Fin 19, ∀ b : Fin 2,
      prefixFrame (rightFrameAt 227 s.val) (word 227 s.val++[x.val]) b.val =
        [cell 0 (s.val+2)]++word 0 s.val →
      x.val=11+s.val ∧ b.val=1 := by
  decide +kernel

private theorem opening_scalar_checked :
    ∀ s : Fin 3, ∀ x : Fin 19, ∀ b0 b1 b2 b3 : Fin 2,
      let x1 := openingNext s.val 0 x.val b0.val
      let x2 := openingNext s.val 1 x1 b1.val
      let x3 := openingNext s.val 2 x2 b2.val
      openingGuard 1 x1 b1.val → openingGuard 3 x3 b3.val →
      x.val∈rootHeads s.val ∧ (s.val=0 → x.val=9 → b0.val=1) := by
  decide +kernel

private theorem source_bounds (t s x : Nat) (T Z : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++(x::T)) Z) :
    x≤18 ∧ exitCarry T.reverse (rightFrameAt t s).highIn≤1 := by
  refine ⟨h.1 x (List.mem_append_right _ List.mem_cons_self),?_⟩
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  apply exit_bound _ _ hf.highIn
  intro y hy
  exact h.1 y (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_reverse.mp hy)))

private theorem opening_step (s : Fin 3) (t : Fin 4) (x y : Nat)
    (T U : List Nat)
    (h : Accept (rightFrameAt t.val s.val) (word t.val s.val++(x::T))
      (word (t.val+1) s.val++(y::U))) :
    y=openingNext s.val t.val x
        (exitCarry T.reverse (rightFrameAt t.val s.val).highIn) ∧
      openingGuard t.val x
        (exitCarry T.reverse (rightFrameAt t.val s.val).highIn) := by
  have hb := source_bounds t.val s.val x T _ h
  have hs : (word t.val s.val++[x])++T=word t.val s.val++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt t.val s.val)
    (word t.val s.val++[x]) T
  rw [hs,h.2.2.1] at hp
  have hl : (word t.val s.val++[x]).length=4 := rfl
  rw [hl] at hp
  have ht : (((rightFrameAt t.val s.val).targetLeft++
      (word (t.val+1) s.val++(y::U))++
      (rightFrameAt t.val s.val).targetRight).take 4) =
      word (t.val+1) s.val++[y] := by
    have he : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 := by omega
    rcases he with he|he|he|he <;> simp only [he] <;> rfl
  rw [ht] at hp
  have hc := opening_prefix_checked s t ⟨x,by omega⟩
    ⟨exitCarry T.reverse (rightFrameAt t.val s.val).highIn,by omega⟩
  dsimp only at hc
  have hg := congrArg (fun A : List Nat => A.getD 3 0) hp
  have htake := congrArg (List.take 3) hp
  dsimp only at hg htake
  have hget : (word (t.val+1) s.val++[y]).getD 3 0=y := rfl
  have hprefix : (word (t.val+1) s.val++[y]).take 3=word (t.val+1) s.val := rfl
  rw [hget] at hg
  rw [hprefix] at htake
  exact ⟨hg.trans hc.1,hc.2 htake.symm⟩

/-- The actual four opening edges restrict the root head and retain
the neutral-nine case's actual reverse tail carry. -/
theorem head_of_four_edges (s : Fin 3) (x0 x1 x2 x3 x4 : Nat)
    (T0 T1 T2 T3 T4 : List Nat)
    (h0 : Accept (rightFrameAt 0 s.val) (word 0 s.val++(x0::T0))
      (word 1 s.val++(x1::T1)))
    (h1 : Accept (rightFrameAt 1 s.val) (word 1 s.val++(x1::T1))
      (word 2 s.val++(x2::T2)))
    (h2 : Accept (rightFrameAt 2 s.val) (word 2 s.val++(x2::T2))
      (word 3 s.val++(x3::T3)))
    (h3 : Accept (rightFrameAt 3 s.val) (word 3 s.val++(x3::T3))
      (word 4 s.val++(x4::T4))) :
    x0∈rootHeads s.val ∧
      (s.val=0 → x0=9 → exitCarry T0.reverse (rightFrameAt 0 s.val).highIn=1) := by
  have b0 := source_bounds 0 s.val x0 T0 _ h0
  have b1 := source_bounds 1 s.val x1 T1 _ h1
  have b2 := source_bounds 2 s.val x2 T2 _ h2
  have b3 := source_bounds 3 s.val x3 T3 _ h3
  have e0 := opening_step s (0 : Fin 4) x0 x1 T0 T1 h0
  have e1 := opening_step s (1 : Fin 4) x1 x2 T1 T2 h1
  have e2 := opening_step s (2 : Fin 4) x2 x3 T2 T3 h2
  have e3 := opening_step s (3 : Fin 4) x3 x4 T3 T4 h3
  have hc := opening_scalar_checked s ⟨x0,by omega⟩
    ⟨exitCarry T0.reverse (rightFrameAt 0 s.val).highIn,by omega⟩
    ⟨exitCarry T1.reverse (rightFrameAt 1 s.val).highIn,by omega⟩
    ⟨exitCarry T2.reverse (rightFrameAt 2 s.val).highIn,by omega⟩
    ⟨exitCarry T3.reverse (rightFrameAt 3 s.val).highIn,by omega⟩
  dsimp only at hc e0 e1 e2 e3
  change x1=openingNext s.val 0 x0
      (exitCarry T0.reverse (rightFrameAt 0 s.val).highIn) ∧
    openingGuard 0 x0
      (exitCarry T0.reverse (rightFrameAt 0 s.val).highIn) at e0
  change x2=openingNext s.val 1 x1
      (exitCarry T1.reverse (rightFrameAt 1 s.val).highIn) ∧
    openingGuard 1 x1
      (exitCarry T1.reverse (rightFrameAt 1 s.val).highIn) at e1
  change x3=openingNext s.val 2 x2
      (exitCarry T2.reverse (rightFrameAt 2 s.val).highIn) ∧
    openingGuard 2 x2
      (exitCarry T2.reverse (rightFrameAt 2 s.val).highIn) at e2
  change x4=openingNext s.val 3 x3
      (exitCarry T3.reverse (rightFrameAt 3 s.val).highIn) ∧
    openingGuard 3 x3
      (exitCarry T3.reverse (rightFrameAt 3 s.val).highIn) at e3
  rw [← e0.1,← e1.1,← e2.1] at hc
  exact hc e1.2 e3.2

/-- An actual phase227-shaped closing edge pins its source's first free
coefficient and the remaining suffix's genuine reverse carry. -/
theorem closing_source_head (s : Fin 3) (x : Nat) (T Z : List Nat)
    (h : Accept (rightFrameAt 227 s.val) (word 227 s.val++(x::T))
      (word 0 s.val++Z)) :
    x=11+s.val ∧ exitCarry T.reverse (rightFrameAt 227 s.val).highIn=1 := by
  have hb := source_bounds 227 s.val x T _ h
  have hs : (word 227 s.val++[x])++T=word 227 s.val++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt 227 s.val)
    (word 227 s.val++[x]) T
  rw [hs,h.2.2.1] at hp
  have hl : (word 227 s.val++[x]).length=4 := rfl
  rw [hl] at hp
  have ht : (((rightFrameAt 227 s.val).targetLeft++
      (word 0 s.val++Z)++(rightFrameAt 227 s.val).targetRight).take 4) =
      [cell 0 (s.val+2)]++word 0 s.val := by
    have he : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
    rcases he with he|he|he <;> simp only [he] <;> rfl
  rw [ht] at hp
  exact closing_prefix_checked s ⟨x,by omega⟩
    ⟨exitCarry T.reverse (rightFrameAt 227 s.val).highIn,by omega⟩ hp.symm

private theorem rows_nonempty (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s.val) R) (h0 : R 0≠[])
    (t : Nat) (ht : t<684) : R t≠[] := by
  have hw := Dynamics.right_caps_constant_width 684 (fun u=>tile u s.val)
    (fun _=>rfl) R h t ht
  intro he
  apply h0
  apply List.length_eq_zero_iff.mp
  rw [he] at hw
  exact hw.symm

/-- Necessary phase-zero head alphabet for the complete original684 cap,
with no shorter row period or independent carry assumption. -/
theorem returning_right_root_head684 (s : Fin 3) (R : Nat → List Nat)
    (x : Nat) (T : List Nat) (hz : R 0=x::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    x∈rootHeads s.val ∧
      (s.val=0 → x=9 → exitCarry T.reverse (rightFrameAt 0 s.val).highIn=1) := by
  have hn : R 0≠[] := by rw [hz]; simp
  obtain ⟨x1,T1,h1⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 1 (by decide))
  obtain ⟨x2,T2,h2⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 2 (by decide))
  obtain ⟨x3,T3,h3⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 3 (by decide))
  obtain ⟨x4,T4,h4⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 4 (by decide))
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  change Accept (rightFrameAt 0 s.val) (word 0 s.val++R 0) (word 1 s.val++R 1) at e0
  change Accept (rightFrameAt 1 s.val) (word 1 s.val++R 1) (word 2 s.val++R 2) at e1
  change Accept (rightFrameAt 2 s.val) (word 2 s.val++R 2) (word 3 s.val++R 3) at e2
  change Accept (rightFrameAt 3 s.val) (word 3 s.val++R 3) (word 4 s.val++R 4) at e3
  rw [hz,h1] at e0
  rw [h1,h2] at e1
  rw [h2,h3] at e2
  rw [h3,h4] at e3
  exact head_of_four_edges s x x1 x2 x3 x4 T T1 T2 T3 T4 e0 e1 e2 e3

/-- This is the genuine683-to0 edge. The source row remains R683;
only the physical frame and bulk word reduce to their phase227 shapes. -/
theorem returning_right_predecessor_head684 (s : Fin 3) (R : Nat → List Nat)
    (x : Nat) (T : List Nat) (hz : R 683=x::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    x=11+s.val ∧ exitCarry T.reverse (rightFrameAt 227 s.val).highIn=1 := by
  have hp := h 683 (by decide)
  change Accept (rightFrameAt 227 s.val) (word 227 s.val++R 683)
    (word 0 s.val++R 0) at hp
  rw [hz] at hp
  exact closing_source_head s x T (R 0) hp

/-- A direct constructor restriction: a nonempty returned root has the
listed head, and its actual closing predecessor begins11/12/13 by cut.
The latter row can be used as the generation origin at the same true clock. -/
theorem returning_right_boundary684 (s : Fin 3) (R : Nat → List Nat)
    (x : Nat) (T : List Nat) (hz : R 0=x::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    x∈rootHeads s.val ∧
      (s.val=0 → x=9 → exitCarry T.reverse (rightFrameAt 0 s.val).highIn=1) ∧
      (R 683).headD 0=11+s.val ∧
      exitCarry (R 683).tail.reverse (rightFrameAt 227 s.val).highIn=1 := by
  have hr := returning_right_root_head684 s R x T hz h
  have hn : R 0≠[] := by rw [hz]; simp
  obtain ⟨y,U,hy⟩ := List.exists_cons_of_ne_nil (rows_nonempty s R h hn 683 (by decide))
  have hp := returning_right_predecessor_head684 s R y U hy h
  refine ⟨hr.1,hr.2,?_,?_⟩
  · simpa only [hy,List.headD_cons] using hp.1
  · simpa only [hy,List.tail_cons] using hp.2

#print axioms opening_prefix_checked
#print axioms closing_prefix_checked
#print axioms opening_scalar_checked
#print axioms head_of_four_edges
#print axioms closing_source_head
#print axioms returning_right_root_head684
#print axioms returning_right_predecessor_head684
#print axioms returning_right_boundary684
end PeriodicCapReturn.RightRootDomain
