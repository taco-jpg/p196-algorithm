import NormalizedLeftCapEscape
import Init.Data.List.Erase
import Lean.PrivateName

/-!
A symbolic finite-clock obstruction for complete normalized-left states.
The recursive budget is 2 * sum_{k=0}^M 19^k. No state list is evaluated.
A window of C_M transitions has C_M+1 states, including both endpoints.
-/
namespace Fusion196.NormalizedLeftFiniteCapWindow
open Fusion196.PhysicalLanguage
open Fusion196.LiteralNormalizedLeft
open Fusion196.OpposedOuterFusion
open Fusion196.OpposedFusionCharge (left_trace_physical left_return_even)
open Fusion196.AlternatingRingObstruction (no_left_rotated_alternating)
open Fusion196.OuterChargeNormalizedNonrecurrence

set_option autoImplicit false
set_option Elab.async false

macro "originalBoundedCaps" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `NormalizedLeftCapEscape
    `Fusion196.NormalizedLeftCapEscape.boundedCaps))
macro "originalBoundedStates" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `NormalizedLeftCapEscape
    `Fusion196.NormalizedLeftCapEscape.boundedStates))
macro "originalBoundedStateMembership" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `NormalizedLeftCapEscape
    `Fusion196.NormalizedLeftCapEscape.mem_boundedStates))
macro "originalPhysicalPrefixBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `OuterChargeNormalizedLeftBridge
    `Fusion196.OuterChargeNormalizedLeftBridge.physical_left_bounds))
macro "originalLeftReanchor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `NormalizedLeftNonrecurrence
    `Fusion196.NormalizedLeftNonrecurrence.reanchor))
macro "originalChargeClock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `OuterChargeNormalizedNonrecurrence
    `Fusion196.OuterChargeNormalizedNonrecurrence.chargeCarry_eq_clock))

/-- Symbolic complete-state capacity: two stable phases and at most
M coefficients, each in the original alphabet zero through eighteen. -/
def capStateBudget : Nat → Nat
  | 0 => 2
  | M+1 => 2+19*capStateBudget M

private theorem flatMap_length_constant {α β : Type}
    (xs : List α) (f : α→List β) (k : Nat) :
    (∀ x∈xs,(f x).length=k) →
      (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => intro h; rfl
  | cons x xs ih =>
    intro h
    have hx := h x List.mem_cons_self
    have ht : ∀ y∈xs,(f y).length=k :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [List.flatMap_cons,List.length_append,hx,ih ht,List.length_cons,
      Nat.add_mul,Nat.one_mul]
    omega

private theorem boundedStates_length (M : Nat) :
    (originalBoundedStates M).length=capStateBudget M := by
  have hstates (n : Nat) :
      (originalBoundedStates n).length=
        2*(originalBoundedCaps n).length := by
    change ((originalBoundedCaps n).flatMap
      (fun B => [(B,6),(B,12)])).length=2*(originalBoundedCaps n).length
    have h := flatMap_length_constant (originalBoundedCaps n)
      (fun B => [(B,6),(B,12)]) 2 (by intro B hB; rfl)
    omega
  rw [hstates]
  induction M with
  | zero => rfl
  | succ M ih =>
    have hflat := flatMap_length_constant (List.range 19)
      (fun x => (originalBoundedCaps M).map (fun B => x::B))
      (originalBoundedCaps M).length (by intro x hx; simp)
    have hc :
        (originalBoundedCaps (M+1)).length=
          19*(originalBoundedCaps M).length+1 := by
      change ((List.range 19).flatMap
        (fun x => (originalBoundedCaps M).map (fun B => x::B))).length+1=
          19*(originalBoundedCaps M).length+1
      rw [hflat,List.length_range]
    rw [hc]
    change 2*(19*(originalBoundedCaps M).length+1)=2+19*capStateBudget M
    omega

/-- A finite sequence of distinct COMPLETE states cannot be longer
than any list covering all of them. The proof deletes only the final
visited state; it never enumerates the cover or any actual orbit. -/
private theorem distinct_sequence_length_le (f : Nat→Left)
    (S : List Left) (n : Nat) :
    (∀ i,i<n→f i∈S) →
    (∀ i j,i<j→j<n→f i≠f j) →
    n≤S.length := by
  induction n generalizing S with
  | zero => intro hmem hne; omega
  | succ n ih =>
    intro hmem hne
    have hn := hmem n (by omega)
    have hsmall : ∀ i,i<n→f i∈S.erase (f n) := by
      intro i hi
      exact (List.mem_erase_of_ne (hne i n hi (by omega))).mpr
        (hmem i (by omega))
    have hdistinct : ∀ i j,i<j→j<n→f i≠f j :=
      fun i j hij hj => hne i j hij (by omega)
    have hbound := ih (S.erase (f n)) hsmall hdistinct
    have hlength := List.length_erase_of_mem hn
    have hpositive := List.length_pos_of_mem hn
    omega

/-- Only clock values at transition times in [N,N+H) are needed.
Both compared states may include the final endpoint N+H. The repeated
state is reanchored with its actual phase i+r. -/
private theorem finite_clock_states_distinct
    (q : Left) (N H r : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hclock : ∀ t,N≤t→t<N+H→clock (leftAt q t)=(t+r)%2)
    (i j : Nat) (hNi : N≤i) (hij : i<j) (hj : j≤N+H) :
    leftAt q i≠leftAt q j := by
  intro hrepeat
  let p := leftAt q i
  have hphysical := left_trace_physical q hp hs i
  have hpositive : 0<j-i := by omega
  have hreturn : leftAt p (j-i)=p := by
    change leftAt (leftAt q i) (j-i)=leftAt q i
    rw [originalLeftReanchor,show i+(j-i)=j by omega]
    exact hrepeat.symm
  have hcondition : LeftCondition p (j-i) :=
    ⟨hpositive,hphysical.1,hphysical.2,hreturn⟩
  have heven := left_return_even p (j-i) hcondition
  have hperiod : j-i=2*((j-i)/2) := by omega
  have hevenCondition : LeftCondition p (2*((j-i)/2)) :=
    hperiod ▸ hcondition
  apply no_left_rotated_alternating p ((j-i)/2) (i+r) hevenCondition
  intro k hk
  change clock (leftAt (leftAt q i) k)=(k+(i+r))%2
  rw [originalLeftReanchor]
  have hactual := hclock (i+k) (by omega) (by omega)
  rw [show i+k+r=k+(i+r) by omega] at hactual
  exact hactual

/-- C_M actual alternating transitions force at least one of their
C_M+1 endpoint-inclusive complete caps to have length greater than M.
The initial state may be reanchored at any N and any clock phase r.
No infinite-clock premise or numerical cap census is used. -/
theorem finite_alternating_left_window_exits_cap
    (q : Left) (N r M : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hclock : ∀ t,N≤t→t<N+capStateBudget M→
      clock (leftAt q t)=(t+r)%2) :
    ∃ j,j≤capStateBudget M ∧ M<(leftAt q (N+j)).1.length := by
  classical
  by_cases hex : ∃ j,j≤capStateBudget M ∧
      M<(leftAt q (N+j)).1.length
  · exact hex
  · have hmem : ∀ i,i<capStateBudget M+1→
        leftAt q (N+i)∈originalBoundedStates M := by
      intro i hi
      have hvalid := left_trace_physical q hp hs (N+i)
      have hlen : (leftAt q (N+i)).1.length≤M := by
        by_cases hlarge : M<(leftAt q (N+i)).1.length
        · exact False.elim (hex ⟨i,by omega,hlarge⟩)
        · omega
      have hbound := originalPhysicalPrefixBounds
        (leftAt q (N+i)).1 (leftAt q (N+i)).2 hvalid.1
      exact originalBoundedStateMembership M (leftAt q (N+i))
        hlen hbound hvalid.2
    have hdistinct : ∀ i j,i<j→j<capStateBudget M+1→
        leftAt q (N+i)≠leftAt q (N+j) := by
      intro i j hij hj
      exact finite_clock_states_distinct q N (capStateBudget M) r
        hp hs hclock (N+i) (N+j) (by omega) (by omega) (by omega)
    have hbound := distinct_sequence_length_le
      (fun i => leftAt q (N+i)) (originalBoundedStates M)
      (capStateBudget M+1) hmem hdistinct
    rw [boundedStates_length] at hbound
    omega

/-- The identical endpoint-inclusive finite-window bound for the
original Charge.step iterator and its SAME reverse-normalization carry. -/
theorem finite_alternating_charge_window_exits_cap
    (q : Left) (N r M : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hcarry : ∀ t,N≤t→t<N+capStateBudget M→
      chargeCarry (chargeStateAt q t)=(t+r)%2) :
    ∃ j,j≤capStateBudget M ∧ M<(chargeStateAt q (N+j)).1.length := by
  have hclock : ∀ t,N≤t→t<N+capStateBudget M→
      clock (leftAt q t)=(t+r)%2 := by
    intro t ht ht'
    exact (originalChargeClock q hp hs t).symm.trans (hcarry t ht ht')
  obtain ⟨j,hj,hlarge⟩ :=
    finite_alternating_left_window_exits_cap q N r M hp hs hclock
  refine ⟨j,hj,?_⟩
  rw [chargeStateAt_eq_leftAt q hp hs (N+j)]
  exact hlarge

#print axioms finite_alternating_left_window_exits_cap
#print axioms finite_alternating_charge_window_exits_cap
end Fusion196.NormalizedLeftFiniteCapWindow
