import P196.OriginalMotifScalarCoreProjection
import P196.OriginalMotifBoundedRightRecurrence

/-!
An infinite original scalar6/12 path yields arbitrarily late full CORE
returns without a bound on its original right caps. Qualified edge_left_budget
forces an eventual constant-left-length tail. Only on that tail, qualified
scalar_core_edge gives an infinite empty-right core path. The pending
bounded_right_path_return supplies recurrence. Original overflow, loop port,
and the exact synthetic terminal gain are retained.
No original full-Frame return, word equality, safety transfer or196 ancestry
is asserted. The scalar-target helper is literal qualified a1368387.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifInfiniteScalarCoreReturn
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifBoundedRightRecurrence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem nonincreasing_nat_eventually_constant
    (L : Nat → Nat) (h : ∀ j : Nat, L (j+1) ≤ L j) :
    ∃ T : Nat, ∀ j : Nat, L (T+j) = L T := by
  classical
  have hmove (a : Nat) : ∀ j : Nat, L (a+j) ≤ L a := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (h (a+j)) ih
  have bounded : ∀ N : Nat, ∀ a : Nat, L a ≤ N →
      ∃ T : Nat, a ≤ T ∧ ∀ j : Nat, L (T+j) = L T := by
    intro N
    induction N with
    | zero =>
        intro a ha
        refine ⟨a, Nat.le_refl _, ?_⟩
        intro j
        have hm := hmove a j
        omega
    | succ N ih =>
        intro a ha
        by_cases hc : ∀ j : Nat, L (a+j) = L a
        · exact ⟨a, Nat.le_refl _, hc⟩
        · have hx : ∃ j : Nat, L (a+j) < L a := by
            apply Classical.byContradiction
            intro hn
            apply hc
            intro j
            have hm := hmove a j
            have hn' : ¬ L (a+j) < L a := fun hj => hn ⟨j,hj⟩
            omega
          obtain ⟨j,hj⟩ := hx
          obtain ⟨T,hT,hconst⟩ := ih (a+j) (by omega)
          exact ⟨T,by omega,hconst⟩
  obtain ⟨T,_,hT⟩ := bounded (L 0) 0 (Nat.le_refl _)
  exact ⟨T,hT⟩

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem scalar_path_motif
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j : Nat, (f j).motif = [6] ∨ (f j).motif = [12] := by
  intro j
  induction j with
  | zero => exact hinitial
  | succ j ih =>
      rcases ih with h6 | h12
      · exact Or.inr (edge_scalar_target (e j) 6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j) 12 (Or.inr rfl) h12)

/-- Project only the eventual rigid-left tail using the qualified edge. -/
theorem infinite_scalar_core_tail
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∃ T : Nat,
      ∃ v : ∀ j : Nat,
        MotifEdge (scalarCore (f (T+j))) (scalarCore (f (T+(j+1)))),
        ∀ j : Nat,
          (v j).overflow = (e (T+j)).overflow ∧
          (v j).port = (e (T+j)).port ∧
          (v j).added =
            (if (e (T+j)).overflow = 0 then 0
              else (f (T+j)).center.toList.length) := by
  classical
  have hmono : ∀ j : Nat,
      (f (j+1)).left.length ≤ (f j).left.length := by
    intro j
    have hb := edge_left_budget (e j)
    omega
  obtain ⟨T,hstable⟩ :=
    nonincreasing_nat_eventually_constant (fun j => (f j).left.length) hmono
  have hm := scalar_path_motif f e hinitial
  have each (j : Nat) :
      ∃ v : MotifEdge (scalarCore (f (T+j))) (scalarCore (f (T+(j+1)))),
        v.overflow = (e (T+j)).overflow ∧
        v.port = (e (T+j)).port ∧
        v.added =
          (if (e (T+j)).overflow = 0 then 0
            else (f (T+j)).center.toList.length) := by
    have hlen : (f (T+(j+1))).left.length = (f (T+j)).left.length :=
      (hstable (j+1)).trans (hstable j).symm
    have hmotif : (f (T+(j+1))).motif.length = 1 := by
      rcases hm (T+(j+1)) with h6 | h12
      · rw [h6] <;> rfl
      · rw [h12] <;> rfl
    have hb := edge_left_budget (e (T+j))
    simp only [Nat.add_assoc] at hb
    have hb0 : (e (T+j)).bridge.length = 0 := by omega
    have hbridge : (e (T+j)).bridge = [] := List.length_eq_zero.mp hb0
    have hadded : (e (T+j)).leftAdded = 0 := by
      rw [hmotif] at hb
      omega
    have hleft : (e (T+j)).outLeft = (f (T+(j+1))).left := by
      have hl := (e (T+j)).left_layout
      simpa only [hadded,hbridge,motifPower,List.append_nil] using hl
    rcases hm (T+j) with h6 | h12
    · obtain ⟨v,ho,hp,_,_,_,_,_,_,_,hg,_⟩ :=
        scalar_core_edge (e (T+j)) 6 (Or.inl rfl) h6 hleft hbridge
      exact ⟨v,ho,hp,hg⟩
    · obtain ⟨v,ho,hp,_,_,_,_,_,_,_,hg,_⟩ :=
        scalar_core_edge (e (T+j)) 12 (Or.inr rfl) h12 hleft hbridge
      exact ⟨v,ho,hp,hg⟩
  let v : ∀ j : Nat,
      MotifEdge (scalarCore (f (T+j))) (scalarCore (f (T+(j+1)))) :=
    fun j => Classical.choose (each j)
  exact ⟨T,v,fun j => Classical.choose_spec (each j)⟩

/-- A returned core segment arbitrarily late, retaining exact original times. -/
theorem infinite_scalar_core_return
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (U : Nat) :
    ∃ (a p : Nat) (g : Nat → Frame)
      (v : ∀ j : Nat, j < p → MotifEdge (g j) (g (j+1))),
      U ≤ a ∧ 0 < p ∧ g p = g 0 ∧
      (∀ j : Nat, g j = scalarCore (f (a+j))) ∧
      ((g 0).motif = [6] ∨ (g 0).motif = [12]) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e (a+j)).overflow ∧
        (v j hj).port = (e (a+j)).port ∧
        (v j hj).added =
          (if (e (a+j)).overflow = 0 then 0
            else (f (a+j)).center.toList.length)) := by
  obtain ⟨T,v,hdata⟩ := infinite_scalar_core_tail f e hinitial
  let h : Nat → Frame := fun j => scalarCore (f (T+j))
  have hv : ∀ j : Nat, MotifEdge (h j) (h (j+1)) := v
  have hright : ∀ j : Nat, (h j).right.length ≤ 0 := by
    intro j
    exact Nat.le_refl _
  obtain ⟨b,p,hU,hp,hReturn⟩ := bounded_right_path_return h hv 0 hright U
  let g : Nat → Frame := fun j => h (b+j)
  let w : ∀ j : Nat, j < p → MotifEdge (g j) (g (j+1)) :=
    fun j _ => v (b+j)
  refine ⟨T+b,p,g,w,by omega,hp,?_,?_,?_,?_⟩
  · simpa only [g,Nat.add_zero] using hReturn
  · intro j
    dsimp only [g,h]
    rw [Nat.add_assoc]
  · have hs := scalar_path_motif f e hinitial (T+b)
    simpa only [g,h,scalarCore,Nat.add_zero] using hs
  · intro j hj
    have hs := hdata (b+j)
    have hindex : T+(b+j) = T+b+j := (Nat.add_assoc T b j).symm
    refine ⟨hs.1.trans (congrArg (fun t => (e t).overflow) hindex),
      hs.2.1.trans (congrArg (fun t => (e t).port) hindex), ?_⟩
    exact hs.2.2.trans (congrArg
      (fun t => if (e t).overflow = 0 then 0
        else (f t).center.toList.length) hindex)

#print axioms P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_tail
#print axioms P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return
end P196.OriginalMotifInfiniteScalarCoreReturn
