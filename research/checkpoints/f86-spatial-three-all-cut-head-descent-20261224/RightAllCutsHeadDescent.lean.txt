import P196.PeriodicCapReturn.RightAllCutsWidthFive
import P196.PeriodicCapReturn.Full684RetainedPrefix

/-! The exact all-cut head-forcing obligation for one-cell physical descent.
Only one free coefficient is removed, and the spatial cut changes each time.
The sufficient forcing hypothesis remains explicit. This file does not
claim that any saved native support computation is a Lean certificate. -/
namespace PeriodicCapReturn.RightAllCutsHeadDescent
open N228SpatialThreeBulk RightSpatialCutTransport RightAllCutsWidthFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def RootPairFilter (s : Nat) (p : Nat → List Nat) : Prop :=
  (p 0).take 2∈RightRootSixteen.rootPairs s

/-- At every cut, the original cap supplies the physical four-prefix
cycle and the accepted initial pair without a separate width premise. -/
theorem quad_of_right_caps (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    Full684RetainedPrefix.Cycle684 4 s.val
      (Full684RetainedPrefix.capPrefixes 4 R) ∧
    RootPairFilter s.val (Full684RetainedPrefix.capPrefixes 4 R) := by
  have hw := returning_right_width_ge_five684 s R h
  refine ⟨Full684RetainedPrefix.cycle_four_of_right_caps s.val R hw h,?_⟩
  cases hz : R 0 with
  | nil => simp only [hz,List.length_nil] at hw; omega
  | cons a A =>
    cases A with
    | nil => simp only [hz,List.length_cons,List.length_nil] at hw; omega
    | cons b B =>
      have hp := RightRootSixteen.returning_right_root_pair684 s R a b B hz h
      change ((R 0).take 4).take 2∈RightRootSixteen.rootPairs s.val
      rw [hz]
      change [a,b]∈RightRootSixteen.rootPairs s.val
      exact hp

/-- Forcing the physical bulk head on every row at every spatial cut
excludes all finite right caps. Successive smaller caps remain original
684-edge caps; their cuts are s+1 modulo3 and their rows are not identified. -/
theorem no_caps_of_physical_head_forcing
    (hforce : ∀ (s : Fin 3) (R : Nat → List Nat),
      RightCaps 684 (fun t=>tile t s.val) R → BulkHead684 s.val R) :
    ∀ (s : Fin 3) (R : Nat → List Nat),
      ¬RightCaps 684 (fun t=>tile t s.val) R := by
  have hall : ∀ n, ∀ (s : Fin 3) (R : Nat → List Nat),
      (R 0).length=n → ¬RightCaps 684 (fun t=>tile t s.val) R := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s R hn h
      have hh := hforce s R h
      have hp := right_caps_peel_cell684 s.val R h hh
      have hl := peel_cell_length684 s.val R hh 0 (by decide)
      let s' : Fin 3 := ⟨(s.val+1)%3,Nat.mod_lt _ (by decide)⟩
      have hc : (s.val+1)%3=s'.val%3 := by
        simp only [s',Nat.mod_mod]
      have hp' := (right_caps_cut_congr684 (peelCell R) (s.val+1) s'.val hc).mp hp
      have hlt : (peelCell R 0).length<n := by omega
      exact ih _ hlt s' (peelCell R) rfl hp'
  intro s R
  exact hall (R 0).length s R rfl

/-- A uniform all-cut certificate for the physical retained-prefix relation
would discharge the preceding sufficient condition. Only first-cell
forcing is needed; forcing the first three cells is not assumed. -/
theorem no_caps_of_quad_head_forcing
    (hforce : ∀ (s : Fin 3) (p : Nat → List Nat),
      Full684RetainedPrefix.Cycle684 4 s.val p → RootPairFilter s.val p →
      ∀ t, t<684 → (p t).headD 0=cell t s.val) :
    ∀ (s : Fin 3) (R : Nat → List Nat),
      ¬RightCaps 684 (fun t=>tile t s.val) R := by
  apply no_caps_of_physical_head_forcing
  intro s R h
  have hi := quad_of_right_caps s R h
  intro t ht
  have hp := hforce s (Full684RetainedPrefix.capPrefixes 4 R) hi.1 hi.2 t ht
  have hw := returning_right_all_widths_ge_five684 s R h t ht
  change ((R t).take 4).headD 0=cell t s.val at hp
  change R t=cell t s.val::(R t).tail
  cases hz : R t with
  | nil => simp only [hz,List.length_nil] at hw; omega
  | cons a A =>
      rw [hz] at hp
      change a=cell t s.val at hp
      simp only [hz,List.tail_cons,hp]

#print axioms quad_of_right_caps
#print axioms no_caps_of_physical_head_forcing
#print axioms no_caps_of_quad_head_forcing
end PeriodicCapReturn.RightAllCutsHeadDescent
