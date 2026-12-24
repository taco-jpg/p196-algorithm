import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate

/-!
Obstructions to lifting two fixed saved five-column paths by one column.
These are local prefix-predecessor statements only. Other paths and complete
ordinary numbers are not excluded by these statements.
-/
namespace P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 32000000

def Edge (p q : Word) : Prop := q ∈ prefixPredecessors p

def FixedLift (nodes : List Word) (s : Nat → Nat) : Prop :=
  (∀ i, i < nodes.length → s i < 19) ∧
  (∀ i, i + 1 < nodes.length →
    Edge (nodes[i]! ++ [s i]) (nodes[i + 1]! ++ [s (i + 1)]))

def savedCycle : List Word := [[1,7,15,10,9],[10,6,9,1,17],[9,16,11,9,7],[18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10],[13,7,8,2,8],[6,13,13,10,13],[15,7,6,4,9],[7,13,12,11,14],[16,15,15,5,9],[8,7,17,12,9],[17,9,7,14,4],[8,14,13,6,12],[17,15,16,9,2],[8,17,17,14,0],[4,8,18,16,9],[2,4,9,8,4],[11,2,7,10,3],[5,11,3,5,1],[2,15,11,2,0],[1,7,15,10,9]]

def savedEntry : List Word := [[1,7,15,11,4],[10,6,9,2,2],[9,16,11,9,11],[18,7,4,5,6],[9,3,12,2,3],[4,11,15,10,11],[13,7,8,2,9],[6,13,13,10,14],[15,7,6,4,9],[7,13,12,11,14],[16,15,15,5,9],[8,7,17,12,9],[17,9,7,14,4],[8,14,13,6,12],[17,15,16,9,2],[8,17,17,14,0],[4,8,18,16,9],[2,4,9,8,4],[11,2,7,10,3],[5,11,3,5,1],[2,15,11,2,0],[1,7,15,10,9]]

private theorem cycle_first_cell : ∀ a b : Fin 19,
    Edge [15,7,6,4,9,a.val] [7,13,12,11,14,b.val] → b.val < 10 := by
  unfold Edge
  decide

private theorem cycle_second_cell : ∀ b : Fin 10, ∀ c : Fin 19,
    Edge [7,13,12,11,14,b.val] [16,15,15,5,9,c.val] → c.val = 0 := by
  unfold Edge
  decide

private theorem cycle_third_cell : ∀ d : Fin 19,
    ¬ Edge [16,15,15,5,9,0] [8,7,17,12,9,d.val] := by
  unfold Edge
  decide

private theorem entry_first_cell : ∀ a b : Fin 19,
    Edge [9,3,12,2,3,a.val] [4,11,15,10,11,b.val] → b.val < 10 := by
  unfold Edge
  decide

private theorem entry_second_cell : ∀ b : Fin 10, ∀ c : Fin 19,
    Edge [4,11,15,10,11,b.val] [13,7,8,2,9,c.val] → c.val = 0 := by
  unfold Edge
  decide

private theorem entry_third_cell : ∀ d : Fin 19,
    ¬ Edge [13,7,8,2,9,0] [6,13,13,10,14,d.val] := by
  unfold Edge
  decide

theorem no_cycle_fragment (a b c d : Nat)
    (ha : a < 19) (hb : b < 19) (hc : c < 19) (hd : d < 19) :
    ¬ (Edge [15,7,6,4,9,a] [7,13,12,11,14,b] ∧
       Edge [7,13,12,11,14,b] [16,15,15,5,9,c] ∧
       Edge [16,15,15,5,9,c] [8,7,17,12,9,d]) := by
  intro h
  have hb10 : b < 10 := cycle_first_cell ⟨a, ha⟩ ⟨b, hb⟩ h.1
  have hc0 : c = 0 := cycle_second_cell ⟨b, hb10⟩ ⟨c, hc⟩ h.2.1
  subst c
  exact cycle_third_cell ⟨d, hd⟩ h.2.2

theorem no_entry_fragment (a b c d : Nat)
    (ha : a < 19) (hb : b < 19) (hc : c < 19) (hd : d < 19) :
    ¬ (Edge [9,3,12,2,3,a] [4,11,15,10,11,b] ∧
       Edge [4,11,15,10,11,b] [13,7,8,2,9,c] ∧
       Edge [13,7,8,2,9,c] [6,13,13,10,14,d]) := by
  intro h
  have hb10 : b < 10 := entry_first_cell ⟨a, ha⟩ ⟨b, hb⟩ h.1
  have hc0 : c = 0 := entry_second_cell ⟨b, hb10⟩ ⟨c, hc⟩ h.2.1
  subst c
  exact entry_third_cell ⟨d, hd⟩ h.2.2

theorem no_saved_cycle_lift (s : Nat → Nat) : ¬ FixedLift savedCycle s := by
  intro h
  have ha : s 8 < 19 := h.1 8 (by decide)
  have hb : s 9 < 19 := h.1 9 (by decide)
  have hc : s 10 < 19 := h.1 10 (by decide)
  have hd : s 11 < 19 := h.1 11 (by decide)
  have hab := h.2 8 (by decide)
  have hbc := h.2 9 (by decide)
  have hcd := h.2 10 (by decide)
  change Edge [15,7,6,4,9,s 8] [7,13,12,11,14,s 9] at hab
  change Edge [7,13,12,11,14,s 9] [16,15,15,5,9,s 10] at hbc
  change Edge [16,15,15,5,9,s 10] [8,7,17,12,9,s 11] at hcd
  exact no_cycle_fragment (s 8) (s 9) (s 10) (s 11) ha hb hc hd ⟨hab, hbc, hcd⟩

theorem no_saved_entry_lift (s : Nat → Nat) : ¬ FixedLift savedEntry s := by
  intro h
  have ha : s 4 < 19 := h.1 4 (by decide)
  have hb : s 5 < 19 := h.1 5 (by decide)
  have hc : s 6 < 19 := h.1 6 (by decide)
  have hd : s 7 < 19 := h.1 7 (by decide)
  have hab := h.2 4 (by decide)
  have hbc := h.2 5 (by decide)
  have hcd := h.2 6 (by decide)
  change Edge [9,3,12,2,3,s 4] [4,11,15,10,11,s 5] at hab
  change Edge [4,11,15,10,11,s 5] [13,7,8,2,9,s 6] at hbc
  change Edge [13,7,8,2,9,s 6] [6,13,13,10,14,s 7] at hcd
  exact no_entry_fragment (s 4) (s 5) (s 6) (s 7) ha hb hc hd ⟨hab, hbc, hcd⟩

#print axioms no_cycle_fragment
#print axioms no_entry_fragment
#print axioms no_saved_cycle_lift
#print axioms no_saved_entry_lift
end P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction
