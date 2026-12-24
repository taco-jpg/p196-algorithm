import P196.N228SpatialEightB.Caps
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Necessary finite prefixes of complete spatial-eight right-cap edges.
The arbitrary omitted suffix is represented by its actual reverse carry.
The generic exact prefix-window theorem is reused without changing the
physical acceptance premise or the original frame clock. -/
namespace N228SpatialEightB
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The source contains the whole eight-cell collar, the retained free
prefix, and one additional actual free coefficient. -/
def rightPrefixRaw (t s : Nat) (A : List Nat) (z b : Nat) : List Nat :=
  RenewalPrefixBarrier.prefixFrame (rightFrameAt t s)
    (word t s++A++[z]) b

/-- The right synthetic frame has identical high-left branches. This is
exactly the raw operator used by the finite-prefix producer. -/
theorem rightPrefixRaw_eq (t s : Nat) (A : List Nat) (z b : Nat) :
    rightPrefixRaw t s A z b =
      List.zipWith (·+·) (digits (word t s++A++[z]) (rightFrameAt t s).lowIn)
        ((rightFrameAt t s).highLeft0++
          (digits (word t s++A++[z]).reverse b).reverse) := by
  simp only [rightPrefixRaw,RenewalPrefixBarrier.prefixFrame,
    right_frame_formula,rightFrame,ite_self]

/-- A necessary edge on equally long free prefixes. The extra coefficient
and omitted-tail carry range over their full physical finite domains. -/
def RightPrefixEdge (k t s : Nat) (A B : List Nat) : Prop :=
  A.length=k ∧ B.length=k ∧
    ∃ z : Fin 19, ∃ b : Fin 2,
      (rightPrefixRaw t s A z.val b.val).take
        ((rightFrameAt t s).targetLeft.length+8+k) =
          (rightFrameAt t s).targetLeft++word (t+1) s++B

instance (k t s : Nat) (A B : List Nat) :
    Decidable (RightPrefixEdge k t s A B) := by
  unfold RightPrefixEdge
  infer_instance

/-- A complete physical edge supplies the exact projected equation, with
the real reverse carry of the arbitrary remaining suffix. No free-cell
reset assumption is made, and both target crop geometries are retained. -/
theorem right_prefix_equation_of_accept (k t s z : Nat)
    (A B T Z : List Nat) (hA : A.length=k) (hB : B.length=k)
    (h : Accept (rightFrameAt t s)
      (word t s++(A++z::T)) (word (t+1) s++(B++Z))) :
    z≤18 ∧ exitCarry T.reverse (tableFrame (t%76)).highIn≤1 ∧
      (rightPrefixRaw t s A z
        (exitCarry T.reverse (tableFrame (t%76)).highIn)).take
          ((rightFrameAt t s).targetLeft.length+8+k) =
            (rightFrameAt t s).targetLeft++word (t+1) s++B := by
  have hz : z≤18 :=
    h.1 z (List.mem_append_right _ (List.mem_append_right _ (by simp)))
  have hT : bounded T.reverse := by
    intro x hx
    exact h.1 x (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))))
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hb := exit_bound T.reverse (tableFrame (t%76)).highIn hf.highIn hT
  refine ⟨hz,hb,?_⟩
  have hc : (rightFrameAt t s).targetLeft.length≤1 := by
    have hs := hf.targetSum
    simp only [right_frame_formula,rightFrame,List.length_replicate]
    omega
  have hp := RenewalPrefixBarrier.take_window_prefix (rightFrameAt t s)
    (word t s++A++[z]) T
  have hn : (rightFrameAt t s).targetLeft.length+8+k≤
      (word t s++A++[z]).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,word_length,hA]
    omega
  have hp' := congrArg
    (fun W : List Nat => W.take ((rightFrameAt t s).targetLeft.length+8+k)) hp
  rw [List.take_take,Nat.min_eq_left hn] at hp'
  have hsrc : word t s++(A++z::T)=(word t s++A++[z])++T := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hw := h.2.2.1
  rw [hsrc] at hw
  rw [hw] at hp'
  have htgt :
      (rightFrameAt t s).targetLeft++(word (t+1) s++(B++Z))++
        (rightFrameAt t s).targetRight =
      ((rightFrameAt t s).targetLeft++word (t+1) s++B)++
        (Z++(rightFrameAt t s).targetRight) := by
    simp only [List.append_assoc]
  have hlen : ((rightFrameAt t s).targetLeft++word (t+1) s++B).length=
      (rightFrameAt t s).targetLeft.length+8+k := by
    simp only [List.length_append,word_length,hB,Nat.add_assoc]
  rw [htgt,← hlen,List.take_left] at hp'
  simpa only [hlen,rightPrefixRaw] using hp'.symm

/-- The existential finite edge has witnesses taken from the physical
source, rather than freely assigned normalization carries. -/
theorem right_prefix_edge_of_accept (k t s z : Nat)
    (A B T Z : List Nat) (hA : A.length=k) (hB : B.length=k)
    (h : Accept (rightFrameAt t s)
      (word t s++(A++z::T)) (word (t+1) s++(B++Z))) :
    RightPrefixEdge k t s A B := by
  obtain ⟨hz,hb,he⟩ := right_prefix_equation_of_accept k t s z A B T Z hA hB h
  exact ⟨hA,hB,⟨z,by omega⟩,
    ⟨exitCarry T.reverse (tableFrame (t%76)).highIn,by omega⟩,he⟩

#print axioms rightPrefixRaw_eq
#print axioms right_prefix_equation_of_accept
#print axioms right_prefix_edge_of_accept
end N228SpatialEightB
