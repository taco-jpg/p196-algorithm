import P196.PeriodicCapReturn.RightClosingFour.Scalar
import P196.PeriodicCapReturn.RightRootSixteen.Core
import P196.PeriodicCapReturn.RightExterior
import P196.N228SpatialThreeBulk.Rotation

/-! The existing closing-four scalar relation transferred to spatial cut2.
The accepted one-edge bulk extension supplies the extra coefficient; no new
finite certificate or longer prefix table is evaluated. -/
namespace PeriodicCapReturn.RightClosingCutTwo
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Columns: root first2, predecessor first3, and the actual remaining
predecessor reverse exit. All six values refer to the same closing edge. -/
def jointRows : List (List Nat) :=
  [[4,6,13,11,12,1],
   [4,15,13,11,17,0],
   [13,6,13,16,2,1],
   [13,15,13,16,7,0]]

/-- Reuse both the physical bulk-extension theorem and the existing scalar
closing relation. This is an exact single-edge implication. -/
theorem actual_closing_joint (x y a b : Nat) (T U : List Nat)
    (h : Accept (rightFrameAt 227 2)
      (word 227 2++(13::a::b::T)) (word 0 2++(x::y::U)))
    (hroot : (x=4 ∨ x=13) ∧ (y=6 ∨ y=15)) :
    [x,y,13,a,b,exitCarry T.reverse 0]∈jointRows := by
  have hs := N228SpatialThreeBulk.right_cap_shift 227 2
    (13::a::b::T) (x::y::U) h
  change Accept (rightFrameAt 227 1)
    (word 227 1++(12::13::a::b::T))
    (word 0 1++(8::x::y::U)) at hs
  have hj := RightClosingFour.actual_closing_joint 8 x y 13 a b T U hs
    (Or.inr ⟨Or.inl rfl,hroot.1,hroot.2⟩)
  simpa [RightClosingFour.jointRows,jointRows] using hj

private theorem root_three_cells (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    ∃ x y z T, R 0=x::y::z::T := by
  cases hz : R 0 with
  | nil =>
    have he := (RightExterior.returning_right_full_terminal684 2 R h
      [4,6] 8 (by rw [hz] <;> rfl)).1
    omega
  | cons x A =>
    cases A with
    | nil =>
      have he := RightExterior.returning_right_full_penultimate684 2 R h
        [4,6] 8 x (by rw [hz] <;> rfl)
      omega
    | cons y B =>
      cases B with
      | nil =>
        have he := (RightExterior.returning_right_full_third684 2 R h
          [4,6] 8 x y (by rw [hz] <;> rfl)).1
        simp at he
      | cons z T => exact ⟨x,y,z,T,rfl⟩

private theorem three_cells_of_length (Q : List Nat) (h : 3≤Q.length) :
    ∃ a b c T, Q=a::b::c::T := by
  cases Q with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b B =>
      cases B with
      | nil => simp at h
      | cons c T => exact ⟨a,b,c,T,rfl⟩

/-- Every original cut2 cap obeys one of four exact closing tuples.
The apparent three-cell width requirement is derived from the accepted
exterior theorem; no width or nonempty premise is added. -/
theorem returning_cut2_closing_joint684 (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    [(R 0).getD 0 0,(R 0).getD 1 0,
      (R 683).getD 0 0,(R 683).getD 1 0,(R 683).getD 2 0,
      exitCarry ((R 683).drop 3).reverse 0]∈jointRows := by
  obtain ⟨x,y,z,T,hz⟩ := root_three_cells R h
  have hw := Dynamics.right_caps_constant_width 684 (fun t=>tile t 2)
    (fun _=>rfl) R h 683 (by decide)
  have hlen : 3≤(R 683).length := by
    rw [hw,hz]
    simp
  obtain ⟨p,a,b,V,h683⟩ := three_cells_of_length (R 683) hlen
  have hp := RightRootDomain.returning_right_predecessor_head684
    ⟨2,by decide⟩ R p (a::b::V) h683 h
  have hp13 : p=13 := hp.1
  subst p
  have he := h 683 (by decide)
  change Accept (rightFrameAt 227 2) (word 227 2++R 683) (word 0 2++R 0) at he
  rw [h683,hz] at he
  have hr := RightRootSixteen.returning_cut2_root_pair684 R x y (z::T) hz h
  have hj := actual_closing_joint x y a b V (z::T) he hr
  rw [hz,h683]
  exact hj

theorem checked_cut2_closing_joint684 (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t 2) left right=true) :
    [(right.getD 0 []).getD 0 0,(right.getD 0 []).getD 1 0,
      (right.getD 683 []).getD 0 0,(right.getD 683 []).getD 1 0,
      (right.getD 683 []).getD 2 0,
      exitCarry ((right.getD 683 []).drop 3).reverse 0]∈jointRows :=
  returning_cut2_closing_joint684 (fun t=>right.getD t [])
    (PeriodicCapReturn.capsB_sound 684 (fun t=>tile t 2) left right h).2

#print axioms actual_closing_joint
#print axioms returning_cut2_closing_joint684
#print axioms checked_cut2_closing_joint684
end PeriodicCapReturn.RightClosingCutTwo
