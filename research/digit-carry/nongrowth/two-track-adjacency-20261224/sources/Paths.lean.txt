import P196.Actual196NongrowthAdjacency.Basic
import P196.Drafts.Agent3TwoHistory.WordBridge

/-!
Consumers of the original complete inverse Path and even-mirror ActualFiber.
Adjacent checks successive positions only. The ActualFiber consumer explicitly
inherits the existing even mirrored coefficient-word scope.
-/
namespace P196.Actual196NongrowthAdjacency

open P196.Agent9.InverseFibers

def Adjacent : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => Compatible x y ∧ Adjacent (y :: xs)

theorem path_pair_adjacent (ss tt : List Symbol) (p q : State) (xs : List Nat)
    (hfirst : Path ss p xs) (hsecond : Path tt q (ss.map Fin.val))
    (hsmall : ∀ z ∈ tt, z.val ≤ 9) : Adjacent xs := by
  induction ss generalizing tt p q xs with
  | nil =>
      cases xs with
      | nil => trivial
      | cons x xs => exact False.elim hfirst
  | cons s ss ih =>
      cases xs with
      | nil => exact False.elim hfirst
      | cons x xs =>
          cases tt with
          | nil => exact False.elim hsecond
          | cons t tt =>
              obtain ⟨p1, hx, hxt⟩ := hfirst
              obtain ⟨q1, hy, hyt⟩ := hsecond
              have hsmallt : ∀ z ∈ tt, z.val ≤ 9 := by
                intro z hz
                exact hsmall z (by simp [hz])
              have htail := ih tt p1 q1 xs hxt hyt hsmallt
              cases xs with
              | nil => trivial
              | cons w rest =>
                  cases ss with
                  | nil => exact False.elim hxt
                  | cons u us =>
                      cases tt with
                      | nil => exact False.elim hyt
                      | cons v vs =>
                          obtain ⟨p2, hw, _⟩ := hxt
                          obtain ⟨q2, hu, _⟩ := hyt
                          exact ⟨adjacent_local_compatible hx hy
                            (hsmall t (by simp)) hw hu
                            (hsmall v (by simp)), htail⟩

#print axioms path_pair_adjacent

end P196.Actual196NongrowthAdjacency
