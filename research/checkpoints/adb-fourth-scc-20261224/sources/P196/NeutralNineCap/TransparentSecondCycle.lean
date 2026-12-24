import P196.NeutralNineCap.TransparentSecondHead
import Lean.PrivateName

namespace NeutralNineCap.TransparentSecondCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStripCycle
open NeutralNineCap.TransparentSecondHead
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "secondLengths" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.all_lengths))
macro "secondMonotone" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.bounded_monotone))

def second (W : List Nat) : Nat := W.tail.headD 0

private theorem cycle_rank_edge (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 2≤(Q 0).length)
    (hr : (Q 0).headD 0=0)
    (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) :
    secondRank (second (Q (2*i))) ≤ secondRank (second (Q ((2*(i+1))%(4*m)))) ∧
    (secondRank (second (Q (2*i))) = secondRank (second (Q ((2*(i+1))%(4*m)))) →
      secondRank (second (Q (2*i)))=2 ∨ secondRank (second (Q (2*i)))=4 ∨
      secondRank (second (Q (2*i)))=6) := by
  have hn : Q 0 ≠ [] := by intro he; simp [he] at hw
  have hp : 0<4*m := by omega
  have ht : (2*(i+1))%(4*m)<4*m := Nat.mod_lt _ hp
  have he := (cycle_even_head_constant m Q hm h hn).2
  have h0head := (he i hi).trans hr
  have h1head : (Q (2*i+1)).headD 0=10 := by
    rw [cycle_odd_head m Q h hn i hi,h0head]
  have h2head : (Q ((2*(i+1))%(4*m))).headD 0=0 := by
    by_cases hlast : i+1<2*m
    · rw [Nat.mod_eq_of_lt (by omega : 2*(i+1)<4*m),he _ hlast,hr]
    · have eq : 2*(i+1)=4*m := by omega
      simpa [eq] using hr
  have l0 := secondLengths m Q h (2*i) (by omega)
  have l1 := secondLengths m Q h (2*i+1) (by omega)
  have l2 := secondLengths m Q h ((2*(i+1))%(4*m)) ht
  have h0 := h (2*i) (by omega)
  have h1 := h (2*i+1) (by omega)
  have e0 : entryClock (2*i)=1 := by simp [entryClock,Nat.mul_mod]
  have e1 : entryClock (2*i+1)=0 := by simp [entryClock,Nat.add_mod,Nat.mul_mod]
  rw [e0,Nat.mod_eq_of_lt (by omega : 2*i+1<4*m)] at h0
  rw [e1,show 2*i+1+1=2*(i+1) by omega] at h1
  cases E0 : Q (2*i) with
  | nil => simp [E0] at l0; omega
  | cons a U =>
    cases U with
    | nil => simp [E0] at l0; omega
    | cons x A =>
      cases E1 : Q (2*i+1) with
      | nil => simp [E1] at l1; omega
      | cons b V =>
        cases V with
        | nil => simp [E1] at l1; omega
        | cons y B =>
          cases E2 : Q ((2*(i+1))%(4*m)) with
          | nil => simp [E2] at l2; omega
          | cons d W =>
            cases W with
            | nil => simp [E2] at l2; omega
            | cons z D =>
              simp [E0] at h0head; simp [E1] at h1head; simp [E2] at h2head
              subst a; subst b; subst d
              rw [E0,E1] at h0
              rw [E1,E2] at h1
              have hb0 := hb (2*i) (by omega)
              have hb1 := hb (2*i+1) (by omega)
              rw [E0] at hb0; rw [E1] at hb1
              simpa [second,E0,E2] using second_rank_step x y z A B D _ _
                (hb0 x (by simp)) (fun q hq => hb0 q (by simp [hq]))
                (fun q hq => hb1 q (by simp [hq])) h0 h1

/-- Every actual bounded, reduced, positive cycle has a common second-even
rank, in one of the three possible recurrent classes. -/
theorem cycle_second_rank (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 2≤(Q 0).length)
    (hr : (Q 0).headD 0=0)
    (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18) :
    (secondRank (second (Q 0))=2 ∨ secondRank (second (Q 0))=4 ∨
      secondRank (second (Q 0))=6) ∧
    ∀ i, i<2*m → secondRank (second (Q (2*i)))=secondRank (second (Q 0)) := by
  let F : Nat → Nat := fun i => secondRank (second (Q ((2*i)%(4*m))))
  have hF (i : Nat) (hi : i<2*m) : F i≤F (i+1) ∧
      (F i=F (i+1) → F i=2 ∨ F i=4 ∨ F i=6) := by
    simpa only [F,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using cycle_rank_edge m Q hm h hw hr hb i hi
  have hc : F (2*m)=F 0 := by simp [F,show 2*(2*m)=4*m by omega]
  have heq (i : Nat) (hi : i≤2*m) : F i=F 0 := by
    have h0 := secondMonotone F (2*m) (fun j hj => (hF j hj).1) 0 i (by omega) hi
    have h1 := secondMonotone F (2*m) (fun j hj => (hF j hj).1) i (2*m) hi (by omega)
    omega
  constructor
  · have hz := (hF 0 (by omega)).2 ((heq 1 (by omega)).symm)
    simpa [F] using hz
  · intro i hi
    simpa only [F,Nat.zero_mul,Nat.mul_zero,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using heq i (by omega)

/-- The five transient second coefficients are impossible on every even row. -/
theorem cycle_second_alphabet (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 2≤(Q 0).length)
    (hr : (Q 0).headD 0=0)
    (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) :
    let a := second (Q (2*i))
    a≠0 ∧ a≠1 ∧ a≠2 ∧ a≠8 ∧ a≠18 := by
  have H := cycle_second_rank m Q hm h hw hr hb
  have H' := H.2 i hi
  dsimp
  rcases H.1 with h2 | h4 | h6 <;>
    rw [‹secondRank (second (Q 0)) = _›] at H' <;>
    unfold secondRank at H' <;> (repeat' first | split at H' | omega)

#print axioms cycle_second_rank
#print axioms cycle_second_alphabet
end NeutralNineCap.TransparentSecondCycle
