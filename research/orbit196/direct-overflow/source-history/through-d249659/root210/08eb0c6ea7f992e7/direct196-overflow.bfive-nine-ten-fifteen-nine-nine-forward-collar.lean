import P196.Agent104P620Witness.ActualPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
Current-row provenance and actual forward collar for [5,9,10,15,9,9].
The reflected bit beta is the SAME carry q (n-6), never selected independently.
The literal first-six image uses the original actual_forwardPrefix theorem.
A conditional seventh9 preserves beta into cut7 and gives the next seventh.
No beta=0, occurrence, current-row predecessor replacement or P196 resolution
is asserted. All coordinates are zero-based.
-/
namespace Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def CurrentForwardCollarAt (n : Nat) (q : Nat → Nat) : Prop :=
  carry q n=0 ∧ nextWidth q n=n ∧ carry q 6=1 ∧
  carry q (n-6)<2 ∧
  carry q (n-1)=1 ∧ carry q (n-2)=1 ∧ carry q (n-3)=1 ∧
  carry q (n-4)=carry q (n-6) ∧ carry q (n-5)=carry q (n-6) ∧
  wordPrefix (nextColumns q n) 6=
    [11,9,1,11+carry q (n-6),9*(1-carry q (n-6)),9*(1-carry q (n-6))] ∧
  (q 6=9 →
    carry q 7=1 ∧ carry q (n-7)=carry q (n-6) ∧
    nextColumns q n 6=9*(1-carry q (n-6)))

theorem current_forward_collar
    (q : Nat → Nat) (n : Nat) (room : 6≤n)
    (ad : Admissible n q)
    (head : wordPrefix q 6=[5,9,10,15,9,9]) :
    CurrentForwardCollarAt n q := by
  have q0 : q 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have q2 : q 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have q3 : q 3=15 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have q4 : q 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have q5 : q 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) head
  have room7 : 7≤n := by
    by_cases wide : 7≤n
    · exact wide
    · have reflection := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=5 by omega,q0,q5] at reflection
      omega
  let beta := carry q (n-6)
  have betaBit : beta<2 := by
    have bound := carry_bounded q n ad.2.2.1 (n-6) (by omega)
    change beta≤1 at bound
    omega
  have low6 : carry q 6=1 := by
    simp [carry,q0,q1,q2,q3,q4,q5]
  have far5 : carry q (n-5)=beta := by
    have tr := (folded_carry_transition q n 5 (by omega) ad.2.2.2.1).2
    rw [show n-1-5=n-6 by omega,q5] at tr
    change carry q (n-5)=(9+beta)/10 at tr
    omega
  have far4 : carry q (n-4)=beta := by
    have tr := (folded_carry_transition q n 4 (by omega) ad.2.2.2.1).2
    rw [show n-1-4=n-5 by omega,q4,far5] at tr
    omega
  have far3 : carry q (n-3)=1 := by
    have tr := (folded_carry_transition q n 3 (by omega) ad.2.2.2.1).2
    rw [show n-1-3=n-4 by omega,q3,far4] at tr
    omega
  have far2 : carry q (n-2)=1 := by
    have tr := (folded_carry_transition q n 2 (by omega) ad.2.2.2.1).2
    rw [show n-1-2=n-3 by omega,q2,far3] at tr
    omega
  have far1 : carry q (n-1)=1 := by
    have tr := (folded_carry_transition q n 1 (by omega) ad.2.2.2.1).2
    rw [show n-1-1=n-2 by omega,q1,far2] at tr
    omega
  have zero : carry q n=0 := by
    have tr := (folded_carry_transition q n 0 (by omega) ad.2.2.2.1).2
    simp only [Nat.sub_zero,q0,far1] at tr
    omega
  have nextHead : wordPrefix (nextColumns q n) 6=
      [11,9,1,11+beta,9*(1-beta),9*(1-beta)] := by
    have image := actual_forwardPrefix q n 6 ad room
    rw [head] at image
    change forwardPrefix [5,9,10,15,9,9] beta=
      wordPrefix (nextColumns q n) 6 at image
    rcases (show beta=0 ∨ beta=1 by omega) with b0 | b1
    · simpa [b0,forwardPrefix,lowDigits,highDigits,List.zipWith] using image.symm
    · simpa [b1,forwardPrefix,lowDigits,highDigits,List.zipWith] using image.symm
  refine ⟨zero,?_,low6,betaBit,far1,far2,far3,far4,far5,nextHead,?_⟩
  · simp only [nextWidth,zero,ite_true]
  · intro nine
    have low7 : carry q 7=1 := by
      change (q 6+carry q 6)/10=1
      simp only [nine,low6]
    have far7 : carry q (n-7)=beta := by
      have tr := (folded_carry_transition q n 6 (by omega) ad.2.2.2.1).2
      rw [show n-1-6=n-7 by omega,nine] at tr
      change beta=(9+carry q (n-7))/10 at tr
      have bit := carry_bounded q n ad.2.2.1 (n-7) (by omega)
      omega
    have next7 : nextColumns q n 6=9*(1-beta) := by
      have emitted := folded_emission_no_overflow q n 6 (by omega) ad.2.2.2.1 zero
      rw [show n-1-6=n-7 by omega,nine,low6,far7] at emitted
      rcases (show beta=0 ∨ beta=1 by omega) with b0 | b1
      · simpa [b0] using emitted
      · simpa [b1] using emitted
    exact ⟨low7,far7,next7⟩

theorem actual_current_forward_collar
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    let q := columnSum d n
    let e := output q
    let beta := carry q (n-6)
    CurrentForwardCollarAt n q ∧ Canonical (orbit 196 (t+1)) e n ∧
    (∀ i,i<n → nextColumns q n i=columnSum e n i) ∧
    wordPrefix (columnSum e n) 6=[11,9,1,11+beta,9*(1-beta),9*(1-beta)] ∧
    (q 6=9 →
      wordPrefix (columnSum e n) 7=
        [11,9,1,11+beta,9*(1-beta),9*(1-beta),9*(1-beta)]) := by
  let q := columnSum d n
  let e := output q
  let beta := carry q (n-6)
  have ad : Admissible n q := canonical_admissible _ _ _ can
  have facts : CurrentForwardCollarAt n q := current_forward_collar q n room ad head
  have fields := facts
  obtain ⟨zero,_width,_low6,_betaBit,_far1,_far2,_far3,_far4,_far5,imageSix,seven⟩ := fields
  have canE : Canonical (orbit 196 (t+1)) e n := by
    change Canonical (step (orbit 196 t)) (output (columnSum d n)) n
    exact canonical_next_no_overflow (orbit 196 t) d n can zero
  have maps : ∀ i,i<n → nextColumns q n i=columnSum e n i := by
    intro i _fit
    simp only [nextColumns,zero,ite_true]
  have nextHead : wordPrefix (columnSum e n) 6=
      [11,9,1,11+beta,9*(1-beta),9*(1-beta)] := by
    simpa only [nextColumns,zero,ite_true] using imageSix
  refine ⟨facts,canE,maps,nextHead,?_⟩
  intro nine
  have appended := congrArg (fun xs : List Nat => xs ++ [nextColumns q n 6]) imageSix
  change wordPrefix (nextColumns q n) 7=
    [11,9,1,11+beta,9*(1-beta),9*(1-beta),nextColumns q n 6] at appended
  rw [(seven nine).2.2] at appended
  simpa only [nextColumns,zero,ite_true] using appended

#print axioms current_forward_collar
#print axioms actual_current_forward_collar
#print axioms CurrentForwardCollarAt
end Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar
