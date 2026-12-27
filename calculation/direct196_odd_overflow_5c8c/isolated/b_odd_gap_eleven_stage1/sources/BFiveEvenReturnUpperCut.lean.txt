import P196.Direct196Overflow.BFiveMinimalGapParity
import P196.Direct196Overflow.BFiveMFourReturnUpperCut

/-!
SOURCE_ONLY_UNCOMPILED.
For every even number of zero columns after the original first four,
the two full-return columns and five binary continuation columns force
the fourth row's upper carry to zero. The accepted ZeroReach parity
invariant is reused directly. No parity automaton is recomputed.
The bounded bad-tail certificates are reused from the m=4 source.
-/
namespace Direct196Overflow.BFiveEvenReturnUpperCut
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def evenReturnCheck : Bool :=
  evenStates.all fun s =>
    (productStep s 11).all fun a =>
      (productStep a.2 11).all fun b =>
        decide ((b.2.getD 3 (initial 0)).high=0 ∨
          b.2∈BFiveMFourReturnUpperCut.badFrontier 0)

theorem finite_even_return_classification : evenReturnCheck=true := by
  decide +kernel

private theorem bad_tail_rejected
    (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat)
    (hstart : p 0∈BFiveMFourReturnUpperCut.badFrontier 0)
    (hbinary : ∀ i, i<5 → y i=0 ∨ y i=11)
    (hstep : ∀ i, i<5 →
      (xs i,p (i+1))∈productStep (p i) (y i)) : False := by
  have hm : ∀ i, i≤5 → p i∈BFiveMFourReturnUpperCut.badFrontier i := by
    intro i
    induction i with
    | zero => intro _; exact hstart
    | succ i ih =>
        intro hi
        have hlt : i<5 := by omega
        have hp := ih (by omega)
        have checks :=
          (List.all_eq_true.mp BFiveMFourReturnUpperCut.finite_certificates.2.1)
            i (List.mem_range.mpr hlt)
        have hy : y i∈([0,11] : List Nat) := by
          rcases hbinary i hlt with h | h <;> simp [h]
        have checked := (List.all_eq_true.mp checks) (y i) hy
        have row := (List.all_eq_true.mp checked) (p i) hp
        exact of_decide_eq_true
          ((List.all_eq_true.mp row) (xs i,p (i+1)) (hstep i hlt))
  have impossible := hm 5 (by decide)
  change p 5∈([] : List (List State)) at impossible
  cases impossible

/-- The zero-run witness, return, and tail are on the SAME supplied path.
Here n counts zeros after the first four, so the total gap is m=4+n. -/
theorem even_zero_reach_return_upper_cut_zero
    (n : Nat) (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat)
    (hreach : ZeroReach n (p 0)) (heven : n%2=0)
    (hreturn : y 0=11 ∧ y 1=11)
    (hbinary : ∀ i, 2≤i → i<7 → y i=0 ∨ y i=11)
    (hstep : ∀ i, i<7 →
      (xs i,p (i+1))∈productStep (p i) (y i)) :
    ((p 2).getD 3 (initial 0)).high=0 := by
  have member : p 0∈evenStates := by
    simpa [parityStates,heven] using
      zero_reach_parity n (p 0) hreach
  have step0 : (xs 0,p 1)∈productStep (p 0) 11 := by
    have h := hstep 0 (by decide)
    simpa only [hreturn.1] using h
  have step1 : (xs 1,p 2)∈productStep (p 1) 11 := by
    have h := hstep 1 (by decide)
    simpa only [hreturn.2] using h
  have checks := (List.all_eq_true.mp finite_even_return_classification) (p 0) member
  have second := (List.all_eq_true.mp checks) (xs 0,p 1) step0
  have partition :
      ((p 2).getD 3 (initial 0)).high=0 ∨
      p 2∈BFiveMFourReturnUpperCut.badFrontier 0 :=
    of_decide_eq_true ((List.all_eq_true.mp second) (xs 1,p 2) step1)
  rcases partition with hzero | hbad
  · exact hzero
  · exfalso
    apply bad_tail_rejected (fun i => p (2+i)) (fun i => xs (2+i))
      (fun i => y (2+i))
    · simpa only [Nat.add_zero] using hbad
    · intro i hi
      exact hbinary (2+i) (by omega) (by omega)
    · intro i hi
      have h := hstep (2+i) (by omega)
      simpa only [Nat.add_assoc] using h

#print axioms finite_even_return_classification
#print axioms even_zero_reach_return_upper_cut_zero
end Direct196Overflow.BFiveEvenReturnUpperCut
