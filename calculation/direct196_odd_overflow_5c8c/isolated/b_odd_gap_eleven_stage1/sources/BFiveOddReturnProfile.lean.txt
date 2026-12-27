import P196.Direct196Overflow.BFiveMinimalGapParity

/-!
SOURCE_ONLY_UNCOMPILED.
Reuse the accepted ZeroReach parity theorem and its 42 odd states.
Two full return columns followed by one binary column retain the complete
five-row return state and the same continuation inputs. No parity closure
is recomputed, and no centre or original-orbit assertion is made here.
-/
namespace Direct196Overflow.BFiveOddReturnProfile

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def oddReturnStates : List (List State) :=
  ([⟨1,0,0,5,true⟩,⟨1,0,1,6,true⟩,
    ⟨1,1,0,4,true⟩,⟨1,1,1,5,true⟩] : List State).map fun v =>
      [⟨0,0,0,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,0,0,-1,true⟩,
       ⟨1,0,1,6,true⟩,v]

/-- Complete return states and continuation inputs remain correlated. -/
def OddReturnProfile (s : List State) (y : Nat) (xs : List Nat) : Prop :=
  s∈oddReturnStates ∧
  (s.getD 3 (initial 1)).low=0 ∧
  (s.getD 3 (initial 1)).high=1 ∧
  (s.getD 3 (initial 1)).delay=6 ∧
  y=11 ∧
  xs=[5,12,6,10,if (s.getD 4 (initial 1)).high=0 then 5 else 14]

instance (s : List State) (y : Nat) (xs : List Nat) :
    Decidable (OddReturnProfile s y xs) := by
  unfold OddReturnProfile
  infer_instance

def oddReturnCheck : Bool :=
  oddStates.all fun s =>
    (productStep s 11).all fun a =>
      (productStep a.2 11).all fun b =>
        [0,11].all fun y =>
          (productStep b.2 y).all fun c =>
            decide (OddReturnProfile b.2 y c.1)

theorem finite_odd_return_profile : oddReturnCheck=true := by
  decide +kernel

/-- n counts zeros after the original four zeros. All three columns use
the same supplied path; the last column is required only to be binary. -/
theorem odd_zero_reach_return_profile
    (n : Nat) (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat)
    (hreach : ZeroReach n (p 0)) (hodd : n%2=1)
    (hreturn : y 0=11 ∧ y 1=11)
    (hbinary : y 2=0 ∨ y 2=11)
    (hstep : ∀ i, i<3 →
      (xs i,p (i+1))∈productStep (p i) (y i)) :
    OddReturnProfile (p 2) (y 2) (xs 2) := by
  have hn : n%2≠0 := by omega
  have member : p 0∈oddStates := by
    simpa [parityStates,hn] using zero_reach_parity n (p 0) hreach
  have step0 : (xs 0,p 1)∈productStep (p 0) 11 := by
    have h := hstep 0 (by decide)
    simpa only [hreturn.1] using h
  have step1 : (xs 1,p 2)∈productStep (p 1) 11 := by
    have h := hstep 1 (by decide)
    simpa only [hreturn.2] using h
  have hy : y 2∈([0,11] : List Nat) := by
    rcases hbinary with h | h <;> simp [h]
  have step2 : (xs 2,p 3)∈productStep (p 2) (y 2) := hstep 2 (by decide)
  have first := (List.all_eq_true.mp finite_odd_return_profile) (p 0) member
  have second := (List.all_eq_true.mp first) (xs 0,p 1) step0
  have third := (List.all_eq_true.mp second) (xs 1,p 2) step1
  have nextColumn := (List.all_eq_true.mp third) (y 2) hy
  exact of_decide_eq_true
    ((List.all_eq_true.mp nextColumn) (xs 2,p 3) step2)

#print axioms Direct196Overflow.BFiveOddReturnProfile.finite_odd_return_profile
#print axioms Direct196Overflow.BFiveOddReturnProfile.odd_zero_reach_return_profile
end Direct196Overflow.BFiveOddReturnProfile
