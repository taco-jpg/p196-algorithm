import P196.Agent104P620Witness.ActualPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
Five complete width28 ->29 ->29 ->29 physical histories, one for every
surviving C1a1 eighth value1,2,3,4,9. These are full symmetric coefficient
rows, not disconnected scalar assignments. The first G prefixes are
the SAME saved raw predecessor45, [10,15,1,16,16,7,11].
Its saved necessary masks remain live; no actual196 history is inferred.
They do NOT assert membership in the actual196 orbit.
-/
namespace Direct196Overflow.COneAOneLiveParentPhysical
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def growWord (variant : Fin 5) : List Nat :=
  if variant.val=0 then [10,15,1,16,16,7,11,9,0,0,0,0,0,0,0,0,0,0,0,0,9,11,7,16,16,1,15,10] else 
  if variant.val=1 then [10,15,1,16,16,7,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,7,16,16,1,15,10] else 
  if variant.val=2 then [10,15,1,16,16,7,11,1,0,0,0,0,0,0,0,0,0,0,0,0,1,11,7,16,16,1,15,10] else 
  if variant.val=3 then [10,15,1,16,16,7,11,2,2,0,0,0,0,0,0,0,0,0,0,2,2,11,7,16,16,1,15,10] else 
  [10,15,1,16,16,7,11,7,2,0,0,0,0,0,0,0,0,0,0,2,7,11,7,16,16,1,15,10]

def gRow (variant : Fin 5) (i : Nat) : Nat := (growWord variant).getD i 0
def rRow (variant : Fin 5) : Nat → Nat := nextColumns (gRow variant) 28
def pRow (variant : Fin 5) : Nat → Nat := nextColumns (rRow variant) 29
def currentRow (variant : Fin 5) : Nat → Nat := nextColumns (pRow variant) 29
def eighthValue (variant : Fin 5) : Nat := [1,2,3,4,9].getD variant.val 0

set_option maxHeartbeats 0 in
private theorem finite_checks (variant : Fin 5) :
    0<gRow variant 0 ∧
    (∀ i : Fin 28,gRow variant i.val≤18) ∧
    (∀ i : Fin 28,gRow variant i.val=gRow variant (28-1-i.val)) ∧
    nextWidth (gRow variant) 28=29 ∧
    nextWidth (rRow variant) 29=29 ∧
    nextWidth (pRow variant) 29=29 ∧
    wordPrefix (gRow variant) 7=[10,15,1,16,16,7,11] ∧
    wordPrefix (rRow variant) 7=[1,7,7,8,14,14,9] ∧
    wordPrefix (pRow variant) 7=[2,14,14,17,9,9,9] ∧
    wordPrefix (currentRow variant) 7=[5,9,10,15,9,9,9] ∧
    carry (rRow variant) 7=1 ∧ carry (rRow variant) (29-7)=0 ∧
    carry (pRow variant) 7=1 ∧ carry (pRow variant) (29-7)=0 ∧
    rRow variant 7=eighthValue variant := by
  have checked : ∀ v : Fin 5,
      0<gRow v 0 ∧
      (∀ i : Fin 28,gRow v i.val≤18) ∧
      (∀ i : Fin 28,gRow v i.val=gRow v (28-1-i.val)) ∧
      nextWidth (gRow v) 28=29 ∧
      nextWidth (rRow v) 29=29 ∧
      nextWidth (pRow v) 29=29 ∧
      wordPrefix (gRow v) 7=[10,15,1,16,16,7,11] ∧
      wordPrefix (rRow v) 7=[1,7,7,8,14,14,9] ∧
      wordPrefix (pRow v) 7=[2,14,14,17,9,9,9] ∧
      wordPrefix (currentRow v) 7=[5,9,10,15,9,9,9] ∧
      carry (rRow v) 7=1 ∧ carry (rRow v) (29-7)=0 ∧
      carry (pRow v) 7=1 ∧ carry (pRow v) (29-7)=0 ∧
      rRow v 7=eighthValue v := by decide +kernel
  exact checked variant

/-- Each case is a complete admissible physical history with exact widths,
all pointwise maps, the original three prefixes, and the SAME cut7.
No actual-orbit or canonical196 premise is asserted. -/
theorem physical_completions (variant : Fin 5) :
    Admissible 28 (gRow variant) ∧
    Admissible 29 (rRow variant) ∧
    Admissible 29 (pRow variant) ∧
    Admissible 29 (currentRow variant) ∧
    nextWidth (gRow variant) 28=29 ∧
    nextWidth (rRow variant) 29=29 ∧
    nextWidth (pRow variant) 29=29 ∧
    (∀ i,i<29 → nextColumns (gRow variant) 28 i=rRow variant i) ∧
    (∀ i,i<29 → nextColumns (rRow variant) 29 i=pRow variant i) ∧
    (∀ i,i<29 → nextColumns (pRow variant) 29 i=currentRow variant i) ∧
    wordPrefix (gRow variant) 7=[10,15,1,16,16,7,11] ∧
    wordPrefix (rRow variant) 7=[1,7,7,8,14,14,9] ∧
    wordPrefix (pRow variant) 7=[2,14,14,17,9,9,9] ∧
    wordPrefix (currentRow variant) 7=[5,9,10,15,9,9,9] ∧
    carry (rRow variant) 7=1 ∧ carry (rRow variant) (29-7)=0 ∧
    carry (pRow variant) 7=1 ∧ carry (pRow variant) (29-7)=0 ∧
    rRow variant 7=eighthValue variant := by
  rcases finite_checks variant with
    ⟨positive,bounded,symmetric,gWidth,rWidth,pWidth,
      gHead,rHead,pHead,cHead,rLow,rFar,pLow,pFar,eighth⟩
  have adG : Admissible 28 (gRow variant) := by
    refine ⟨by decide,positive,?_,?_,?_⟩
    · intro i hi
      exact bounded ⟨i,hi⟩
    · intro i hi
      exact symmetric ⟨i,hi⟩
    · intro i hi center
      omega
  have adR := admissible_next (gRow variant) 28 adG
  rw [gWidth] at adR
  change Admissible 29 (rRow variant) at adR
  have adP := admissible_next (rRow variant) 29 adR
  rw [rWidth] at adP
  change Admissible 29 (pRow variant) at adP
  have adC := admissible_next (pRow variant) 29 adP
  rw [pWidth] at adC
  change Admissible 29 (currentRow variant) at adC
  exact ⟨adG,adR,adP,adC,gWidth,rWidth,pWidth,
    (fun _ _ => rfl),(fun _ _ => rfl),(fun _ _ => rfl),
    gHead,rHead,pHead,cHead,rLow,rFar,pLow,pFar,eighth⟩

/-- The paired9 conclusion can be followed by2 in a full physical history.
This refutes an unconditional all-nine propagation claim from the local
physical premises alone, without making any actual196 assertion. -/
set_option maxHeartbeats 0 in
theorem nine_pair_can_exit :
    rRow ⟨4,by decide⟩ 7=9 ∧ rRow ⟨4,by decide⟩ 8=9 ∧
      rRow ⟨4,by decide⟩ 9=2 := by
  decide +kernel

#print axioms growWord
#print axioms gRow
#print axioms rRow
#print axioms pRow
#print axioms currentRow
#print axioms eighthValue
#print axioms physical_completions
#print axioms nine_pair_can_exit
end Direct196Overflow.COneAOneLiveParentPhysical
