import P196.Foundations.LychrelDigitSums

/-! An actual fourth predecessor can contain zero even inside an ordinary
image. Its fifth predecessor is positive. All antecedents are nonpalindromic
multiples of ninety-nine. No regular-seed orbit is asserted. -/
namespace X07AdaptiveZeros.ExceptionalFourthZeroWitness
open DecimalDigits Lychrel196
set_option Elab.async false
set_option maxRecDepth 10000

def before : Nat := 97948999930051000071
def image : Nat := 114949014934050985050
def beforeDigits (i : Nat) : Nat := ([1,7,0,0,0,0,1,5,0,0,3,9,9,9,9,8,4,9,7,9] : List Nat).getD i 0
def imageDigits (i : Nat) : Nat := ([0,5,0,5,8,9,0,5,0,4,3,9,4,1,0,9,4,9,4,1,1] : List Nat).getD i 0

theorem before_canonical : Canonical before beforeDigits 20 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  have hf : ∀ i : Fin 20, beforeDigits i.val≤9 := by decide +kernel
  intro i hi
  exact hf ⟨i,hi⟩

theorem image_canonical : Canonical image imageDigits 21 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  have hf : ∀ i : Fin 21, imageDigits i.val≤9 := by decide +kernel
  intro i hi
  exact hf ⟨i,hi⟩

theorem paired_rows :
    (List.range 20).map (columnSum beforeDigits 20)=[10,14,9,4,8,9,10,14,9,3,3,9,14,10,9,8,4,9,14,10] ∧
    (List.range 21).map (columnSum imageDigits 21)=[1,6,4,14,12,18,0,6,4,13,6,13,4,6,0,18,12,14,4,6,1] := by
  decide +kernel

theorem step_chain :
    step before=image ∧
    step image=165538065373461934461 ∧
    step 165538065373461934461=329977229747022770022 ∧
    step 329977229747022770022=550054450494945549945 ∧
    step 550054450494945549945=11*10^9*(10^11-1) := by decide +kernel

theorem image_four_steps : orbit image 4=11*10^9*(10^11-1) := by
  change step (step (step (step image)))=_
  rw [step_chain.2.1,step_chain.2.2.1,step_chain.2.2.2.1,step_chain.2.2.2.2]

theorem source_positive_image_zero :
    (∀ i, i<20 → 0<columnSum beforeDigits 20 i) ∧
      columnSum imageDigits 21 6=0 := by
  have hf : ∀ i : Fin 20, 0<columnSum beforeDigits 20 i.val := by decide +kernel
  exact ⟨fun i hi => hf ⟨i,hi⟩,by decide +kernel⟩

theorem antecedents :
    ∀ t, t<5 → ¬Palindrome (orbit before t) ∧ orbit before t%99=0 := by
  have hf : ∀ t : Fin 5,
      ¬Palindrome (orbit before t.val) ∧ orbit before t.val%99=0 := by decide +kernel
  intro t ht
  exact hf ⟨t,ht⟩

#print axioms before_canonical
#print axioms image_canonical
#print axioms paired_rows
#print axioms step_chain
#print axioms image_four_steps
#print axioms source_positive_image_zero
#print axioms antecedents
end X07AdaptiveZeros.ExceptionalFourthZeroWitness

