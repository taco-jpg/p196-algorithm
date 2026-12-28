import P196.Actual196BSecondNongrowingContinuationFinite

/-! Two extra coefficients of the same retained oldest row.
Bound to the saved column9 and10 edge tables; no new search during authoring. -/
namespace Actual196BSecondNongrowingElevenPrefixFinite

open Actual196AZeroTagTwoFourteenClock Actual196BSecondNongrowingHistoryFinite
open Actual196BSecondNongrowingContinuationFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def ForcedInputs (s : List Cell) : Prop :=
  ∀ a : Fin 19, ∀ z ∈ follow (specs 4 4) s 9 a.val,
    (z.1=0 ∨ z.1=11) →
    ∀ b : Fin 19, ∀ w ∈ follow (specs 4 4) z.2 10 b.val,
      (w.1=0 ∨ w.1=11) → a.val=7 ∧ b.val=9

local instance forcedInputsDecidable (s : List Cell) : Decidable (ForcedInputs s) := by
  unfold ForcedInputs
  infer_instance

private theorem checked_inputs :
    continuingFrames.all (fun s => decide (ForcedInputs s))=true := by
  decide +kernel

/-- The same retained frame and two genuine binary outputs force both inputs. -/
theorem next_two_inputs_forced
    (b c : Nat) (f : Nat → List Cell) (a out : Nat → Nat)
    (hframe : f 9∈continuingFrames)
    (ha9 : a 9≤18) (ha10 : a 10≤18)
    (ho9 : out 9=0 ∨ out 9=11) (ho10 : out 10=0 ∨ out 10=11)
    (hf9 : (out 9,f 10)∈follow (specs b c) (f 9) 9 (a 9))
    (hf10 : (out 10,f 11)∈follow (specs b c) (f 10) 10 (a 10)) :
    a 9=7 ∧ a 10=9 := by
  have hcheck : ForcedInputs (f 9) :=
    of_decide_eq_true ((List.all_eq_true.mp checked_inputs) _ hframe)
  have h9 : (out 9,f 10)∈follow (specs 4 4) (f 9) 9 (a 9) := by
    rw [←follow_after_three_public b c 9 (f 9) (a 9) (by decide)]
    exact hf9
  have h10 : (out 10,f 11)∈follow (specs 4 4) (f 10) 10 (a 10) := by
    rw [←follow_after_three_public b c 10 (f 10) (a 10) (by decide)]
    exact hf10
  exact hcheck ⟨a 9,by omega⟩ (out 9,f 10) h9 ho9
    ⟨a 10,by omega⟩ (out 10,f 11) h10 ho10

/-- Reuse the existing five-column restriction at the same frame function. -/
theorem same_oldest_inputs_forced
    (b c : Nat) (f : Nat → List Cell) (a out : Nat → Nat)
    (hpair : (suffixWord a 6,f 9)∈correlatedLevelEight)
    (ha : ∀ i, 9≤i → i≤13 → a i≤18)
    (hout : ∀ i, 9≤i → i≤13 → out i=0 ∨ out i=11)
    (hf : ∀ i, 9≤i → i≤13 →
      (out i,f (i+1))∈follow (specs b c) (f i) i (a i)) :
    a 9=7 ∧ a 10=9 := by
  exact next_two_inputs_forced b c f a out
    (continuation_frame_restricted b c f a out hpair ha hout hf)
    (ha 9 (by decide) (by decide)) (ha 10 (by decide) (by decide))
    (hout 9 (by decide) (by decide)) (hout 10 (by decide) (by decide))
    (hf 9 (by decide) (by decide)) (hf 10 (by decide) (by decide))

def extendedWords : List (List Nat) :=
  continuedWords.map (fun w => w ++ [7,9])

theorem extended_word_count :
    extendedWords.length=14 ∧ extendedWords.Nodup ∧
      extendedWords.all (fun w => decide (w.length=11))=true := by
  decide +kernel

#print axioms next_two_inputs_forced
#print axioms same_oldest_inputs_forced
#print axioms extended_word_count

end Actual196BSecondNongrowingElevenPrefixFinite
