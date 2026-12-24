import P196.V3ProtectedFront.OriginalClockCheck00
import P196.V3ProtectedFront.OriginalClockCheck01
import P196.V3ProtectedFront.OriginalClockCheck02
import P196.V3ProtectedFront.OriginalClockCheck03
import P196.V3ProtectedFront.OriginalClockCheck10
import P196.V3ProtectedFront.OriginalClockCheck11
import P196.V3ProtectedFront.OriginalClockCheck12
import P196.V3ProtectedFront.OriginalClockCheck13

/-! Eight complete finite original-source reach certificates.
Each closed calculation starts from the exact raw word defining originalValue;
no saved continuation state is an assumption. The list-step adapter is proved
equal to ordinary decimal iteration in OriginalClockDigits.
No earliest clock mismatch, infinite continuation, or P196 verdict is asserted. -/
namespace V3ProtectedFront.OriginalClockReach
open Agent120.Neutral
open V3ProtectedFront.Window
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

-- Each imported certificate composes explicit blocks of at most four steps.
private theorem checked_00 :
    (pairs (reachedDigits 0 0)).take 3=[8,9,0] := Check00.checked
private theorem checked_01 :
    (pairs (reachedDigits 0 1)).take 3=[8,9,0] := Check01.checked
private theorem checked_02 :
    (pairs (reachedDigits 0 2)).take 3=[8,9,0] := Check02.checked
private theorem checked_03 :
    (pairs (reachedDigits 0 3)).take 3=[8,9,0] := Check03.checked
private theorem checked_10 :
    (pairs (reachedDigits 1 0)).take 2=[8,8] := Check10.checked
private theorem checked_11 :
    (pairs (reachedDigits 1 1)).take 2=[8,8] := Check11.checked
private theorem checked_12 :
    (pairs (reachedDigits 1 2)).take 2=[8,8] := Check12.checked
private theorem checked_13 :
    (pairs (reachedDigits 1 3)).take 2=[8,8] := Check13.checked

private theorem checked_prefix (c : Fin 2) (i : Fin 4) :
    (pairs (reachedDigits c i)).take (targetPrefix c).length=targetPrefix c := by
  rcases c with ⟨c,hc⟩
  rcases i with ⟨i,hi⟩
  rcases (by omega : c=0 ∨ c=1) with rfl | rfl
  · rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl | rfl | rfl | rfl
    · exact checked_00
    · exact checked_01
    · exact checked_02
    · exact checked_03
  · rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl | rfl | rfl | rfl
    · exact checked_10
    · exact checked_11
    · exact checked_12
    · exact checked_13

/-- All eight exact original ordinary sources reach the displayed prefix
at the selected absolute time. No independent trace premise remains. -/
theorem original_prefix_reached (c : Fin 2) (i : Fin 4) :
    (sourceWord (orbit 10
      (SourceCapture.originalValue (neutral i) (outer i) (inner i) c)
      (reachTime c i))).take (targetPrefix c).length=targetPrefix c := by
  change (pairs (digits 10 (orbit 10 (seed c i) (reachTime c i)))).take
    (targetPrefix c).length=targetPrefix c
  rw [←reachedDigits_actual c i]
  exact checked_prefix c i

theorem uniform_0_1_0 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 0 1 0 0) 442)).take 3=
      [8,9,0] := original_prefix_reached 0 0
theorem uniform_9_1_2 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 9 1 2 0) 442)).take 3=
      [8,9,0] := original_prefix_reached 0 1
theorem uniform_0_2_0 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 0 2 0 0) 530)).take 3=
      [8,9,0] := original_prefix_reached 0 2
theorem uniform_9_3_2 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 9 3 2 0) 618)).take 3=
      [8,9,0] := original_prefix_reached 0 3

theorem plus7_0_1_0 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 0 1 0 1) 460)).take 2=
      [8,8] := original_prefix_reached 1 0
theorem plus7_9_1_2 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 9 1 2 1) 460)).take 2=
      [8,8] := original_prefix_reached 1 1
theorem plus7_0_2_0 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 0 2 0 1) 548)).take 2=
      [8,8] := original_prefix_reached 1 2
theorem plus7_9_3_2 :
    (sourceWord (orbit 10 (SourceCapture.originalValue 9 3 2 1) 636)).take 2=
      [8,8] := original_prefix_reached 1 3

#print axioms original_prefix_reached
#print axioms uniform_0_1_0
#print axioms uniform_9_1_2
#print axioms uniform_0_2_0
#print axioms uniform_9_3_2
#print axioms plus7_0_1_0
#print axioms plus7_9_1_2
#print axioms plus7_0_2_0
#print axioms plus7_9_3_2
end V3ProtectedFront.OriginalClockReach
