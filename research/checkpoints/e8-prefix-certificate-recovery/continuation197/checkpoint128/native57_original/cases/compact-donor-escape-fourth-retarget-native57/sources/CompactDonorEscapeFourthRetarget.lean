import CompactDonorEscapeFourColumns
import Lean.PrivateName

/-! Exact high-carry retargeting of the selected fourth column.
The previous three full Links are retained. The second endpoint quantifies
over every actual fourth target for this same column, not only the displayed
target. No other fourth coefficient column or donor cap is excluded. -/
namespace Rec0Rotation.CompactDonorEscapeFourthRetarget
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def retargetFourth : Profile := fun i =>
  if phase80 i=36 then ⟨0,1,0⟩ else profileFour i

macro "escapeFourthSource" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeFourColumns
    `Rec0Rotation.CompactDonorEscapeFourColumns.fourth_source_window))

macro "escapeFourthTarget" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeFourColumns
    `Rec0Rotation.CompactDonorEscapeFourColumns.fourth_target_window))

private theorem retarget_link :
    Link profileThree columnFour retargetFourth := by
  intro i
  by_cases h36 : phase80 i=36
  · have ht := fourTick i
    have hn : phase80 (tick i)=37 := by omega
    have h4 : i.val%4=0 := by dsimp only [phase80] at h36; omega
    have hx : columnFour i=5 := by simp [columnFour,fourthCoefficient,h36]
    have hy : columnFour (tick i)=6 := by simp [columnFour,fourthCoefficient,hn]
    have hp : profileFour i=(⟨0,0,1⟩ : Port) := by
      have htgt := escapeFourthTarget i (⟨4,by omega⟩ : Fin 17)
        (by change phase80 i=36; exact h36)
      change profileFour i=(⟨0,0,1⟩ : Port) at htgt
      exact htgt
    have hold := (fourPhase i.val _ _ _ _).mp
      (four_original_links.2.2.2.1 i)
    rw [h4,hx,hy,hp] at hold
    have hnew : Step 0 (profileThree i) 5 6 (⟨0,1,0⟩ : Port) := by
      simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,
        W20ScalarT240.clock,W20ScalarT240.advance] using hold
    apply (fourPhase i.val _ _ _ _).mpr
    simpa only [h4,hx,hy,retargetFourth,h36,ite_true] using hnew
  · simpa only [retargetFourth,h36,ite_false] using
      four_original_links.2.2.2.1 i

private theorem retarget_valid (i : Time) : Valid i.val (retargetFourth i) := by
  by_cases h36 : phase80 i=36
  · have h4 : i.val%4=0 := by dsimp only [phase80] at h36; omega
    simp [retargetFourth,h36,Valid,Legal,W20ScalarT240.clock,h4]
  · simpa only [retargetFourth,h36,ite_false] using
      four_original_links.2.2.2.2.2.2.2 i

/-- The phase36 high-carry change is a genuine fourth target for the
same fourth column. All preceding full profiles and coefficients remain exact. -/
theorem retargeted_four_links :
    Link (donorProfile 0) (firstColumn branches) middle ∧
    Link middle columnTwo profileTwo ∧
    Link profileTwo columnThree profileThree ∧
    Link profileThree columnFour retargetFourth ∧
    (∀ i : Time, Valid i.val (middle i)) ∧
    (∀ i : Time, Valid i.val (profileTwo i)) ∧
    (∀ i : Time, Valid i.val (profileThree i)) ∧
    (∀ i : Time, Valid i.val (retargetFourth i)) := by
  exact ⟨four_original_links.1,four_original_links.2.1,
    four_original_links.2.2.1,retarget_link,
    four_original_links.2.2.2.2.1,
    four_original_links.2.2.2.2.2.1,
    four_original_links.2.2.2.2.2.2.1,retarget_valid⟩

/-- Every actual fourth target for the selected column is blocked at the
next Link. The target's high fields are obtained from the SAME next Link's
source validity and are never identified with the selected recipe. -/
theorem fourth_column_no_fifth (p q : Profile) (x : Column)
    (h4 : Link profileThree columnFour p)
    (h5 : Link p x q) : False := by
  have hp34 := escapeFourthSource (⟨34,by omega⟩ : Time)
    (⟨2,by omega⟩ : Fin 17) (by rfl)
  have hp35 := escapeFourthSource (⟨35,by omega⟩ : Time)
    (⟨3,by omega⟩ : Fin 17) (by rfl)
  have hp36 := escapeFourthSource (⟨36,by omega⟩ : Time)
    (⟨4,by omega⟩ : Fin 17) (by rfl)
  change profileThree (⟨34,by omega⟩ : Time)=(⟨0,1,5⟩ : Port) at hp34
  change profileThree (⟨35,by omega⟩ : Time)=(⟨1,1,0⟩ : Port) at hp35
  change profileThree (⟨36,by omega⟩ : Time)=(⟨0,0,5⟩ : Port) at hp36
  have s34 := h4 (⟨34,by omega⟩ : Time)
  have s35 := h4 (⟨35,by omega⟩ : Time)
  have s36 := h4 (⟨36,by omega⟩ : Time)
  change Step 34 (profileThree ⟨34,by omega⟩) 17 12 (p ⟨34,by omega⟩) at s34
  change Step 35 (profileThree ⟨35,by omega⟩) 12 5 (p ⟨35,by omega⟩) at s35
  change Step 36 (profileThree ⟨36,by omega⟩) 5 6 (p ⟨36,by omega⟩) at s36
  rw [hp34] at s34
  rw [hp35] at s35
  rw [hp36] at s36
  have t34 := h5 (⟨34,by omega⟩ : Time)
  have t35 := h5 (⟨35,by omega⟩ : Time)
  have t36 := h5 (⟨36,by omega⟩ : Time)
  change Step 34 (p ⟨34,by omega⟩) (x ⟨34,by omega⟩)
    (x ⟨35,by omega⟩) (q ⟨34,by omega⟩) at t34
  change Step 35 (p ⟨35,by omega⟩) (x ⟨35,by omega⟩)
    (x ⟨36,by omega⟩) (q ⟨35,by omega⟩) at t35
  change Step 36 (p ⟨36,by omega⟩) (x ⟨36,by omega⟩)
    (x ⟨37,by omega⟩) (q ⟨36,by omega⟩) at t36
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at s34 s35 s36 t34 t35 t36
  have hd34 : 7≤(p (⟨34,by omega⟩ : Time)).delay := by omega
  have hl35 : (p (⟨35,by omega⟩ : Time)).lo=1 := by omega
  have hh35 : (p (⟨35,by omega⟩ : Time)).hi=0 := by omega
  have hl36 : (p (⟨36,by omega⟩ : Time)).lo=0 := by omega
  have hd36 : (p (⟨36,by omega⟩ : Time)).delay≤1 := by omega
  have hx36 : x (⟨36,by omega⟩ : Time)≤11 ∧
      x (⟨36,by omega⟩ : Time)≠9 := by omega
  have hx35 : x (⟨35,by omega⟩ : Time)≤5 := by omega
  omega

/-- The explicit high-carry retarget itself cannot supply a fifth Link. -/
theorem retarget_fourth_no_next (p : Profile) (x : Column)
    (h : Link retargetFourth x p) : False := by
  exact fourth_column_no_fifth retargetFourth p x retarget_link h

#check @retargeted_four_links
#print axioms retargeted_four_links
#check @fourth_column_no_fifth
#print axioms fourth_column_no_fifth
#check @retarget_fourth_no_next
#print axioms retarget_fourth_no_next
end Rec0Rotation.CompactDonorEscapeFourthRetarget
