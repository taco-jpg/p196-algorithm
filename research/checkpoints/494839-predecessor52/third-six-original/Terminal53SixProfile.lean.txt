import P196.W20ScalarT240.OuterFourth53
import P196.W20ScalarT240.Terminal53B13Profile
import P196.W20ScalarT240.Terminal53B13Target

/-!
Original third-six composition. The independently accepted forward Fourth53
endpoint supplies the lower bound required by the saved backward chain.
No new arithmetic census, independently selected carry, or cap witness.
SOURCE ONLY: this composition and its pending imports require canonical gates.
-/
namespace W20ScalarT240.Terminal53SixProfile
open JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Discharge the former lower12 premise using the owner's original-caps API.
The Fin3 index names the SAME original offset; the laps are never identified. -/
private theorem original_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6) :
    12≤(rows.getD (b+53) []).getD 3 0 := by
  have hw : 4≤width := by
    have h := caps_width_five width rows hc
    omega
  obtain ⟨k,hbk⟩ : ∃ k : Fin 3, b=80*k.val := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨⟨0,by decide⟩,rfl⟩
    · exact ⟨⟨1,by decide⟩,rfl⟩
    · exact ⟨⟨2,by decide⟩,rfl⟩
  have index : b+53=53+80*k.val := by omega
  have hz : (rows.getD (53+80*k.val) []).getD 2 0 =
      6+10*(⟨0,by decide⟩ : Fin 2).val := by
    change (rows.getD (53+80*k.val) []).getD 2 0=6
    rw [←index]
    exact h6
  have hd := (OuterFourth53.caps_six_fourth_domain
    width rows hw hc k ⟨0,by decide⟩ hz).1
  change (rows.getD (53+80*k.val) []).getD 3 0=12 ∨
    (rows.getD (53+80*k.val) []).getD 3 0=13 ∨
    (rows.getD (53+80*k.val) []).getD 3 0=14 ∨
    (rows.getD (53+80*k.val) []).getD 3 0=16 ∨
    (rows.getD (53+80*k.val) []).getD 3 0=17 ∨
    (rows.getD (53+80*k.val) []).getD 3 0=18 at hd
  rw [←index] at hd
  omega

/-- The actual third-six branch has this complete saved temporal profile.
No fourth>=12 or B13 source-membership hypothesis remains. -/
theorem caps_phase53_six_original_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6) :
    (rows.getD (b+53) []).take 4 =
      [12,10,6,12+highCarry (b+49) (rows.getD (b+49) []) 5] ∧
    (rows.getD (b+49) []).take 4=[10,8,6,6] ∧
    Terminal53B13FifthChain.FifthChain rows b ∧
    Terminal53B13Profile.SixthProfile rows b := by
  have h12 := original_lower width rows hc b hb h6
  exact ⟨Terminal53B13Target.caps_phase53_six_lower_target
      width rows hc b hb h6 h12,
    Terminal53B13Profile.caps_phase53_six_lower_profile
      width rows hc b hb h6 h12⟩

#print axioms caps_phase53_six_original_profile
end W20ScalarT240.Terminal53SixProfile
