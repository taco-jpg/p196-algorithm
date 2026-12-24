import P196.PeriodicCapReturn.RightRootSixteen.Core
import P196.PeriodicCapReturn.RightExterior
import P196.PeriodicCapReturn.SpatialThreeCharge

/-! A lower bound for the actual spatial-three cut-two right cap.
Existing root-pair, exterior-tail and mod11 theorems exclude every root
length below six. No physical table or finite trajectory is recomputed.
All statements retain the complete original 684-edge cap predicate. -/
namespace PeriodicCapReturn.RightWidthSix
open N228SpatialThreeBulk Agent2Exterior PaperMod11
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem no_zero (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) (hz : R 0=[]) : False := by
  have hc := SpatialThreeCharge.returning_right_root_charge684 2 R h
  rw [hz] at hc
  change (0:Int)%11=1 at hc
  omega

private theorem no_one (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) (a : Nat)
    (hz : R 0=[a]) : False := by
  have ha := (RightExterior.returning_right_root_terminal684 2 R h [] a hz).1
  have hc := SpatialThreeCharge.returning_right_root_charge684 2 R h
  rw [hz,ha] at hc
  change (4:Int)%11=5 at hc
  omega

private theorem no_two (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) (a b : Nat)
    (hz : R 0=[a,b]) : False := by
  have ha := RightExterior.returning_right_root_penultimate684 2 R h [] a b hz
  have hb := (RightExterior.returning_right_root_terminal684 2 R h [a] b hz).1
  have hc := SpatialThreeCharge.returning_right_root_charge684 2 R h
  rw [hz,hb] at hc
  simp only [hz,List.length_cons,List.length_nil,
    show SpatialThreeCharge.rootResidue 2 2=1 from rfl] at hc
  change alternatingSum [a,4]%11=1 at hc
  simp only [alternatingSum,Int.sub_zero] at hc
  rcases ha with rfl | rfl <;> omega

private theorem no_three (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) (a b c : Nat)
    (hz : R 0=[a,b,c]) : False := by
  have hp := RightRootSixteen.returning_cut2_root_pair684 R a b [c] hz h
  have ht := RightExterior.returning_right_root_tail684 2 R h [] a b c hz
  have ha := ht.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  omega

private theorem no_four (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) (a b c d : Nat)
    (hz : R 0=[a,b,c,d]) : False := by
  have hp := RightRootSixteen.returning_cut2_root_pair684 R a b [c,d] hz h
  have ht := RightExterior.returning_right_root_tail684 2 R h [a] b c d hz
  have hb := ht.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  omega

private theorem no_five (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) (a b c d e : Nat)
    (hz : R 0=[a,b,c,d,e]) : False := by
  have hp := RightRootSixteen.returning_cut2_root_pair684 R a b [c,d,e] hz h
  have ht := RightExterior.returning_right_root_tail684 2 R h [a,b] c d e hz
  rcases hp with ⟨ha,hb⟩
  rcases ht with ⟨hc,hd,he⟩
  subst e
  have hcharge := SpatialThreeCharge.returning_right_root_charge684 2 R h
  rw [hz] at hcharge
  simp only [hz,List.length_cons,List.length_nil,
    show SpatialThreeCharge.rootResidue 5 2=5 from rfl] at hcharge
  change alternatingSum [a,b,c,d,4]%11=5 at hcharge
  simp only [alternatingSum,Int.sub_zero] at hcharge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- No extra width, suffix, carry or shorter-period premise is required.
The accepted full-cap root and charge restrictions rule out lengths zero
through five, so the four-retained-cell physical bridge has enough width. -/
theorem returning_cut2_width_ge_six684 (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) : 6≤(R 0).length := by
  by_cases hn : 6≤(R 0).length
  · exact hn
  · apply False.elim
    have hl : (R 0).length<6 := by omega
    cases hz : R 0 with
    | nil => exact no_zero R h hz
    | cons a A =>
      cases A with
      | nil => exact no_one R h a hz
      | cons b B =>
        cases B with
        | nil => exact no_two R h a b hz
        | cons c C =>
          cases C with
          | nil => exact no_three R h a b c hz
          | cons d D =>
            cases D with
            | nil => exact no_four R h a b c d hz
            | cons e E =>
              cases E with
              | nil => exact no_five R h a b c d e hz
              | cons f F =>
                simp only [hz,List.length_cons] at hl
                omega

theorem returning_cut2_all_widths_ge_six684 (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    ∀ t, t<684 → 6≤(R t).length := by
  intro t ht
  have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u 2)
    (fun _=>rfl) R h t ht
  rw [he]
  exact returning_cut2_width_ge_six684 R h

theorem checked_cut2_width_ge_six684 (left right : List (List Nat))
    (h : capsB 684 (fun t=>tile t 2) left right=true) :
    6≤(right.getD 0 []).length :=
  returning_cut2_width_ge_six684 (fun t=>right.getD t [])
    (capsB_sound 684 (fun t=>tile t 2) left right h).2

#print axioms returning_cut2_width_ge_six684
#print axioms returning_cut2_all_widths_ge_six684
#print axioms checked_cut2_width_ge_six684
end PeriodicCapReturn.RightWidthSix
