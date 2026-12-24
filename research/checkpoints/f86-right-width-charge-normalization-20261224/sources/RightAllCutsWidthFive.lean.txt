import P196.PeriodicCapReturn.RightSpatialCutTransport
import P196.PeriodicCapReturn.RightWidthSix

/-! Uniform positive width for every actual spatial-three right cut.
The cut2 lower bound and physical spatial padding give cut0 width>=5 and
cut1 width>=4. The sole remaining width-four cut1 case contradicts the
already accepted pair, exterior suffix and mod11 root constraints. -/
namespace PeriodicCapReturn.RightAllCutsWidthFive
open N228SpatialThreeBulk RightSpatialCutTransport Agent2Exterior PaperMod11
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem cut_zero_width (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 0) R) : 5≤(R 0).length := by
  have hw := RightWidthSix.returning_cut2_width_ge_six684 (padOne R)
    (cut_zero_to_two684 R h)
  simp only [padOne,List.length_cons] at hw
  omega

private theorem cut_one_at_least_four (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 1) R) : 4≤(R 0).length := by
  have hw := RightWidthSix.returning_cut2_width_ge_six684 (padTwo R)
    (cut_one_to_two684 R h)
  simp only [padTwo,List.length_cons] at hw
  omega

private theorem no_cut_one_four (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 1) R) (a b c d : Nat)
    (hz : R 0=[a,b,c,d]) : False := by
  have hp := RightRootSixteen.returning_right_root_pair684
    (1 : Fin 3) R a b [c,d] hz h
  simp [RightRootSixteen.rootPairs,RightRootSixteen.admissible] at hp
  have ha : a=4 ∨ a=6 ∨ a=8 ∨ a=13 ∨ a=15 ∨ a=17 := by omega
  have hab : a=13 → b≠5 := by omega
  have ht := RightExterior.returning_right_root_tail684 1 R h [a] b c d hz
  rcases ht with ⟨hb,hc,hd⟩
  subst d
  have hcharge := SpatialThreeCharge.returning_right_root_charge684 1 R h
  rw [hz] at hcharge
  simp only [hz,List.length_cons,List.length_nil,
    show SpatialThreeCharge.rootResidue 4 1=3 from rfl] at hcharge
  change alternatingSum [a,b,c,4]%11=3 at hcharge
  simp only [alternatingSum,Int.sub_zero] at hcharge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;>
    omega

private theorem cut_one_width (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 1) R) : 5≤(R 0).length := by
  have hw := cut_one_at_least_four R h
  by_cases hg : 5≤(R 0).length
  · exact hg
  · apply False.elim
    have hl : (R 0).length=4 := by omega
    cases hz : R 0 with
    | nil => simp only [hz,List.length_nil] at hl; omega
    | cons a A =>
      cases A with
      | nil => simp only [hz,List.length_cons,List.length_nil] at hl; omega
      | cons b B =>
        cases B with
        | nil => simp only [hz,List.length_cons,List.length_nil] at hl; omega
        | cons c C =>
          cases C with
          | nil => simp only [hz,List.length_cons,List.length_nil] at hl; omega
          | cons d D =>
            cases D with
            | nil => exact no_cut_one_four R h a b c d hz
            | cons e E =>
              simp only [hz,List.length_cons] at hl
              omega

/-- Every finite original684 right cap, at any spatial cut, has at least
five free coefficients. No prefix-forcing or extra width premise occurs. -/
theorem returning_right_width_ge_five684 (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s.val) R) : 5≤(R 0).length := by
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
  rcases hs with hs | hs | hs
  · rw [hs] at h
    exact cut_zero_width R h
  · rw [hs] at h
    exact cut_one_width R h
  · rw [hs] at h
    have hw := RightWidthSix.returning_cut2_width_ge_six684 R h
    omega

theorem returning_right_all_widths_ge_five684 (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    ∀ t, t<684 → 5≤(R t).length := by
  intro t ht
  have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u s.val)
    (fun _=>rfl) R h t ht
  rw [he]
  exact returning_right_width_ge_five684 s R h

theorem checked_right_width_ge_five684 (s : Fin 3) (left right : List (List Nat))
    (h : capsB 684 (fun t=>tile t s.val) left right=true) :
    5≤(right.getD 0 []).length :=
  returning_right_width_ge_five684 s (fun t=>right.getD t [])
    (capsB_sound 684 (fun t=>tile t s.val) left right h).2

#print axioms returning_right_width_ge_five684
#print axioms returning_right_all_widths_ge_five684
#print axioms checked_right_width_ge_five684
end PeriodicCapReturn.RightAllCutsWidthFive
