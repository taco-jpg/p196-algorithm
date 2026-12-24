import P196.PeriodicCapReturn.LeftFiveHead
import P196.PeriodicCapReturn.LeftFiveS0H8
import P196.PeriodicCapReturn.LeftFiveS0H17
import P196.PeriodicCapReturn.LeftFiveS0H18
import P196.PeriodicCapReturn.LeftFiveS1H8
import P196.PeriodicCapReturn.LeftFiveS1H17
import P196.PeriodicCapReturn.LeftFiveS1H18
import P196.PeriodicCapReturn.LeftFiveS2H8
import P196.PeriodicCapReturn.LeftFiveS2H17
import P196.PeriodicCapReturn.LeftFiveS2H18
import P196.N228SpatialThreeBulk.RootPin

/-! Kernel certificate assembly for complete physical period684 LEFT caps.
The genuine final-to-first edge supplies the existing root-tail pin.
Only the root width is prescribed; no shorter temporal equality is assumed. -/
namespace PeriodicCapReturn.LeftFive
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem five_coefficients (Q : List Nat) (h : Q.length=5) :
    ∃ a b c d e : Nat, Q=[a,b,c,d,e] := by
  cases Q with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b B =>
      cases B with
      | nil => simp at h
      | cons c C =>
        cases C with
        | nil => simp at h
        | cons d D =>
          cases D with
          | nil => simp at h
          | cons e E =>
            have he : E=[] := List.length_eq_zero_iff.mp (by simpa using h)
            subst E
            exact ⟨a,b,c,d,e,rfl⟩

/-- Reuse of the checked two-edge root pin at the actual683-to0 seam. -/
theorem root_pin684 (s : Nat) (hs : s<3) (P : Nat → List Nat)
    (Z : List Nat) (x : Nat) (hz : P 0=Z++[x])
    (h : LeftCaps 684 (fun t=>tile t s) P) : x=cell 0 (s+2) := by
  have hp := h 683 (by decide)
  have hr := h 0 (by decide)
  change Accept (leftFrameAt 227 s) (P 683++word 227 s)
    (P 0++word 0 s) at hp
  change Accept (leftFrameAt 0 s) (P 0++word 0 s)
    (P 1++word 1 s) at hr
  rw [hz] at hp hr
  exact (RootPin.accepted_root_pin s hs (P 683) Z (P 1) x hp hr).1

private theorem certificate_cases (s a : Nat) (hs : s<3)
    (ha : a=8 ∨ a=17 ∨ a=18) : LeftFiveCheck.certificate s a=true := by
  have hcuts : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcuts with rfl|rfl|rfl <;> rcases ha with rfl|rfl|rfl
  · exact LeftFiveCheck.checked_s0_h8
  · exact LeftFiveCheck.checked_s0_h17
  · exact LeftFiveCheck.checked_s0_h18
  · exact LeftFiveCheck.checked_s1_h8
  · exact LeftFiveCheck.checked_s1_h17
  · exact LeftFiveCheck.checked_s1_h18
  · exact LeftFiveCheck.checked_s2_h8
  · exact LeftFiveCheck.checked_s2_h17
  · exact LeftFiveCheck.checked_s2_h18

/-- All three spatial cuts exclude a width5 root in the complete684-row
physical cap predicate. The683-to0 edge is used; no114/228/456 row period,
independent carry choice, or native-search result appears as a premise. -/
theorem no_left_caps684_width5 (s : Nat) (hs : s<3)
    (P : Nat → List Nat) (hwidth : (P 0).length=5) :
    ¬ LeftCaps 684 (fun t=>tile t s) P := by
  intro h
  obtain ⟨a,b,c,d,e,hroot⟩ := five_coefficients (P 0) hwidth
  have htail : e=cell 0 (s+2) :=
    root_pin684 s hs P [a,b,c,d] e hroot h
  have nonempty (t : Nat) : P t++word t s≠[] := by
    intro he
    have hl := congrArg List.length he
    change (P t).length+3=0 at hl
    omega
  obtain ⟨a1,A1,hform1⟩ := List.exists_cons_of_ne_nil (nonempty 1)
  obtain ⟨a2,A2,hform2⟩ := List.exists_cons_of_ne_nil (nonempty 2)
  obtain ⟨a3,A3,hform3⟩ := List.exists_cons_of_ne_nil (nonempty 3)
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  change Accept (leftFrameAt 0 s) (P 0++word 0 s)
    (P 1++word 1 s) at e0
  change Accept (leftFrameAt 1 s) (P 1++word 1 s)
    (P 2++word 2 s) at e1
  change Accept (leftFrameAt 2 s) (P 2++word 2 s)
    (P 3++word 3 s) at e2
  change Accept (leftFrameAt 3 s) (P 3++word 3 s)
    (P 4++word 4 s) at e3
  have bounds := e0.1
  rw [hroot] at bounds
  have hb : b≤18 := bounds b (by simp)
  have hc : c≤18 := bounds c (by simp)
  have hd : d≤18 := bounds d (by simp)
  rw [hroot,hform1] at e0
  rw [hform1,hform2] at e1
  rw [hform2,hform3] at e2
  rw [hform3] at e3
  have hhead := LeftFiveHead.left_first_four_head_cases
    (fun t=>tile t s) a a1 a2 a3 ([b,c,d,e]++word 0 s) A1 A2 A3
    (P 4++word 4 s) e0 e1 e2 e3
  have hw := Dynamics.walk_of_edges true (fun t=>leftFrameAt t s)
    (fun t=>word t s) 9 0 P (by
      intro i hi
      have he := h i (by omega)
      have hm : (i+1)%684=i+1 := Nat.mod_eq_of_lt (by omega)
      simpa only [Dynamics.join,if_true,Nat.zero_add,hm] using he)
  rw [hroot,htail] at hw
  have hn := LeftFiveCheck.checked_reject s a b c d hb hc hd
    (certificate_cases s a hs hhead)
  rw [hn] at hw
  cases hw

#print axioms root_pin684
#print axioms no_left_caps684_width5
end PeriodicCapReturn.LeftFive
