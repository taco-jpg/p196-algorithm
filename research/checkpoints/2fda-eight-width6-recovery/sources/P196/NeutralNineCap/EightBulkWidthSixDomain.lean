import P196.NeutralNineCap.EightBulkOpeningHead
import P196.NeutralNineCap.EightBulkRootCharge
import P196.NeutralNineCap.Root114Gate

/-! The exact necessary root domain for the separately claimed width-six
RIGHT-cap census. All filters come from existing physical theorems. The
actual opening eight edges and the genuine closing edge are retained.
There is no finite enumeration, transition table, or exclusion here.
-/
namespace NeutralNineCap.EightBulkWidthSixDomain

open Agent2Exterior
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkMass
open NeutralNineCap.EightBulkTail NeutralNineCap.EightBulkRootCharge
open NeutralNineCap.EightBulkRootOne

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Parameters are the four free entries in [0,b,c,d,x,4]. The last
implication is the already checked seven-edge suffix [c,1,1,4] law. -/
def rootFilter (b c d x : Nat) : Prop :=
  b<19 ∧ c<19 ∧ d∈[1,3,5,10,12,14] ∧ (x=1 ∨ x=10) ∧
    (-(b:Int)+(c:Int)-(d:Int)+(x:Int)-4)%11=8 ∧
    (d=1 → x=1 → c∈[0,4,5,13,14])

private theorem list_length_six (Q : List Nat) (h : Q.length=6) :
    ∃ a b c d x e, Q=[a,b,c,d,x,e] := by
  cases Q with
  | nil => simp at h
  | cons a Q =>
    cases Q with
    | nil => simp at h
    | cons b Q =>
      cases Q with
      | nil => simp at h
      | cons c Q =>
        cases Q with
        | nil => simp at h
        | cons d Q =>
          cases Q with
          | nil => simp at h
          | cons x Q =>
            cases Q with
            | nil => simp at h
            | cons e Q =>
              have hq : Q.length=0 := by
                simp only [List.length_cons] at h
                omega
              have he : Q=[] := List.length_eq_zero_iff.mp hq
              exact ⟨a,b,c,d,x,e,by rw [he]⟩

/-- Every actual positive whole-clock return of free width six has a
root in the declared domain. No condition is imposed on the second or
third entry beyond its proven coefficient bound and the stated filters. -/
theorem returning_width_six_root (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hW : (R 0).length=6) :
    ∃ b c d x, R 0=[0,b,c,d,x,4] ∧ rootFilter b c d x := by
  obtain ⟨a,b,c,d,x,e,hroot⟩ := list_length_six (R 0) hW
  have opening : ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)) := by
    intro t ht
    have he := h t (by omega)
    have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,existingEightTailWordNext t] at he
    exact he
  have hhead := EightBulkOpeningHead.opening_head_zero R opening (by omega)
  rw [hroot] at hhead
  change a=0 at hhead
  subst a
  have h0 := h 0 (by omega)
  have hb : b<19 := by
    have hh := h0.1 b (by simp [hroot])
    omega
  have hc : c<19 := by
    have hh := h0.1 c (by simp [hroot])
    omega
  have he := (returning_right_cap_root_terminal_four k R hk h [0,b,c,d,x] e
    (by simpa only [List.cons_append,List.nil_append] using hroot)).1
  subst e
  have hx := returning_right_cap_root_penultimate_options k R hk h [0,b,c,d] x 4
    (by simpa only [List.cons_append,List.nil_append] using hroot)
  have hd := returning_right_cap_root_third_options k R hk h [0,b,c] d x
    (by simpa only [List.cons_append,List.nil_append] using hroot)
  have charge := returning_right_cap_root_charge_even k R hk h
    (by rw [hW]; decide)
  rw [hroot] at charge
  have hmod : (-(b:Int)+(c:Int)-(d:Int)+(x:Int)-4)%11=8 := by
    simp only [alternatingSum] at charge
    omega
  have h114 : d=1 → x=1 → c∈[0,4,5,13,14] := by
    intro hd1 hx1
    subst d
    subst x
    exact Root114Gate.returning_eight_root_options k R hk h [0,b] c
      (by simpa only [List.cons_append,List.nil_append] using hroot)
  exact ⟨b,c,d,x,hroot,hb,hc,hd,hx,hmod,h114⟩

/-- The two previously inspected roots are outside the necessary domain;
this is only a filter fact, not another evaluation of their trajectories. -/
theorem old_selected_thirds_outside (b c x : Nat) :
    ¬rootFilter b c 0 x ∧ ¬rootFilter b c 11 x := by
  simp [rootFilter]

#print axioms returning_width_six_root
#print axioms old_selected_thirds_outside

end NeutralNineCap.EightBulkWidthSixDomain
