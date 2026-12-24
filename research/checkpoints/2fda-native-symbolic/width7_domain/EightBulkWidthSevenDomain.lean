import P196.NeutralNineCap.EightBulkWidthSixDomain
import P196.NeutralNineCap.EightBulkOpeningSecondNine
import Lean.PrivateName

/-! Necessary roots for the separately claimed free-width-seven RIGHT case
of the existing eight-cell A/B band. The full actual return supplies its
opening eight edges and genuine closing edge. Every filter is an existing
physical consequence; there is no root enumeration or trajectory here.
The completed width-six sources, objects and results are unchanged.
-/
namespace NeutralNineCap.EightBulkWidthSevenDomain

open Agent2Exterior
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkMass
open NeutralNineCap.EightBulkTail NeutralNineCap.EightBulkRootCharge
open NeutralNineCap.EightBulkRootOne

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingWidthSixListDecomposition" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkWidthSixDomain
    `NeutralNineCap.EightBulkWidthSixDomain.list_length_six))

/-- Five remaining entries in [0,b,c,d,e,x,4]. SecondNine excludes only
the second free coefficient9/18. Root114 concerns the fourth-from-last d. -/
def rootFilter (b c d e x : Nat) : Prop :=
  b<19 ∧ c<19 ∧ d<19 ∧ b≠9 ∧ b≠18 ∧
    e∈[1,3,5,10,12,14] ∧ (x=1 ∨ x=10) ∧
    (-(b:Int)+(c:Int)-(d:Int)+(e:Int)-(x:Int)+4)%11=1 ∧
    (e=1 → x=1 → d∈[0,4,5,13,14])

private theorem list_length_seven (Q : List Nat) (h : Q.length=7) :
    ∃ a b c d e x z, Q=[a,b,c,d,e,x,z] := by
  cases Q with
  | nil => simp at h
  | cons a Q =>
    have hq : Q.length=6 := by
      simp only [List.length_cons] at h
      omega
    obtain ⟨b,c,d,e,x,z,hQ⟩ := existingWidthSixListDecomposition Q hq
    exact ⟨a,b,c,d,e,x,z,by rw [hQ]⟩

/-- Every positive whole-clock actual return of free width seven belongs
to the declared domain. Middle coefficients remain arbitrary subject only
to the displayed checked bounds, head/tail laws and alternating charge. -/
theorem returning_width_seven_root (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hW : (R 0).length=7) :
    ∃ b c d e x, R 0=[0,b,c,d,e,x,4] ∧ rootFilter b c d e x := by
  obtain ⟨a,b,c,d,e,x,z,hroot⟩ := list_length_seven (R 0) hW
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
  have hsecond := EightBulkOpeningSecondNine.opening_root_second_not_nines
    R opening (by omega)
  rw [hroot] at hsecond
  change b≠9 ∧ b≠18 at hsecond
  have h0 := h 0 (by omega)
  have hb : b<19 := by
    have hh := h0.1 b (by simp [hroot])
    omega
  have hc : c<19 := by
    have hh := h0.1 c (by simp [hroot])
    omega
  have hd : d<19 := by
    have hh := h0.1 d (by simp [hroot])
    omega
  have hz := (returning_right_cap_root_terminal_four k R hk h
    [0,b,c,d,e,x] z hroot).1
  subst z
  have hx := returning_right_cap_root_penultimate_options k R hk h
    [0,b,c,d,e] x 4 hroot
  have he := returning_right_cap_root_third_options k R hk h
    [0,b,c,d] e x hroot
  have charge := returning_right_cap_root_charge k R hk h
  have hp : paritySign 7=(-1:Int) := by decide
  rw [hW,hp,hroot] at charge
  have hmod : (-(b:Int)+(c:Int)-(d:Int)+(e:Int)-(x:Int)+4)%11=1 := by
    simp only [alternatingSum] at charge
    omega
  have h114 : e=1 → x=1 → d∈[0,4,5,13,14] := by
    intro he1 hx1
    subst e
    subst x
    exact Root114Gate.returning_eight_root_options k R hk h [0,b,c] d hroot
  exact ⟨b,c,d,e,x,hroot,hb,hc,hd,hsecond.1,hsecond.2,he,hx,hmod,h114⟩

#print axioms returning_width_seven_root
end NeutralNineCap.EightBulkWidthSevenDomain
