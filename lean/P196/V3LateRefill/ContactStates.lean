import P196.V3LateRefill.ProtectedFrontCertificate
import P196.V3LateRefill.ProtectedFrontShape

/-! Exact exterior-contact classification, using only the already supplied
943-state closed certificate. This is not a new state census. -/
namespace V3LateRefill.ContactStates
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def contactState : State := ⟨⟨4,by decide⟩,0,1,9⟩

private def contactCase (s : State) (p h : Nat) : Bool :=
  match step s h with
  | none => true
  | some (z,delta) => decide (
      ((41+(start s).val : Nat) : Int)+delta<41 →
      s.phase.val=3 ∧ s.residue=2 ∧ p=39 ∧ delta = -2 ∧ z=contactState)

private def checkRow (phase : Fin 8) (r : Row) : Bool :=
  if r.residue=2 ∨ r.residue=3 then
    [0,1].all (contactCase (r.state phase) r.potential)
  else true

private theorem checked_0 :
    (rows ⟨0,by decide⟩).all (checkRow ⟨0,by decide⟩)=true := by
  decide +kernel

private theorem checked_1 :
    (rows ⟨1,by decide⟩).all (checkRow ⟨1,by decide⟩)=true := by
  decide +kernel

private theorem checked_2 :
    (rows ⟨2,by decide⟩).all (checkRow ⟨2,by decide⟩)=true := by
  decide +kernel

private theorem checked_3 :
    (rows ⟨3,by decide⟩).all (checkRow ⟨3,by decide⟩)=true := by
  decide +kernel

private theorem checked_4 :
    (rows ⟨4,by decide⟩).all (checkRow ⟨4,by decide⟩)=true := by
  decide +kernel

private theorem checked_5 :
    (rows ⟨5,by decide⟩).all (checkRow ⟨5,by decide⟩)=true := by
  decide +kernel

private theorem checked_6 :
    (rows ⟨6,by decide⟩).all (checkRow ⟨6,by decide⟩)=true := by
  decide +kernel

private theorem checked_7 :
    (rows ⟨7,by decide⟩).all (checkRow ⟨7,by decide⟩)=true := by
  decide +kernel

private theorem phase_checked (phase : Fin 8) :
    (rows phase).all (checkRow phase)=true := by
  rcases phase with ⟨p,hp⟩
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7

/-- Every certified edge leaving the protected window has this one actual
target. The omitted physical adapter must still identify its real port. -/
theorem contact_state (q p h : Nat) (s z : State) (delta : Int)
    (hc : Certified s p) (hh : h≤1)
    (hs : step s h=some (z,delta))
    (hx : ((41+20*q+(start s).val : Nat) : Int)+delta<41) :
    q=0 ∧ s.phase.val=3 ∧ s.residue=2 ∧ p=39 ∧
      delta = -2 ∧ z=contactState := by
  have hd := step_delta_bounds s z h delta hs
  have hq : q=0 := by omega
  have hsmall : (start s).val<2 := by omega
  have hrlt := (certified_bounds s p hc).1
  have hr : s.residue=2 ∨ s.residue=3 := by
    change (s.residue+18)%20<2 at hsmall
    omega
  have hrow := List.all_eq_true.mp (phase_checked s.phase)
    (⟨s.residue,s.value,s.neighbor,p⟩ : Row) hc
  simp only [checkRow,if_pos hr] at hrow
  have hhmem : h∈[0,1] := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have hport := List.all_eq_true.mp hrow h hhmem
  change contactCase s p h=true at hport
  simp only [contactCase,hs] at hport
  have hx0 : ((41+(start s).val : Nat) : Int)+delta<41 := by omega
  exact ⟨hq,of_decide_eq_true hport hx0⟩

theorem contact_certified : Certified contactState 0 := by
  decide +kernel

/-- The certificate's exact potential equation forces zero at contact. -/
theorem contact_potential (q p p' h : Nat) (s z : State) (delta : Int)
    (hc : Certified s p) (hh : h≤1)
    (hs : step s h=some (z,delta))
    (hx : ((41+20*q+(start s).val : Nat) : Int)+delta<41)
    (he : (p' : Int)-(p : Int)=22*delta+5) : p'=0 := by
  obtain ⟨_,_,_,hp,hd,_⟩ := contact_state q p h s z delta hc hh hs hx
  omega

/-- With the original source position and potential, a contact at39 with
zero potential occurs at this exact step. This is the arithmetic join;
the actual orbit and first-contact proof are supplied separately. -/
theorem contact_time (a t : Nat)
    (he : (0 : Int)-23=22*(39-(58+20*(a : Int)))+5*(t : Int)) :
    t=88*a+79 := by omega

#print axioms contact_state
#print axioms contact_certified
#print axioms contact_potential
#print axioms contact_time
end V3LateRefill.ContactStates
