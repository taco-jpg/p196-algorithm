import P196.V3ProtectedFront.Horizon
import P196.V3LateRefill.ContactStates

/-! Exact ordinary time and actual boundary frame of the contact proved
by the finite physical induction. The cap is still present at contact. -/
namespace V3ProtectedFront.ExactContact
open Agent120.Neutral (orbit orbit_succ)
open V3ProtectedFront.Observation V3ProtectedFront.Horizon
open V3LateRefill.ProtectedFrontCertificate V3LateRefill.ContactStates
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem contact_from_time (N0 q0 : Nat) (s0 : State) (outer t : Nat)
    (hinitial : position q0 s0=58+20*outer)
    (hc : ContactFrom N0 q0 s0 23 t) : t+1=88*outer+79 := by
  obtain ⟨q,s,p,z,delta,p',hN,hv,hcert,hs,hnext,hdrift,hcross,hbalance⟩ := hc
  have hpos : position q s=41+20*q+(start s).val := by
    unfold position observedPrefix
    rw [Window.prefix_length]
    omega
  have hx : ((41+20*q+(start s).val : Nat) : Int)+delta<41 := by
    simpa only [hpos] using hcross
  have hh := actualPort_le (orbit 10 N0 t) q s hN
  obtain ⟨hq,hphase,hresidue,hpotential,hdelta,hz⟩ :=
    contact_state q p _ s z delta hcert hh hs hx
  have hpzero : p'=0 := contact_potential q p p' _ s z delta hcert hh hs hx hdrift
  have hstart : (start s).val=0 := by
    change (s.residue+18)%20=0
    omega
  have hnextpos : (position q s : Int)+delta=39 := by omega
  exact contact_time outer (t+1) (by omega)

/-- Actual protected observations at every time before exact contact. -/
theorem original_reached_before_contact (neutral a inner : Nat) (c : Fin 2)
    (T : Nat) (hT : T<88*(a+1)+79) :
    Reached (SourceCapture.originalValue neutral (a+1) inner c)
      (a+1) (initialState c) 23 T := by
  obtain ⟨hv,hcert,hposition,hN⟩ := original_source_view neutral a inner c
  rcases contact_or_reached
    (SourceCapture.originalValue neutral (a+1) inner c)
    (a+1) (initialState c) 23 T hN hv hcert with hc | hr
  · obtain ⟨t,ht,hc⟩ := hc
    have he := contact_from_time _ _ _ (a+1) t hposition hc
    omega
  · exact hr

/-- The full source/target carry witness, exact ordinary target time,
and actual pairword frame are retained together. -/
theorem original_exact_contact (neutral a inner : Nat) (c : Fin 2) :
    ∃ t : Nat,∃ E : List Nat,
      ContactFrom (SourceCapture.originalValue neutral (a+1) inner c)
        (a+1) (initialState c) 23 t ∧
      t+1=88*(a+1)+79 ∧
      Window.sourceWord
        (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) (t+1))=
        P8SharpShield.frame (P8UniversalPump.cap SourceCapture.phase4++[1,9]) E := by
  obtain ⟨t,ht,hcontact⟩ := original_tracked_contact_window neutral a inner c
  have hkeep := hcontact
  obtain ⟨q,s,p,z,delta,p',hN,hv,hcert,hs,hnext,hdrift,hcross,hbalance⟩ := hcontact
  have hpos : position q s=41+20*q+(start s).val := by
    unfold position observedPrefix
    rw [Window.prefix_length]
    omega
  have hx : ((41+20*q+(start s).val : Nat) : Int)+delta<41 := by
    simpa only [hpos] using hcross
  have hh := actualPort_le
    (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t) q s hN
  obtain ⟨hq,hphase3,hresidue,hpotential,hdelta,hz⟩ :=
    contact_state q p _ s z delta hcert hh hs hx
  have hstart : (start s).val=0 := by
    change (s.residue+18)%20=0
    omega
  have hnextpos : (position q s : Int)+delta=39 := by omega
  have hinitial := (original_source_view neutral a inner c).2.2.1
  have htime : t+1=88*(a+1)+79 :=
    contact_from_time _ _ _ (a+1) t hinitial hkeep
  obtain ⟨r,E,hr,hres,hphase,hframe,hposition⟩ :=
    Advance.physical_contact _ q s z delta hN hv hs hcross
  have hrzero : r=0 := by omega
  have hzphase : z.phase=SourceCapture.phase4 := by
    rw [hz]
    rfl
  have hnextphase : P8UniversalPump.nextPhase s.phase=SourceCapture.phase4 :=
    hphase.symm.trans hzphase
  have hframe' :
      Window.sourceWord (Agent120.Neutral.step 10
        (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t))=
        P8SharpShield.frame (P8UniversalPump.cap SourceCapture.phase4++[1,9]) E := by
    simpa only [hnextphase,hrzero,List.take_zero,List.append_nil,hz,contactState] using hframe
  refine ⟨t,E,hkeep,htime,?_⟩
  simpa only [orbit_succ] using hframe'

theorem original_exact_boundary_frame (neutral a inner : Nat) (c : Fin 2) :
    ∃ E : List Nat,
      Window.sourceWord
        (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c)
          (88*(a+1)+79))=
        P8SharpShield.frame (P8UniversalPump.cap SourceCapture.phase4++[1,9]) E := by
  obtain ⟨t,E,hcontact,ht,hframe⟩ := original_exact_contact neutral a inner c
  exact ⟨E,by simpa only [ht] using hframe⟩

/-- The actual first off-bulk coefficient is1 at absolute39, followed
by9. This is protected-window boundary contact, not cap or clock loss. -/
theorem original_exact_boundary_contact (neutral a inner : Nat) (c : Fin 2) :
    BoundaryFrame
      (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c)
        (88*(a+1)+79)) 39 := by
  obtain ⟨E,hframe⟩ := original_exact_boundary_frame neutral a inner c
  refine ⟨SourceCapture.phase4,0,1,9,E,rfl,by decide,?_,?_⟩
  · have h := (certified_bounds contactState 0 contact_certified).2.2.2.2
    simpa only [contactState] using h
  · simpa only [List.take_zero,List.append_nil] using hframe

#print axioms contact_from_time
#print axioms original_reached_before_contact
#print axioms original_exact_contact
#print axioms original_exact_boundary_frame
#print axioms original_exact_boundary_contact
end V3ProtectedFront.ExactContact
