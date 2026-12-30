import P196.W20ScalarT240.Terminal0OneThirteenIncomingActual
import P196.W20ScalarT240.Terminal2ElevenNineActual

namespace W20ScalarT240.Terminal0OneThirteenNine
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def CoupledPort (v a p b c w t : Nat) : Prop :=
  (v=9 ∧ a=1 ∧ p=9 ∧ b=0 ∧ c=1 ∧ w=3 ∧ t=6) ∨
  (v=10 ∧ a=0 ∧ p=0 ∧ c=1 ∧ w=5 ∧ t=8) ∨
  (v=12 ∧ a=0 ∧ p=4 ∧ c=0 ∧ w=12 ∧ t=6) ∨
  (v=12 ∧ a=1 ∧ p=5 ∧ c=0 ∧ w=14 ∧ t=8)

theorem coupled_ports (v a p b c w t : Nat)
    (incoming : Terminal0OneThirteenIncoming.IncomingPort v a p)
    (late : Terminal2ElevenNine.RefinedPort p b c w t) :
    CoupledPort v a p b c w t := by
  rcases incoming with hi | hi | hi | hi <;>
    rcases late with hl | hl | hl | hl <;>
    unfold CoupledPort <;> omega

/-- Both full profiles use the same actual2/3/4 witnesses.
The incoming history, the original five early witnesses, and every
compatible free inlet remain present. -/
structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base z p : Nat)
    (e a b c d r s t E A B C D : Fin 2) : Prop where
  prior : Terminal0OneThirteenIncoming.IncomingProfile
    width rows base z p e a b c d r s t E A B C D
  late : Terminal2ElevenNine.RefinedProfile width rows base p r s t B C D
  selected : CoupledPort (Terminal0OneThirteenIncoming.v1 z E.val) A.val
    p B.val C.val
    (Terminal2ElevenPorts.w4 (Terminal2ElevenPorts.v3 p B.val) C.val)
    (Terminal2ElevenPorts.t5
      (Terminal2ElevenPorts.w4 (Terminal2ElevenPorts.v3 p B.val) C.val) D.val)

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z p : Nat) (e a b c d r s t E A B C D : Fin 2)
    (prior : Terminal0OneThirteenIncoming.IncomingProfile
      width rows base z p e a b c d r s t E A B C D) :
    IncomingProfile width rows base z p e a b c d r s t E A B C D := by
  have zero : p=9 → B.val=0 := by
    intro eq
    subst p
    exact Terminal2ElevenNine.profile_nine_cut_zero
      width rows hc base hb r s t B C D prior.future
  have late : Terminal2ElevenNine.RefinedProfile
      width rows base p r s t B C D :=
    ⟨prior.future,zero,
      Terminal2ElevenNine.refined_port _ _ _ _ _ prior.future.selected zero⟩
  exact ⟨prior,late,
    coupled_ports _ _ _ _ _ _ _ prior.incoming_selected late.selected⟩

theorem caps_base_one_thirteen_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD base []).take 4=[17,3,1,13]) :
    ∃ e a b c d : Fin 2, ∃ z p : Nat, ∃ r s t E A B C D : Fin 2,
      IncomingProfile width rows base z p e a b c d r s t E A B C D := by
  obtain ⟨e,a,b,c,d,z,p,r,s,t,E,A,B,C,D,prior⟩ :=
    Terminal0OneThirteenIncoming.caps_base_one_thirteen_incoming_profile
      width rows hc base hb entry
  exact ⟨e,a,b,c,d,z,p,r,s,t,E,A,B,C,D,
    profile_refined width rows hc base hb z p e a b c d r s t E A B C D prior⟩

/-- The complete original73/next1/n13 profile remains the first field.
The added refined incoming profile reuses its exact j0..j4 witnesses. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal0OneThirteenIncoming.ActualProfile
    width rows base w a b c d e f g j0 j1 j2 j3 j4
  incoming : ∃ z p : Nat, ∃ r s t E A B C D : Fin 2,
    IncomingProfile width rows ((base+80)%240) z p
      j0 j1 j2 j3 j4 r s t E A B C D

theorem caps_phase73_eleven_next_one_thirteen_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1)
    (nextThirteen : (rows.getD ((base+80)%240) []).getD 3 0=13) :
    ∃ w : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,prior⟩ :=
    Terminal0OneThirteenIncoming.caps_phase73_eleven_next_one_thirteen_incoming_profile
      width rows hc base hb entry nextOne nextThirteen
  obtain ⟨z,p,r,s,t,E,A,B,C,D,old⟩ := prior.incoming
  have incoming := profile_refined width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb)
    z p j0 j1 j2 j3 j4 r s t E A B C D old
  exact ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,
    ⟨prior,⟨z,p,r,s,t,E,A,B,C,D,incoming⟩⟩⟩

#print axioms coupled_ports
#print axioms profile_refined
#print axioms caps_base_one_thirteen_nine_profile
#print axioms caps_phase73_eleven_next_one_thirteen_nine_profile
end W20ScalarT240.Terminal0OneThirteenNine
