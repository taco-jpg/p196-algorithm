import P196.V3ProtectedFront.Advance

/-! Actual finite ordinary trajectories reach the boundary of the
protected four-cell window. Contact at first-defect coordinate39 or40
does not assert cap loss, clock loss, or orbit termination.
Every inlet is computed from the complete current ordinary source. -/
namespace V3ProtectedFront.Horizon
open Agent120.Neutral (orbit orbit_succ)
open V3ProtectedFront.Observation
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def WindowContact (N : Nat) : Prop :=
  ∃ q : Nat,∃ s : State,∃ p : Nat,∃ z : State,∃ delta : Int,∃ p' : Nat,
    0<N ∧ View N q s ∧ Certified s p ∧
    step s (actualPort N q s)=some (z,delta) ∧ Certified z p' ∧
    (p' : Int)-(p : Int)=22*delta+5 ∧
    (position q s : Int)+delta<41

/-- Contact retains the final certified potential and initial balance. -/
def ContactFrom (N0 q0 : Nat) (s0 : State) (p0 t : Nat) : Prop :=
  ∃ q : Nat,∃ s : State,∃ p : Nat,∃ z : State,∃ delta : Int,∃ p' : Nat,
    0<orbit 10 N0 t ∧ View (orbit 10 N0 t) q s ∧ Certified s p ∧
    step s (actualPort (orbit 10 N0 t) q s)=some (z,delta) ∧ Certified z p' ∧
    (p' : Int)-(p : Int)=22*delta+5 ∧
    (position q s : Int)+delta<41 ∧
    (p' : Int)-(p0 : Int)=
      22*((position q s : Int)+delta-(position q0 s0 : Int))+5*((t+1 : Nat) : Int)

theorem contact_from_is_contact (N0 q0 : Nat) (s0 : State) (p0 t : Nat)
    (hc : ContactFrom N0 q0 s0 p0 t) : WindowContact (orbit 10 N0 t) := by
  obtain ⟨q,s,p,z,delta,p',hN,hv,hcert,hs,hnext,hdrift,hcross,hbalance⟩ := hc
  exact ⟨q,s,p,z,delta,p',hN,hv,hcert,hs,hnext,hdrift,hcross⟩

theorem contact_from_lower (N0 q0 : Nat) (s0 : State) (p0 t : Nat)
    (hc : ContactFrom N0 q0 s0 p0 t) :
    22*((position q0 s0 : Int)-40)-(p0 : Int)≤5*((t+1 : Nat) : Int) := by
  obtain ⟨q,s,p,z,delta,p',hN,hv,hcert,hs,hnext,hdrift,hcross,hbalance⟩ := hc
  omega

/-- A physical finite endpoint with its phase and exact potential balance. -/
def Reached (N0 q0 : Nat) (s0 : State) (p0 T : Nat) : Prop :=
  ∃ q : Nat,∃ s : State,∃ p : Nat,
    View (orbit 10 N0 T) q s ∧ Certified s p ∧
    s.phase=P8UniversalPump.phaseIter s0.phase T ∧
    (p : Int)-(p0 : Int)=
      22*((position q s : Int)-(position q0 s0 : Int))+5*(T : Int)

/-- Construct the actual finite observedPrefix until contact. Its lower contact
bound counts the target time, including the physical contact edge. -/
theorem contact_or_reached (N0 q0 : Nat) (s0 : State) (p0 T : Nat)
    (hN0 : 0<N0) (hv0 : View N0 q0 s0) (hc0 : Certified s0 p0) :
    (∃ t<T,ContactFrom N0 q0 s0 p0 t) ∨ Reached N0 q0 s0 p0 T := by
  induction T with
  | zero =>
    exact Or.inr ⟨q0,s0,p0,hv0,hc0,rfl,by simp⟩
  | succ T ih =>
    rcases ih with hcontact | hreach
    · obtain ⟨t,ht,hc⟩ := hcontact
      exact Or.inl ⟨t,by omega,hc⟩
    · obtain ⟨q,s,p,hv,hc,hphase,hbalance⟩ := hreach
      have hN : 0<orbit 10 N0 T :=
        MultiCounterJunction.NoGo.orbit_pos 10 N0 hN0 T
      have hh := actualPort_le (orbit 10 N0 T) q s hN
      obtain ⟨z,delta,p',hs,hc',hbound,hedge⟩ :=
        step_certified s p (actualPort (orbit 10 N0 T) q s) hc hh
      by_cases hp : (41 : Int)≤(position q s : Int)+delta
      · obtain ⟨q',hv',hposition⟩ := Advance.physical_step
          (orbit 10 N0 T) q s z delta hN hv hs hp
        have hvnext : View (orbit 10 N0 (T+1)) q' z := by
          simpa only [orbit_succ] using hv'
        obtain ⟨i,hi,hindex,hstate,hdelta,ha,hb⟩ :=
          step_shape s z (actualPort (orbit 10 N0 T) q s) delta hs
        have hpnext : z.phase=P8UniversalPump.nextPhase s.phase := by rw [hstate]
        have hphasenext : z.phase=P8UniversalPump.phaseIter s0.phase (T+1) := by
          calc
            z.phase=P8UniversalPump.nextPhase s.phase := hpnext
            _=P8UniversalPump.nextPhase (P8UniversalPump.phaseIter s0.phase T) :=
              congrArg P8UniversalPump.nextPhase hphase
            _=P8UniversalPump.phaseIter s0.phase (T+1) := rfl
        apply Or.inr
        refine ⟨q',z,p',hvnext,hc',hphasenext,?_⟩
        omega
      · apply Or.inl
        refine ⟨T,by omega,?_⟩
        refine ⟨q,s,p,z,delta,p',hN,hv,hc,hs,hc',hedge,by omega,?_⟩
        omega

/-- The finite fuel is22*(initialPosition-41)+51-initialPotential. -/
theorem contact_before_fuel_exhaustion (N0 q0 : Nat) (s0 : State) (p0 T : Nat)
    (hN0 : 0<N0) (hv0 : View N0 q0 s0) (hc0 : Certified s0 p0)
    (hexcess : 22*((position q0 s0 : Int)-41)+51-(p0 : Int)<5*(T : Int)) :
    ∃ t<T,ContactFrom N0 q0 s0 p0 t := by
  rcases contact_or_reached N0 q0 s0 p0 T hN0 hv0 hc0 with hc | hr
  · exact hc
  · obtain ⟨q,s,p,hv,hp,hphase,hbalance⟩ := hr
    have hbound := certified_potential_le s p hp
    have hposition := position_lower q s
    omega

/-- Before contact is possible, the actual finite endpoint exists. -/
theorem reached_before_contact_possible (N0 q0 : Nat) (s0 : State) (p0 T : Nat)
    (hN0 : 0<N0) (hv0 : View N0 q0 s0) (hc0 : Certified s0 p0)
    (hearly : 5*(T : Int)<22*((position q0 s0 : Int)-40)-(p0 : Int)) :
    Reached N0 q0 s0 p0 T := by
  rcases contact_or_reached N0 q0 s0 p0 T hN0 hv0 hc0 with hc | hr
  · obtain ⟨t,ht,hc⟩ := hc
    have hlower := contact_from_lower N0 q0 s0 p0 t hc
    omega
  · exact hr

theorem original_tracked_contact_window (neutral a inner : Nat) (c : Fin 2) :
    ∃ t<88*(a+1)+81,
      ContactFrom (SourceCapture.originalValue neutral (a+1) inner c)
        (a+1) (initialState c) 23 t := by
  obtain ⟨hv,hc,hposition,hN⟩ := original_source_view neutral a inner c
  exact contact_before_fuel_exhaustion
    (SourceCapture.originalValue neutral (a+1) inner c)
    (a+1) (initialState c) 23 (88*(a+1)+81) hN hv hc (by omega)

theorem original_contact_window (neutral a inner : Nat) (c : Fin 2) :
    ∃ t<88*(a+1)+81,
      WindowContact (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t) ∧
      88*(a+1)+75≤t+1 := by
  obtain ⟨t,ht,hc⟩ := original_tracked_contact_window neutral a inner c
  have hlower := contact_from_lower _ _ _ _ _ hc
  have hposition := (original_source_view neutral a inner c).2.2.1
  exact ⟨t,ht,contact_from_is_contact _ _ _ _ _ hc,by omega⟩

/-- Outer reserve at least2 supplies the complete actual endpoint at
ordinary time240, without an extra capture or clock assumption. -/
theorem original_reached_240 (neutral a inner : Nat) (c : Fin 2) (ha : 1≤a) :
    Reached (SourceCapture.originalValue neutral (a+1) inner c)
      (a+1) (initialState c) 23 240 := by
  obtain ⟨hv,hc,hposition,hN⟩ := original_source_view neutral a inner c
  exact reached_before_contact_possible _ _ _ _ _ hN hv hc (by omega)

theorem original_prefix_through_240 (neutral a inner : Nat) (c : Fin 2)
    (ha : 1≤a) :
    ∀ t≤240,Reached (SourceCapture.originalValue neutral (a+1) inner c)
      (a+1) (initialState c) 23 t := by
  obtain ⟨hv,hc,hposition,hN⟩ := original_source_view neutral a inner c
  intro t ht
  exact reached_before_contact_possible _ _ _ _ _ hN hv hc (by omega)

/-- Actual first-defect position at ordinary time240: inward54 or55.
Neutral and inner reserves remain arbitrary. -/
theorem original_front_240 (neutral a inner : Nat) (c : Fin 2) (ha : 1≤a) :
    ∃ q : Nat,∃ s : State,∃ p : Nat,
      View (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) 240) q s ∧
      Certified s p ∧ s.phase=SourceCapture.phase5 ∧
      (position q s+55=58+20*(a+1) ∨ position q s+54=58+20*(a+1)) := by
  obtain ⟨q,s,p,hv,hc,hphase,hbalance⟩ :=
    original_reached_240 neutral a inner c ha
  have hbound := certified_potential_le s p hc
  have hposition := (original_source_view neutral a inner c).2.2.1
  have hphase' : s.phase=SourceCapture.phase5 := by
    calc
      s.phase=P8UniversalPump.phaseIter (initialState c).phase 240 := hphase
      _=(initialState c).phase :=
        P8UniversalPump.phaseIter_period (initialState c).phase 240 (by decide)
      _=SourceCapture.phase5 := rfl
  exact ⟨q,s,p,hv,hc,hphase',by omega⟩

/-- Complete actual pairword with its first off-bulk coefficient after
the39-cell cap at the displayed absolute position. -/
def BoundaryFrame (N x : Nat) : Prop :=
  ∃ phase : Fin 8,∃ r : Nat,∃ value neighbor : Nat,∃ E : List Nat,
    x=39+r ∧ r<2 ∧ value≠bulk phase r ∧
    Window.sourceWord N=P8SharpShield.frame
      (P8UniversalPump.cap phase++(P8UniversalPump.tile phase).take r++[value,neighbor]) E

theorem window_contact_actual (N : Nat) (hc : WindowContact N) :
    ∃ x : Nat,(x=39 ∨ x=40) ∧ BoundaryFrame (Agent120.Neutral.step 10 N) x := by
  obtain ⟨q,s,p,z,delta,p',hN,hv,hcert,hs,hnext,hdrift,hcross⟩ := hc
  obtain ⟨r,E,hr,hres,hphase,hframe,hposition⟩ :=
    Advance.physical_contact N q s z delta hN hv hs hcross
  have hneq := (certified_bounds z p' hnext).2.2.2.2
  have hneq' : z.value≠bulk (P8UniversalPump.nextPhase s.phase) r := by
    simpa only [hres,hphase] using hneq
  refine ⟨39+r,by omega,?_⟩
  exact ⟨P8UniversalPump.nextPhase s.phase,r,z.value,z.neighbor,E,
    rfl,hr,hneq',hframe⟩

theorem original_actual_contact_window (neutral a inner : Nat) (c : Fin 2) :
    ∃ t x : Nat,
      88*(a+1)+75≤t+1 ∧ t+1≤88*(a+1)+81 ∧
      (x=39 ∨ x=40) ∧
      BoundaryFrame
        (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) (t+1)) x := by
  obtain ⟨t,ht,hcontact,hlower⟩ := original_contact_window neutral a inner c
  obtain ⟨x,hx,hframe⟩ := window_contact_actual _ hcontact
  refine ⟨t,x,hlower,by omega,hx,?_⟩
  simpa only [orbit_succ] using hframe

#print axioms contact_from_is_contact
#print axioms contact_from_lower
#print axioms contact_or_reached
#print axioms contact_before_fuel_exhaustion
#print axioms reached_before_contact_possible
#print axioms original_tracked_contact_window
#print axioms original_contact_window
#print axioms original_reached_240
#print axioms original_prefix_through_240
#print axioms original_front_240
#print axioms window_contact_actual
#print axioms original_actual_contact_window
end V3ProtectedFront.Horizon
