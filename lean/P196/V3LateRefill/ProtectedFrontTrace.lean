import P196.V3LateRefill.ProtectedFrontCertificate

/-! Finite path accounting for the attained protected rec0 front.
The physical capture and clock obligations are supplied separately.
The statements retain a contact alternative and assert no infinite
ordinary trajectory in the protected class. -/
namespace V3LateRefill.ProtectedFrontTrace
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Every listed edge is the actual two-inlet transition, with its
signed displacement tied to the displayed positions. -/
def Follows (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (t : Nat) : Prop :=
  inlets t≤1 ∧
    step (states t) (inlets t)=
      some (states (t+1),positions (t+1)-positions t)

/-- The exact potential identity over a finite prefix. No extension of
the path beyond the requested horizon is used. -/
theorem finite_path_identity (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (p0 T : Nat)
    (h0 : Certified (states 0) p0)
    (hsteps : ∀ t<T,Follows states positions inlets t) :
    ∃ pT : Nat,Certified (states T) pT ∧
      (pT : Int)-(p0 : Int)=
        22*(positions T-positions 0)+5*(T : Int) := by
  induction T with
  | zero =>
    refine ⟨p0,h0,?_⟩
    simp
  | succ T ih =>
    obtain ⟨p,hp,hbalance⟩ := ih (by
      intro t ht
      exact hsteps t (by omega))
    have hnow := hsteps T (by omega)
    obtain ⟨s',delta,p',hs',hp',hbound,hedge⟩ :=
      step_certified (states T) p (inlets T) hp hnow.1
    have he : (s',delta)=
        (states (T+1),positions (T+1)-positions T) :=
      Option.some.inj (hs'.symm.trans hnow.2)
    have hstate : s'=states (T+1) := congrArg Prod.fst he
    have hdelta : delta=positions (T+1)-positions T := congrArg Prod.snd he
    rw [hstate] at hp'
    rw [hdelta] at hedge
    refine ⟨p',hp',?_⟩
    omega

/-- Bounded certified potentials give an exact two-sided displacement
window relative to the supplied initial potential. -/
theorem finite_path_bounds (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (p0 T : Nat)
    (h0 : Certified (states 0) p0)
    (hsteps : ∀ t<T,Follows states positions inlets t) :
    -(p0 : Int)≤22*(positions T-positions 0)+5*(T : Int) ∧
      22*(positions T-positions 0)+5*(T : Int)≤51-(p0 : Int) := by
  obtain ⟨pT,hpT,hbalance⟩ :=
    finite_path_identity states positions inlets p0 T h0 hsteps
  have hbound := certified_potential_le (states T) pT hpT
  omega

/-- A path with potential18 has this window. In the V3 source this is
the raw phase4 frame: its first alignment edge is not an ordinary
reverse-and-add time step. Ordinary capture uses potential23 below. -/
theorem potential18_bounds (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (T : Nat)
    (h0 : Certified (states 0) 18)
    (hsteps : ∀ t<T,Follows states positions inlets t) :
    -18≤22*(positions T-positions 0)+5*(T : Int) ∧
      22*(positions T-positions 0)+5*(T : Int)≤33 := by
  simpa using finite_path_bounds states positions inlets 18 T h0 hsteps

/-- The captured ordinary phase5 source uses potential23. -/
theorem potential23_bounds (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (T : Nat)
    (h0 : Certified (states 0) 23)
    (hsteps : ∀ t<T,Follows states positions inlets t) :
    -23≤22*(positions T-positions 0)+5*(T : Int) ∧
      22*(positions T-positions 0)+5*(T : Int)≤28 := by
  simpa using finite_path_bounds states positions inlets 23 T h0 hsteps

/-- A captured return with signed gain has this necessary budget. -/
theorem return_gain_budget (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (p0 T : Nat) (gain : Int)
    (h0 : Certified (states 0) p0)
    (hsteps : ∀ t<T,Follows states positions inlets t)
    (hreturn : positions T=positions 0+gain) :
    22*gain+5*(T : Int)≤51-(p0 : Int) := by
  have h := (finite_path_bounds states positions inlets p0 T h0 hsteps).2
  omega

/-- A nondecreasing front return consumes the entire positive time
budget. Every transition and the terminal position remain explicit. -/
theorem nondecreasing_horizon (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (p0 T : Nat)
    (h0 : Certified (states 0) p0)
    (hsteps : ∀ t<T,Follows states positions inlets t)
    (hreturn : positions 0≤positions T) :
    5*(T : Int)≤51-(p0 : Int) := by
  have h := (finite_path_bounds states positions inlets p0 T h0 hsteps).2
  omega

theorem no_nondecreasing_return (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (p0 T : Nat)
    (h0 : Certified (states 0) p0)
    (hsteps : ∀ t<T,Follows states positions inlets t)
    (hexcess : 51-(p0 : Int)<5*(T : Int)) :
    ¬positions 0≤positions T := by
  intro hreturn
  have h := nondecreasing_horizon states positions inlets p0 T h0 hsteps hreturn
  omega

/-- At the captured ordinary source, a nondecreasing return can use at
most five transitions while remaining in this certified front class. -/
theorem potential23_nondecreasing_time (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (T : Nat)
    (h0 : Certified (states 0) 23)
    (hsteps : ∀ t<T,Follows states positions inlets t)
    (hreturn : positions 0≤positions T) : T≤5 := by
  have h := nondecreasing_horizon states positions inlets 23 T h0 hsteps hreturn
  omega

/-- Three twenty-coefficient tiles at time240 would contribute2520,
exceeding the potential23 budget28. This rejects only a complete
captured trace with the stated positional return. -/
theorem no_240_three_tile_return (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat)
    (h0 : Certified (states 0) 23)
    (hsteps : ∀ t<240,Follows states positions inlets t) :
    positions 240≠positions 0+60 := by
  intro hreturn
  have h := return_gain_budget states positions inlets 23 240 60 h0 hsteps hreturn
  omega

/-- Either a physical capture/contact condition fails during the
finite interval, or every one of its actual transitions obeys the
certified displacement bound. The caller supplies the physical link. -/
theorem contact_or_bounds (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (contact : Nat → Prop) (p0 T : Nat)
    (h0 : Certified (states 0) p0)
    (hlink : ∀ t<T,¬contact t → Follows states positions inlets t) :
    (∃ t<T,contact t) ∨
      (-(p0 : Int)≤22*(positions T-positions 0)+5*(T : Int) ∧
        22*(positions T-positions 0)+5*(T : Int)≤51-(p0 : Int)) := by
  classical
  by_cases hc : ∃ t<T,contact t
  · exact Or.inl hc
  · apply Or.inr
    apply finite_path_bounds states positions inlets p0 T h0
    intro t ht
    exact hlink t ht (fun h => hc ⟨t,ht,h⟩)

/-- A lower position boundary converts the same finite statement into
a horizon budget, while preserving the possibility of contact. -/
theorem contact_or_horizon (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (contact : Nat → Prop) (p0 T : Nat) (boundary : Int)
    (h0 : Certified (states 0) p0)
    (hlink : ∀ t<T,¬contact t → Follows states positions inlets t)
    (hposition : boundary≤positions T) :
    (∃ t<T,contact t) ∨
      5*(T : Int)≤22*(positions 0-boundary)+51-(p0 : Int) := by
  rcases contact_or_bounds states positions inlets contact p0 T h0 hlink with hc | hb
  · exact Or.inl hc
  · apply Or.inr
    omega

/-- Exceeding the finite budget forces a contact event within that
same interval. No all-time protection premise is silently introduced. -/
theorem contact_before_excess (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (contact : Nat → Prop) (p0 T : Nat) (boundary : Int)
    (h0 : Certified (states 0) p0)
    (hlink : ∀ t<T,¬contact t → Follows states positions inlets t)
    (hposition : boundary≤positions T)
    (hexcess : 22*(positions 0-boundary)+51-(p0 : Int)<5*(T : Int)) :
    ∃ t<T,contact t := by
  rcases contact_or_horizon states positions inlets contact p0 T boundary h0 hlink hposition
    with hc | hb
  · exact hc
  · omega

/-- Natural physical positions give boundary0 at the terminal row
without any assumption about earlier capture or a positive cap margin. -/
theorem contact_or_nat_horizon (states : Nat → State) (positions : Nat → Nat)
    (inlets : Nat → Nat) (contact : Nat → Prop) (p0 T : Nat)
    (h0 : Certified (states 0) p0)
    (hlink : ∀ t<T,¬contact t →
      Follows states (fun u => (positions u : Int)) inlets t) :
    (∃ t<T,contact t) ∨
      5*(T : Int)≤22*(positions 0 : Int)+51-(p0 : Int) := by
  have h := contact_or_horizon states (fun u => (positions u : Int))
    inlets contact p0 T 0 h0 hlink (by
      change (0 : Int)≤(positions T : Int)
      omega)
  simpa only [Int.sub_zero] using h

/-- For a positive boundary, terminal protection must also be supplied.
Accordingly contact here includes the terminal row, at timeT. -/
theorem terminal_contact_or_horizon
    (states : Nat → State) (positions : Nat → Int)
    (inlets : Nat → Nat) (contact : Nat → Prop) (p0 T : Nat) (boundary : Int)
    (h0 : Certified (states 0) p0)
    (hlink : ∀ t<T,¬contact t → Follows states positions inlets t)
    (hprotected : ∀ t≤T,¬contact t → boundary≤positions t) :
    (∃ t≤T,contact t) ∨
      5*(T : Int)≤22*(positions 0-boundary)+51-(p0 : Int) := by
  classical
  by_cases hc : ∃ t≤T,contact t
  · exact Or.inl hc
  · have hposition := hprotected T (Nat.le_refl T) (fun h => hc ⟨T,Nat.le_refl T,h⟩)
    rcases contact_or_horizon states positions inlets contact p0 T boundary h0 hlink hposition
      with h | hb
    · obtain ⟨t,ht,hct⟩ := h
      exact False.elim (hc ⟨t,Nat.le_of_lt ht,hct⟩)
    · exact Or.inr hb

#print axioms finite_path_identity
#print axioms finite_path_bounds
#print axioms potential18_bounds
#print axioms potential23_bounds
#print axioms return_gain_budget
#print axioms nondecreasing_horizon
#print axioms no_nondecreasing_return
#print axioms potential23_nondecreasing_time
#print axioms no_240_three_tile_return
#print axioms contact_or_bounds
#print axioms contact_or_horizon
#print axioms contact_before_excess
#print axioms contact_or_nat_horizon
#print axioms terminal_contact_or_horizon
end V3LateRefill.ProtectedFrontTrace
