import P196.Periodic.Centres.CentreEndpointDensity.UpperClock
import P196.Periodic.Centres.CentreEndpointDensity.UpperActual

/-! Strict quarter-density obstruction for actual endpoint cycles whose
central decimal digit alternates between 3 and 6. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints
open UpperCore UpperPhysical UpperActual

/-- Equality in the ordinary lower-growth bound cannot occur for a literal
3/6 endpoint cycle, at any endpoint width or temporal repetition count. -/
theorem quarter36_impossible (K p : Nat) (s : Nat → State)
    (hK : 1≤K) (hc : Cycle K p s)
    (hd : (s 0).digit=3 ∨ (s 0).digit=6)
    (hsat : p=4*growth K p s p) : False := by
  obtain ⟨_,k,_,hclock⟩ := quarter_shifted_clock K p s hK hc hsat
  obtain ⟨d,hd,hph⟩ := cycle36_phase_pairs K p s hc hd k
  let sr := fun i => phase p s (k+i)
  have hcr : Cycle K p sr := rotate_cycle K p s k hc
  let r := growth K p s p
  have hp : 4*r=p := hsat.symm
  have hr : 0<r := by have := hc.1; omega
  let x := fun i t => endpointColumn K (phase p sr t) i
  let a := cycleCut K p sr
  have htime (t : Nat) : gain K (phase p sr t) = if t%4=3 then 1 else 0 := by
    rw [rotated_phase p s k t]
    exact hclock t
  have hcut (t : Nat) : a (K+1) t =
      ⟨middleCarry (phase p s (k+t)).digit,middleCarry (phase p s (k+t)).digit,
        digitNext (phase p s (k+t)).digit⟩ := by
    change cycleCut K p sr (K+1) t = _
    rw [cycle_center_cut K p sr hK hcr t,rotated_phase p s k t]
  have hpairs :
      (∀ j, a (K+1) (2*j)=⟨0,0,6⟩ ∧ a (K+1) (2*j+1)=⟨1,1,3⟩) ∨
      (∀ j, a (K+1) (2*j)=⟨1,1,3⟩ ∧ a (K+1) (2*j+1)=⟨0,0,6⟩) := by
    rcases hd with rfl | rfl
    · left
      intro j
      have hh := hph j
      have he : (phase p s (k+2*j)).digit=3 := by omega
      have ho' : (phase p s (k+2*j+1)).digit=6 := by omega
      have ho : (phase p s (k+(2*j+1))).digit=6 := by
        simpa only [Nat.add_assoc] using ho'
      constructor
      · rw [hcut,he]; rfl
      · rw [hcut,ho]; rfl
    · right
      intro j
      have hh := hph j
      have he : (phase p s (k+2*j)).digit=6 := by omega
      have ho' : (phase p s (k+2*j+1)).digit=3 := by omega
      have ho : (phase p s (k+(2*j+1))).digit=3 := by
        simpa only [Nat.add_assoc] using ho'
      constructor
      · rw [hcut,he]; rfl
      · rw [hcut,ho]; rfl
  apply uniform_two_cycle_exclusion r (K+1) x a hr
  · intro i hi
    change endpointColumn K (phase p sr (4*r)) i = endpointColumn K (phase p sr 0) i
    rw [hp]
    simpa only [Nat.zero_add] using cycle_column_period K p sr i 0
  · intro i hi t ht
    exact cycle_column_bounded K p sr hK hcr i t (by omega)
  · intro i hi t ht
    exact cycle_cut_valid K p sr hK hcr i t hi
  · intro i hi t ht
    have hh := cycle_cut_step K p sr hK hcr i t (by omega)
    rw [htime t] at hh
    exact hh
  · have hh (t : Nat) : (a 0 t).high=if t%4=3 then 1 else 0 := by
      have hh := cycle_cut_root K p sr hK hcr t
      rw [htime t] at hh
      exact congrArg Label.high hh
    change (a 0 0).high+2*(a 0 1).high+4*(a 0 2).high+8*(a 0 3).high=8
    rw [hh 0,hh 1,hh 2,hh 3]
    rfl
  · rcases hpairs with hpair | hpair
    · left
      intro j hj
      exact blockAt_pairs (a (K+1)) ⟨0,0,6⟩ ⟨1,1,3⟩ hpair j
    · right
      intro j hj
      exact blockAt_pairs (a (K+1)) ⟨1,1,3⟩ ⟨0,0,6⟩ hpair j

theorem cycle36_strict_upper_density (K p : Nat) (s : Nat → State)
    (hK : 1≤K) (hc : Cycle K p s)
    (hd : (s 0).digit=3 ∨ (s 0).digit=6) : p<4*growth K p s p := by
  have hb := (cycle_width_budget K p s hK hc).2
  by_cases hh : p<4*growth K p s p
  · exact hh
  · exact False.elim (quarter36_impossible K p s hK hc hd (by omega))

theorem cycle36_integral_upper_density (K p : Nat) (s : Nat → State)
    (hK : 1≤K) (hc : Cycle K p s)
    (hd : (s 0).digit=3 ∨ (s 0).digit=6) : p+2≤4*growth K p s p := by
  have hh := cycle36_strict_upper_density K p s hK hc hd
  have he := cycle36_period_even K p s hc hd
  omega

end CentreEndpointDensity
