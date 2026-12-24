import P196.Periodic.Centres.CentreEndpoints.Modular

/-! Public canonical width, physical clock and finite-graph adapters. -/
namespace PaperCentreEndpoints
open DecimalDigits DecimalQuantitativeMass Lychrel196

theorem number_formula (K : Nat) (s : State) (k : Nat) :
    number K s k=s.high*10^(K+k)+s.digit*((10^k-1)/9)*10^K+s.low := by
  rw [number,runValue_repunit,Nat.pow_add,Nat.mul_add]
  ac_rfl

/-- Graph gain is the actual terminal carry, derived from canonical output width. -/
theorem enabled_actual_clock (K : Nat) (s : State) (k : Nat)
    (hK : 1≤K) (hs : Valid K s) (he : Enabled K s) :
    carry (columnSum (word K s k) (width K k)) (width K k)=gain K s := by
  have hsrc:=word_canonical K s k hK hs
  have ht:=word_canonical K (next K s) (k+gain K s) hK (next_valid K s hK hs he)
  rw [←enabled_step K s k hK hs he] at ht
  have hw:=(PaperSaturatedReturn.successor_digits _ _ _ _ _ hsrc ht).1
  change K+(k+gain K s)+K=K+k+K+carry (columnSum (word K s k) (width K k)) (width K k) at hw
  omega

theorem actual_edge_iff (K : Nat) (s t : State) (k j : Nat)
    (hK : 1≤K) (hk : 2≤k) (hs : Valid K s) (ht : Valid K t) :
    step (number K s k)=number K t j ↔ Edge K s t ∧ j=k+gain K s := by
  rw [actual_transition_iff K s t k j hK hk hs ht]
  constructor
  · rintro ⟨he,ht',hj⟩
    exact ⟨⟨hs,he,ht'⟩,hj⟩
  · rintro ⟨⟨_,he,ht'⟩,hj⟩
    exact ⟨he,ht',hj⟩

theorem graph_stays_in_exact_state_space (K : Nat) (s t : State)
    (hK : 1≤K) (he : Edge K s t) : s∈states K ∧ t∈states K := by
  refine ⟨(mem_states K hK s).mpr he.1,?_⟩
  apply (mem_states K hK t).mpr
  rw [he.2.2]
  exact next_valid K s hK he.1 he.2.1

theorem actual_cycle_canonical (K p : Nat) (s : Nat→State) (k t : Nat)
    (hK : 1≤K) (hc : Cycle K p s) :
    Canonical (orbit (number K (s 0) k) t)
      (word K (phase p s t) (k+growth K p s t)) (width K (k+growth K p s t)) := by
  rw [cycle_actual_orbit K p s k t hK hc]
  exact word_canonical K _ _ hK (cycle_phase_valid K p s hc t)

theorem actual_cycle_width (K p : Nat) (s : Nat→State) (k t : Nat)
    (hK : 1≤K) (hc : Cycle K p s) :
    decimalLength (orbit (number K (s 0) k) t)=width K k+growth K p s t := by
  have h:=decimalLength_of_canonical _ _ _ (actual_cycle_canonical K p s k t hK hc)
  rw [h]
  unfold width
  omega

theorem actual_cycle_clock (K p : Nat) (s : Nat→State) (k t : Nat)
    (hK : 1≤K) (hc : Cycle K p s) :
    carry (columnSum (word K (phase p s t) (k+growth K p s t))
      (width K (k+growth K p s t))) (width K (k+growth K p s t))=gain K (phase p s t) := by
  have he:=cycle_edge K p s hc t
  exact enabled_actual_clock K _ _ hK he.1 he.2.1

theorem growing_cycle_width_unbounded (K p : Nat) (s : Nat→State) (k : Nat)
    (hK : 1≤K) (hc : Cycle K p s) (hG : 0<growth K p s p) :
    ∀H,∃t,H<decimalLength (orbit (number K (s 0) k) t) := by
  intro H
  refine ⟨(H+1)*p,?_⟩
  rw [actual_cycle_width K p s k ((H+1)*p) hK hc,growth_laps]
  have hh:=Nat.mul_le_mul_left (H+1) hG
  simp only [Nat.mul_one] at hh
  omega

end PaperCentreEndpoints
