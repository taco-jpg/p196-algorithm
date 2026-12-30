import P196.Boundaries.Scalar240.Suffixes.PenultFinite

namespace W20ScalarT240
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

attribute [local irreducible] penultStages penultDomain penultPrune

/-- Every complete240-edge walk survives each of the four pruning rounds.
The predecessor is (t+239)%240 and the actual closing edge is retained. -/
theorem penult_closed_domains (X : Nat → Nat)
    (hb : ∀ t, t<240 → X t≤18)
    (he : ∀ t, t<240 → penultB (t%12) (X t) (X ((t+1)%240))=true) :
    ∀ k, k≤4 → ∀ t, t<240 → X t∈penultDomain k (t%12) := by
  intro k
  induction k with
  | zero =>
    intro hk t ht
    rw [penult_initial_checked ⟨t%12,by omega⟩]
    exact List.mem_range.mpr (by have h := hb t ht; omega)
  | succ k ih =>
    intro hk t ht
    have hkm : k<4 := by omega
    have hp : (t+239)%240<240 := by omega
    have hn : (t+1)%240<240 := by omega
    have hpn : ((t+239)%240+1)%240=t := by omega
    have hpm : ((t+239)%240)%12=(t%12+11)%12 := by omega
    have hnm : ((t+1)%240)%12=(t%12+1)%12 := by omega
    rw [penult_prune_checked ⟨k,hkm⟩ ⟨t%12,by omega⟩]
    unfold penultPrune
    apply List.mem_filter.mpr
    refine ⟨ih (by omega) t ht,?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · apply List.any_eq_true.mpr
      refine ⟨X ((t+239)%240),?_,?_⟩
      · simpa only [hpm] using ih (by omega) ((t+239)%240) hp
      · simpa only [hpm,hpn] using he ((t+239)%240) hp
    · apply List.any_eq_true.mpr
      refine ⟨X ((t+1)%240),?_,he t ht⟩
      simpa only [hnm] using ih (by omega) ((t+1)%240) hn

#print axioms penultB_of_step
#print axioms penult_prune_checked
#print axioms penult_closed_domains

/-- Exact phase-dependent penultimate domains for an arbitrary accepted
240-row trace. This does not identify rows twelve phases apart. -/
theorem caps_penult_domains (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    penultDigit width (rows.getD t [])∈penultDomain 4 (t%12) := by
  apply penult_closed_domains (fun s => penultDigit width (rows.getD s []))
    ?_ ?_ 4 (by decide) t ht
  · intro s hs
    exact (caps_penult_step width rows hw h s hs).1
  · intro s hs
    exact penultB_of_step (s%12) _ _
      (penultStep_mod12 s _ _ (caps_penult_step width rows hw h s hs))

theorem caps_penult_phase_nine (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240)
    (hp : t%12=9) : penultDigit width (rows.getD t [])=10 := by
  have hd := caps_penult_domains width rows hw h t ht
  rw [hp,penult_phase_nine_checked] at hd
  exact List.mem_singleton.mp hd

theorem caps_penult_phase_ten (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240)
    (hp : t%12=10) : penultDigit width (rows.getD t [])=2 := by
  have hd := caps_penult_domains width rows hw h t ht
  rw [hp,penult_phase_ten_checked] at hd
  exact List.mem_singleton.mp hd

/-- The penultimate column is nonneutral at every phase, so it cannot
transmit an unknown incoming carry through a run of9s. -/
theorem caps_penult_ne_nine (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    penultDigit width (rows.getD t [])≠9 := by
  intro he
  have hd := caps_penult_domains width rows hw h t ht
  rw [he] at hd
  exact penult_no_nine_checked ⟨t%12,by omega⟩ hd

/-- Every binary incoming carry has the same outgoing carry through the
penultimate cell. The coefficient itself may still vary around the cycle. -/
theorem caps_penult_carry_reset (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t c : Nat)
    (ht : t<240) (hc : c≤1) :
    (penultDigit width (rows.getD t [])+c)/10=
      penultDigit width (rows.getD t []) / 10 := by
  have hb := (caps_penult_step width rows hw h t ht).1
  have hn := caps_penult_ne_nine width rows hw h t ht
  omega

#print axioms caps_penult_domains
#print axioms caps_penult_phase_nine
#print axioms caps_penult_phase_ten
#print axioms caps_penult_ne_nine
#print axioms caps_penult_carry_reset
#print axioms penult_relaxed_cycle_checked
end W20ScalarT240

