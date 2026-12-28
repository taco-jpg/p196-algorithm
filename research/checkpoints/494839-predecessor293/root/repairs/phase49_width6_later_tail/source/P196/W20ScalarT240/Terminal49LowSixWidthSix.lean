import P196.W20ScalarT240.Terminal49LowSixActual

namespace W20ScalarT240.Terminal49LowSix
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem tail_incompatible : ∀ lap : Fin 3, ∀ z : Fin 19, ∀ a b : Fin 2,
    z.val=scalar (80*lap.val+49) → z.val≤9 →
    (row51 z a b).getD 4 0=scalar (80*lap.val+51) → False := by
  decide +kernel

/-- The earlier two-tail guard alone is consistent; this records its counterexample. -/
theorem earlier_two_tail_guard_survives :
    (4 : Nat)=scalar 209 ∧ (4 : Nat)≤9 ∧
    (row50 (4 : Fin 19) (0 : Fin 2)).getD 4 0=scalar 210 := by
  decide +kernel

private theorem take_value_width (q p : List Nat) (hp : q.take 5=p) :
    q.getD 4 0=p.getD 4 0 := by
  have value := congrArg (fun s : List Nat => s.getD 4 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
    show (4 : Nat)<5 by decide,↓reduceIte] using value

theorem caps_phase49_low_pair_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+49) []).take 2=[10,6]) : 6≤width := by
  have hw5 := caps_width_five width rows hc
  by_cases hw6 : 6≤width
  · exact hw6
  · have eq5 : width=5 := by omega
    subst width
    obtain ⟨z,a,b,c,d,p⟩ := caps_phase49_low_six_profile 5 rows hc base hb hpair
    have t49 := caps_scalar_tail 5 rows hc (base+49) (by omega)
    have t51 := caps_scalar_tail 5 rows hc (base+51) (by omega)
    change (rows.getD (base+49) []).getD 4 0=scalar (base+49) at t49
    change (rows.getD (base+51) []).getD 4 0=scalar (base+51) at t51
    have source := p.zval.trans t49
    have target := (take_value_width _ _ p.q51).symm.trans t51
    obtain ⟨lap,hlap⟩ : ∃ lap : Fin 3, base=80*lap.val := by
      rcases hb with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    rw [hlap] at source target
    exact False.elim (tail_incompatible lap z a b source p.fifth49_bound target)

#print axioms earlier_two_tail_guard_survives
#print axioms caps_phase49_low_pair_width_six
end W20ScalarT240.Terminal49LowSix
