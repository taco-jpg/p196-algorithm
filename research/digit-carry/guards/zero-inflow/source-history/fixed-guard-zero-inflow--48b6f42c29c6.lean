import P196.FoldedCarryTransducer.Definitions
namespace Fusion196.FixedGuardZeroInflow
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true

theorem local_low_bound (s t:State) (q:Nat)
    (h:Transition s q t) (hl:t.low=0):
    q+s.low<10:=by
  have e:=congrArg State.low h.2.2.2.2
  change t.low=(q+s.low)/10 at e
  rw [hl] at e
  omega

theorem local_nondecrease (s t:State) (q:Nat)
    (h:Transition s q t) (hl:t.low=0):
    q≤emit s q t.high:=by
  have hb:=local_low_bound s t q h hl
  have e:(q+s.low)%10=q+s.low:=Nat.mod_eq_of_lt hb
  by_cases hg:s.overflow=0
  · simp [emit,hg,e]
    omega
  · simp [emit,hg,e]
    omega

theorem local_flat_double (s t:State) (q:Nat)
    (h:Transition s q t) (hl:t.low=0)
    (hg:s.overflow=0) (hh:t.high=0):
    2*q≤emit s q t.high:=by
  have hb:=local_low_bound s t q h hl
  have e:(q+s.low)%10=q+s.low:=Nat.mod_eq_of_lt hb
  have hq:q<10:=by omega
  simp [emit,hg,hh,e,Nat.mod_eq_of_lt hq]
  omega

theorem monotone_seq (q:Nat→Nat) (h:∀i,q i≤q (i+1))
    (a b:Nat) (hab:a≤b):q a≤q b:=by
  induction b with
  |zero=>
    have he:a=0:=by omega
    exact he ▸ Nat.le_refl (q 0)
  |succ b ih=>
    by_cases he:a=b+1
    · simpa only [he] using (Nat.le_refl (q (b+1)))
    · have hb:a≤b:=by omega
      exact Nat.le_trans (ih hb) (h b)

theorem four_flats_zero (q g:Nat→Nat)
    (hb:∀i,q i≤9) (hm:∀i,q i≤q (i+1))
    (hf:∀i,g i=0→2*q i≤q (i+1))
    (t a b c d:Nat) (ha:t≤a) (hab:a<b) (hbc:b<c) (hcd:c<d)
    (ga:g a=0) (gb:g b=0) (gc:g c=0) (gd:g d=0):
    q t=0:=by
  have m0:=monotone_seq q hm t a ha
  have m1:=monotone_seq q hm (a+1) b (by omega)
  have m2:=monotone_seq q hm (b+1) c (by omega)
  have m3:=monotone_seq q hm (c+1) d (by omega)
  have f1:=hf a ga
  have f2:=hf b gb
  have f3:=hf c gc
  have f4:=hf d gd
  have h9:=hb (d+1)
  omega

/-- Last fixed symmetric guard column is zero on any all-time
    physical trace with no low carry into its data and infinitely
    many flat clocks; the high carry into the guard equals the clock. -/
theorem fixed_guard_zero (q:Nat→Nat) (s t:Nat→State)
    (h:∀i,Transition (s i) (q i) (t i))
    (hl:∀i,(t i).low=0)
    (hh:∀i,(s i).overflow=0→(t i).high=0)
    (he:∀i,q (i+1)=emit (s i) (q i) (t i).high)
    (cofinal:∀i,∃j,i≤j∧(s j).overflow=0):
    ∀i,q i=0:=by
  have hb:∀i,q i≤9:=by
    intro i
    have hq:=local_low_bound _ _ _ (h i) (hl i)
    omega
  have hm:∀i,q i≤q (i+1):=by
    intro i
    rw [he]
    exact local_nondecrease _ _ _ (h i) (hl i)
  have hf:∀i,(s i).overflow=0→2*q i≤q (i+1):=by
    intro i hg
    rw [he]
    exact local_flat_double _ _ _ (h i) (hl i) hg (hh i hg)
  intro i
  obtain ⟨a,ha,ga⟩:=cofinal i
  obtain ⟨b,hab,gb⟩:=cofinal (a+1)
  obtain ⟨c,hbc,gc⟩:=cofinal (b+1)
  obtain ⟨d,hcd,gd⟩:=cofinal (c+1)
  exact four_flats_zero q (fun j=>(s j).overflow) hb hm hf i a b c d ha
    (by omega) (by omega) (by omega) ga gb gc gd

theorem newborn_delay_one (s t:State) (q:Nat)
    (h:Transition s q t) (hq:q=0) (hg:s.overflow=1)
    (hh:t.high=s.overflow):
    t.delay=1:=by
  have e:=congrArg State.delay h.2.2.2.2
  simp [nextState,hg,hq,hh] at e
  exact e

#print axioms local_low_bound
#print axioms local_nondecrease
#print axioms local_flat_double
#print axioms fixed_guard_zero
#print axioms newborn_delay_one

theorem zero_emit_low (s t:State) (q:Nat)
    (h:Transition s q t) (hl:t.low=0) (hq:q=0)
    (he:emit s q t.high=0):s.low=0:=by
  have hb:=local_low_bound s t q h hl
  have e:(q+s.low)%10=q+s.low:=Nat.mod_eq_of_lt hb
  by_cases hg:s.overflow=0
  · simp [emit,hg,e,hq] at he
    have hlt:s.low<10:=by omega
    simpa only [Nat.mod_eq_of_lt hlt] using he.1
  · simp [emit,hg,e,hq] at he
    have hlt:s.low<10:=by omega
    simpa only [Nat.mod_eq_of_lt hlt] using he.1

theorem zero_q_high (s t:State) (q:Nat)
    (h:Transition s q t) (hq:q=0):s.high=0:=by
  have e:=h.2.2.2.1
  have b:=h.2.2.1
  rw [hq] at e
  omega

/-- Across any permanently present finite prefix, a cut with zero
    outward low at every age and zero inward high at every flat age
    forces every column strictly left of it to be zero. The proof
    allows arbitrary variable clocks and arbitrary remaining suffix. -/
theorem zero_prefix (k:Nat) (q:Nat→Nat→Nat) (p:Nat→Nat→State)
    (h:∀t i,i<k→Transition (p t i) (q t i) (p t (i+1)))
    (he:∀t i,i<k→q (t+1) i=emit (p t i) (q t i) (p t (i+1)).high)
    (clock:∀t i,i<k→(p t i).overflow=(p t 0).overflow)
    (hl:∀t,(p t k).low=0)
    (hh:∀t,(p t 0).overflow=0→(p t k).high=0)
    (cofinal:∀i,∃j,i≤j∧(p j 0).overflow=0):
    ∀i,i<k→∀t,q t i=0:=by
  induction k with
  |zero=>intro i hi;omega
  |succ k ih=>
    have hk:k<k+1:=by omega
    have z:∀t,q t k=0:=fixed_guard_zero
      (fun t=>q t k) (fun t=>p t k) (fun t=>p t (k+1))
      (fun t=>h t k hk) hl
      (fun t hg=>hh t ((clock t k hk).symm ▸ hg))
      (fun t=>he t k hk)
      (fun i=>by
        obtain ⟨j,hij,hj⟩:=cofinal i
        exact ⟨j,hij,(clock j k hk).trans hj⟩)
    have l:∀t,(p t k).low=0:=by
      intro t
      apply zero_emit_low _ _ _ (h t k hk) (hl t) (z t)
      rw [←he t k hk]
      exact z (t+1)
    have r:∀t,(p t k).high=0:=fun t=>zero_q_high _ _ _ (h t k hk) (z t)
    have P:=ih (fun t i hi=>h t i (by omega))
      (fun t i hi=>he t i (by omega))
      (fun t i hi=>clock t i (by omega)) l (fun t _=>r t)
    intro i hi t
    by_cases e:i=k
    · rw [e];exact z t
    · exact P i (by omega) t

theorem no_fixed_zero_cut (k:Nat) (q:Nat→Nat→Nat) (p:Nat→Nat→State)
    (hk:0<k)
    (h:∀t i,i<k→Transition (p t i) (q t i) (p t (i+1)))
    (he:∀t i,i<k→q (t+1) i=emit (p t i) (q t i) (p t (i+1)).high)
    (clock:∀t i,i<k→(p t i).overflow=(p t 0).overflow)
    (hl:∀t,(p t k).low=0)
    (hh:∀t,(p t 0).overflow=0→(p t k).high=0)
    (cofinal:∀i,∃j,i≤j∧(p j 0).overflow=0)
    (head:0<q 0 0):False:=by
  have hq:=zero_prefix k q p h he clock hl hh cofinal 0 hk 0
  omega

#print axioms zero_prefix
#print axioms no_fixed_zero_cut
end Fusion196.FixedGuardZeroInflow

