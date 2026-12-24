import P196.PeriodicCapReturn.Full684QuadCertificate.Soundness

/-! A zero-color certificate eliminates every nonbulk closed walk, without
restricting its positive length to684. Only the lookup clock is reduced
modulo228; all physical rows and the actual closing edge remain independent.
The original numerical checkB and original root membership are explicit
hypotheses. This module supplies no numerical certificate or cap witness. -/
namespace PeriodicCapReturn.Full684QuadCertificate
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem colorStep_zero_iff (d : Nat) : ColorStep d 0 0 ↔ d=1 := by
  unfold ColorStep
  omega

theorem force_of_zero_color_rank (n : Nat) (hn : 0<n)
    (r : Nat → Nat) (period : Nat → Nat) (Good : Nat → Prop)
    (hrank : ∀ t, t<n → r t≤r (t+1)) (hclose : r n=r 0)
    (hgood : ∀ t, t<n → period (r t)=0 → Good t)
    (hcolor : ∀ t, t<n → r t=r (t+1) → period (r t)≠0 →
      ColorStep (period (r t)) 0 0)
    (hroot : period (r 0)≠1) :
    ∀ t, t<n → Good t := by
  have he := closed_rank_constant n r hrank hclose
  have hz : period (r 0)=0 := by
    by_cases hz : period (r 0)=0
    · exact hz
    · have he01 : r 0=r (0+1) := (he 1 (by omega)).symm
      have hc := hcolor 0 hn he01 hz
      exact False.elim (hroot ((colorStep_zero_iff (period (r 0))).mp hc))
  intro t ht
  apply hgood t ht
  rw [he t (by omega)]
  exact hz

theorem checkB_zero_forces_head_period (C : Certificate) (s n : Nat)
    (roots : List (List Nat)) (hn : 0<n) (hclock : n%228=0)
    (hcheck : checkB C s roots=true)
    (hzero : ∀ t A l, C.label t A=some l → l.color=0)
    (p : Nat → List Nat)
    (hrows : ∀ t, t<n → (p t).length=4 ∧ bounded (p t))
    (hedges : ∀ t, t<n →
      Full684RetainedPrefix.Edge s t (p t) (p ((t+1)%n)))
    (hrootmem : p 0∈roots) :
    ∀ t, t<n → (p t).headD 0=cell t s := by
  let q : Nat → List Nat := fun t => p (t%n)
  have hvalid : ∀ t, (q t).length=4 ∧ bounded (q t) := by
    intro t
    exact hrows (t%n) (Nat.mod_lt _ hn)
  have hphase : ∀ t : Nat, (t%228+1)%228=(t+1)%228 := by
    intro t
    omega
  have hedge : ∀ t, t<n →
      Full684RetainedPrefix.Edge s (t%228) (q t) (q (t+1)) := by
    intro t ht
    apply (Full684RetainedClock.edge_mod228 s t (q t) (q (t+1))).mpr
    simpa only [q,Nat.mod_eq_of_lt ht] using hedges t ht
  obtain ⟨l0,hl0,hroot⟩ := rootB_sound C roots (q 0)
    (Bool.and_eq_true_iff.mp hcheck).1 (by simpa only [q,Nat.zero_mod] using hrootmem)
  have hlabels : ∀ t, t≤n → ∃ l, C.label (t%228) (q t)=some l := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact ⟨l0,hl0⟩
    | succ t ih =>
      intro ht
      obtain ⟨l,hl⟩ := ih (by omega)
      have hn' := local_check_sound C s roots hcheck (t%228)
        (Nat.mod_lt _ (by decide)) (q t) (hvalid t).1 (hvalid t).2 l hl
      obtain ⟨m,hm,hr,hc⟩ := hn'.2 (q (t+1))
        (hvalid (t+1)).1 (hvalid (t+1)).2 (hedge t (by omega))
      exact ⟨m,by simpa only [hphase t] using hm⟩
  let lab : Nat → Label := fun t => (C.label (t%228) (q t)).getD default
  have hlab : ∀ t, t≤n → C.label (t%228) (q t)=some (lab t) := by
    intro t ht
    obtain ⟨l,hl⟩ := hlabels t ht
    simpa only [lab,hl,Option.getD_some] using hl
  have hcolorzero : ∀ t, t≤n → (lab t).color=0 := by
    intro t ht
    exact hzero (t%228) (q t) (lab t) (hlab t ht)
  have hstep : ∀ t, t<n →
      (C.period (lab t).rank=0 → (q t).headD 0=cell (t%228) s) ∧
      (lab t).rank≤(lab (t+1)).rank ∧
      ((lab t).rank=(lab (t+1)).rank → C.period (lab t).rank≠0 →
        ColorStep (C.period (lab t).rank) 0 0) := by
    intro t ht
    have hn' := local_check_sound C s roots hcheck (t%228)
      (Nat.mod_lt _ (by decide)) (q t) (hvalid t).1 (hvalid t).2
      (lab t) (hlab t (by omega))
    obtain ⟨m,hm,hr,hc⟩ := hn'.2 (q (t+1))
      (hvalid (t+1)).1 (hvalid (t+1)).2 (hedge t ht)
    have hm' : C.label ((t+1)%228) (q (t+1))=some m := by
      simpa only [hphase t] using hm
    have he : m=lab (t+1) :=
      Option.some.inj (hm'.symm.trans (hlab (t+1) (by omega)))
    subst m
    refine ⟨hn'.1,hr,?_⟩
    intro he hnz
    have hcs := hc he hnz
    simpa only [hcolorzero t (by omega),hcolorzero (t+1) (by omega)] using hcs
  have hz : lab 0=l0 := by
    change (C.label 0 (q 0)).getD default=l0
    rw [hl0,Option.getD_some]
  have hclass : C.period (lab 0).rank=0 ∨ ¬C.period (lab 0).rank∣684 := by
    simpa only [hz] using hroot
  have hnotone : C.period (lab 0).rank≠1 := by
    intro he
    rcases hclass with hclass | hclass
    · omega
    · apply hclass
      rw [he]
      exact Nat.one_dvd 684
  have hlclose : lab n=lab 0 := by
    simp only [lab,q,hclock,Nat.mod_self,Nat.zero_mod]
  have hforce := force_of_zero_color_rank n hn
    (fun t => (lab t).rank) C.period
    (fun t => (q t).headD 0=cell (t%228) s)
    (fun t ht => (hstep t ht).2.1) (congrArg Label.rank hlclose)
    (fun t ht => (hstep t ht).1)
    (fun t ht => (hstep t ht).2.2) hnotone
  intro t ht
  have hh := hforce t ht
  simpa only [q,Nat.mod_eq_of_lt ht,Full684RetainedClock.cell_mod228] using hh

theorem checkB_zero_forces_head_period_of_pair_filter
    (C : Certificate) (s n : Nat) (pairs : List (List Nat))
    (hn : 0<n) (hclock : n%228=0)
    (hcheck : checkB C s (rootsFromPairs pairs)=true)
    (hzero : ∀ t A l, C.label t A=some l → l.color=0)
    (p : Nat → List Nat)
    (hrows : ∀ t, t<n → (p t).length=4 ∧ bounded (p t))
    (hedges : ∀ t, t<n →
      Full684RetainedPrefix.Edge s t (p t) (p ((t+1)%n)))
    (hpair : (p 0).take 2∈pairs) :
    ∀ t, t<n → (p t).headD 0=cell t s := by
  apply checkB_zero_forces_head_period C s n (rootsFromPairs pairs)
    hn hclock hcheck hzero p hrows hedges
  exact mem_rootsFromPairs pairs (p 0) (hrows 0 hn).1 (hrows 0 hn).2 hpair

#print axioms colorStep_zero_iff
#print axioms force_of_zero_color_rank
#print axioms checkB_zero_forces_head_period
#print axioms checkB_zero_forces_head_period_of_pair_filter
end PeriodicCapReturn.Full684QuadCertificate
