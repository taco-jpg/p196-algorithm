import P196.PeriodicCapReturn.Full684QuadCertificate.Finite
import P196.PeriodicCapReturn.Full684RetainedClock

/-! Soundness for all684 independent retained rows. Only the table lookup
phase is reduced modulo228; the original684 closure is used in full. -/
namespace PeriodicCapReturn.Full684QuadCertificate
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem checkB_forces_head (C : Certificate) (s : Nat)
    (roots : List (List Nat)) (hcheck : checkB C s roots=true)
    (p : Nat → List Nat) (hcycle : Full684RetainedPrefix.Cycle684 4 s p)
    (hrootmem : p 0∈roots) :
    ∀ t, t<684 → (p t).headD 0=cell t s := by
  let q : Nat → List Nat := fun t => p (t%684)
  have hvalid : ∀ t, (q t).length=4 ∧ bounded (q t) := by
    intro t
    exact hcycle.1 (t%684) (Nat.mod_lt _ (by decide))
  have hphase : ∀ t : Nat, (t%228+1)%228=(t+1)%228 := by
    intro t
    omega
  have hedge : ∀ t, t<684 →
      Full684RetainedPrefix.Edge s (t%228) (q t) (q (t+1)) := by
    intro t ht
    apply (Full684RetainedClock.edge_mod228 s t (q t) (q (t+1))).mpr
    simpa only [q,Nat.mod_eq_of_lt ht] using hcycle.2 t ht
  obtain ⟨l0,hl0,hroot⟩ := rootB_sound C roots (q 0)
    (Bool.and_eq_true_iff.mp hcheck).1 hrootmem
  have hlabels : ∀ t, t≤684 →
      ∃ l, C.label (t%228) (q t)=some l := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact ⟨l0,hl0⟩
    | succ t ih =>
      intro ht
      obtain ⟨l,hl⟩ := ih (by omega)
      have hn := local_check_sound C s roots hcheck (t%228)
        (Nat.mod_lt _ (by decide)) (q t) (hvalid t).1 (hvalid t).2 l hl
      obtain ⟨m,hm,hr,hc⟩ := hn.2 (q (t+1))
        (hvalid (t+1)).1 (hvalid (t+1)).2 (hedge t (by omega))
      exact ⟨m,by simpa only [hphase t] using hm⟩
  let lab : Nat → Label := fun t =>
    (C.label (t%228) (q t)).getD default
  have hlab : ∀ t, t≤684 →
      C.label (t%228) (q t)=some (lab t) := by
    intro t ht
    obtain ⟨l,hl⟩ := hlabels t ht
    simpa only [lab,hl,Option.getD_some] using hl
  have hstep : ∀ t, t<684 →
      (C.period (lab t).rank=0 → (q t).headD 0=cell (t%228) s) ∧
      (lab t).rank≤(lab (t+1)).rank ∧
      ((lab t).rank=(lab (t+1)).rank → C.period (lab t).rank≠0 →
        ColorStep (C.period (lab t).rank) (lab t).color (lab (t+1)).color) := by
    intro t ht
    have hn := local_check_sound C s roots hcheck (t%228)
      (Nat.mod_lt _ (by decide)) (q t) (hvalid t).1 (hvalid t).2
      (lab t) (hlab t (by omega))
    obtain ⟨m,hm,hr,hc⟩ := hn.2 (q (t+1))
      (hvalid (t+1)).1 (hvalid (t+1)).2 (hedge t ht)
    have hm' : C.label ((t+1)%228) (q (t+1))=some m := by
      simpa only [hphase t] using hm
    have he : m=lab (t+1) :=
      Option.some.inj (hm'.symm.trans (hlab (t+1) (by omega)))
    subst m
    exact ⟨hn.1,hr,hc⟩
  have hz : lab 0=l0 := by
    change (C.label 0 (q 0)).getD default=l0
    rw [hl0,Option.getD_some]
  have hclass : C.period (lab 0).rank=0 ∨ ¬C.period (lab 0).rank∣684 := by
    simpa only [hz] using hroot
  have hforce := force_of_rank_color 684
    (fun t => (lab t).rank) (fun t => (lab t).color)
    C.period (fun t => (q t).headD 0=cell (t%228) s)
    (fun t ht => (hstep t ht).2.1) (by rfl) (by rfl)
    (fun t ht => (hstep t ht).1)
    (fun t ht => (hstep t ht).2.2) hclass
  intro t ht
  have hh := hforce t ht
  simpa only [q,Nat.mod_eq_of_lt ht,Full684RetainedClock.cell_mod228] using hh

theorem checkB_forces_head_of_pair_filter (C : Certificate) (s : Nat)
    (pairs : List (List Nat))
    (hcheck : checkB C s (rootsFromPairs pairs)=true)
    (p : Nat → List Nat) (hcycle : Full684RetainedPrefix.Cycle684 4 s p)
    (hpair : (p 0).take 2∈pairs) :
    ∀ t, t<684 → (p t).headD 0=cell t s := by
  apply checkB_forces_head C s (rootsFromPairs pairs) hcheck p hcycle
  exact mem_rootsFromPairs pairs (p 0)
    (hcycle.1 0 (by decide)).1 (hcycle.1 0 (by decide)).2 hpair

#print axioms checkB_forces_head
#print axioms checkB_forces_head_of_pair_filter
end PeriodicCapReturn.Full684QuadCertificate
