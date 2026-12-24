import P196.Certificates.Returns.CyclicMinima.Sharpness
import P196.Certificates.Returns.ThresholdSynthesis.BoundSynthesis

/-! Exact natural-valued least bounds for the unchanged original checker.
All local gain lower bounds follow from its actual nonnegative trim counts.
No structural cycle or integer witness is hypothesized into existence. -/

namespace PaperCyclicMinima

open Agent205.CyclicGuards Agent109 Agent109.Cert Agent110.Accounting
open Agent208.CertificateBounds

def leastNat (a : Nat → Int) (P i : Nat) : Nat := (leastAt a P i).toNat

theorem leastNat_cast (a : Nat → Int) (P i : Nat) (hP : 0<P) :
    (leastNat a P i:Int)=leastAt a P i :=
  Int.toNat_of_nonneg (Int.le_trans (by decide) (leastAt_ge_two a P i hP))

theorem leastNat_bounds (a : Nat → Int) (P i : Nat) (hP : 0<P)
    (ha : ∀ j, j<P → -2≤a j) : 2≤leastNat a P i ∧ leastNat a P i≤2*P := by
  have hc := leastNat_cast a P i hP
  have hlo := leastAt_ge_two a P i hP
  have hhi := leastAt_ceiling a P hP ha i
  omega

theorem leastNat_edge (a : Nat → Int) (P : Nat) (hP : 0<P)
    (ht : 0≤partialSum a P) (i : Nat) (hi : i<P) :
    (leastNat a P ((i+1)%P):Int)≤(leastNat a P i:Int)+a i := by
  rw [leastNat_cast a P _ hP,leastNat_cast a P _ hP]
  exact leastAt_cyclic a P hP ht i hi

theorem leastNat_minimal (a : Nat → Int) (P : Nat) (hP : 0<P)
    (lo : Nat → Nat) (hf : ∀ i, i<P → 2≤lo i)
    (he : ∀ i, i<P → (lo ((i+1)%P):Int)≤(lo i:Int)+a i) (i : Nat) (hi : i<P) :
    leastNat a P i≤lo i := by
  have hh := leastAt_minimal a (fun j => (lo j:Int)) P hP
    ⟨fun j hj => by have := hf j hj; dsimp; omega,he⟩ i hi
  rw [← leastNat_cast a P i hP] at hh
  dsimp only at hh
  omega

theorem accounting_sum (a : Nat → Int) (n : Nat) :
    partialSum a n=sumPrefix a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [partialSum,sumPrefix,ih]

def outerBounds (cert : Certificate) : Nat → Nat :=
  leastNat (fun i => dg (cert.st i) (cert.lk i)) cert.P

def innerBounds (cert : Certificate) : Nat → Nat :=
  leastNat (fun i => dh (cert.st i) (cert.lk i)) cert.P

theorem original_gain_floors (cert : Certificate) (i : Nat) :
    -2≤dg (cert.st i) (cert.lk i) ∧ -2≤dh (cert.st i) (cert.lk i) := by
  simp only [dg,dh]
  omega

theorem original_bound_ceiling (cert : Certificate) (hP : 0<cert.P) (i : Nat) :
    2≤outerBounds cert i ∧ outerBounds cert i≤2*cert.P ∧
      2≤innerBounds cert i ∧ innerBounds cert i≤2*cert.P := by
  have hg := leastNat_bounds (fun j => dg (cert.st j) (cert.lk j)) cert.P i hP
    (fun j _ => (original_gain_floors cert j).1)
  have hh := leastNat_bounds (fun j => dh (cert.st j) (cert.lk j)) cert.P i hP
    (fun j _ => (original_gain_floors cert j).2)
  exact ⟨hg.1,hg.2,hh.1,hh.2⟩

theorem minimal_bounds_valid (cert : Certificate) (hs : StructuralValid cert)
    (hg : 0≤totalG cert) (hh : 0≤totalH cert) :
    Valid (withBounds cert (outerBounds cert) (innerBounds cert)) := by
  refine ⟨hs.1,?_⟩
  intro i hi
  have hn : (i+1)%cert.P<cert.P := Nat.mod_lt _ hs.1
  simp only [withBounds_P,withBounds_st] at hi ⊢
  rw [withBounds_lk cert _ _ i hi,withBounds_lk cert _ _ _ hn]
  obtain ⟨hp,hB,hA,hC,hphase,hBr,hAr,hCr⟩ := hs.2 i hi
  have hb := original_bound_ceiling cert hs.1 i
  have hge := leastNat_edge (fun j => dg (cert.st j) (cert.lk j)) cert.P hs.1
    (by rwa [accounting_sum]) i hi
  have hhe := leastNat_edge (fun j => dh (cert.st j) (cert.lk j)) cert.P hs.1
    (by rwa [accounting_sum]) i hi
  change (outerBounds cert ((i+1)%cert.P):Int)≤(outerBounds cert i:Int)+
    dg (cert.st i) (cert.lk i) at hge
  change (innerBounds cert ((i+1)%cert.P):Int)≤(innerBounds cert i:Int)+
    dh (cert.st i) (cert.lk i) at hhe
  refine ⟨hp,hB,hA,hC,hphase,hBr,hAr,hCr,
    Agent109.NoPal.not_stepPal _ _ _ _ hp hB hA,hb.1,hb.2.2.1,?_,?_⟩
  · dsimp only [dg] at hge
    dsimp only
    omega
  · dsimp only [dh] at hhe
    dsimp only
    omega

theorem minimal_bounds_accepted (cert : Certificate) (hs : StructuralValid cert)
    (hg : 0≤totalG cert) (hh : 0≤totalH cert) :
    check (withBounds cert (outerBounds cert) (innerBounds cert))=true :=
  check_of_valid _ (minimal_bounds_valid cert hs hg hh)

theorem minimal_checker_iff (cert : Certificate) :
    check (withBounds cert (outerBounds cert) (innerBounds cert))=true ↔
      StructuralValid cert ∧ 0≤totalG cert ∧ 0≤totalH cert := by
  constructor
  · intro hc
    exact (bounds_exist_iff cert).mp ⟨_,_,hc⟩
  · rintro ⟨hs,hg,hh⟩
    exact minimal_bounds_accepted cert hs hg hh

theorem original_checker_minimal (cert : Certificate) (lo hi : Nat → Nat)
    (hc : check (withBounds cert lo hi)=true) (i : Nat) (hiP : i<cert.P) :
    outerBounds cert i≤lo i ∧ innerBounds cert i≤hi i := by
  have hv := check_sound _ hc
  have hP : 0<cert.P := hv.1
  have hl : ∀ j, j<cert.P → 2≤lo j ∧ 2≤hi j ∧
      (lo ((j+1)%cert.P):Int)≤(lo j:Int)+dg (cert.st j) (cert.lk j) ∧
      (hi ((j+1)%cert.P):Int)≤(hi j:Int)+dh (cert.st j) (cert.lk j) := by
    intro j hj
    have hh := hv.2 j hj
    simp only [withBounds_st,withBounds_P] at hh
    rw [withBounds_lk cert lo hi j hj,
      withBounds_lk cert lo hi _ (Nat.mod_lt _ hP)] at hh
    obtain ⟨_,_,_,_,_,_,_,_,_,hlo,hhi,heg,heh⟩ := hh
    dsimp only at hlo hhi heg heh
    refine ⟨hlo,hhi,?_,?_⟩ <;> dsimp only [dg,dh] <;> omega
  exact ⟨leastNat_minimal _ cert.P hP lo (fun j hj => (hl j hj).1)
      (fun j hj => (hl j hj).2.2.1) i hiP,
    leastNat_minimal _ cert.P hP hi (fun j hj => (hl j hj).2.1)
      (fun j hj => (hl j hj).2.2.2) i hiP⟩

theorem original_bounded_synthesis (cert : Certificate) (hs : StructuralValid cert)
    (hg : 0≤totalG cert) (hh : 0≤totalH cert) :
    check (withBounds cert (outerBounds cert) (innerBounds cert))=true ∧
      (∀ i, i<cert.P → 2≤outerBounds cert i ∧ outerBounds cert i≤2*cert.P ∧
        2≤innerBounds cert i ∧ innerBounds cert i≤2*cert.P) ∧
      ∀ lo hi, check (withBounds cert lo hi)=true →
        ∀ i, i<cert.P → outerBounds cert i≤lo i ∧ innerBounds cert i≤hi i :=
  ⟨minimal_bounds_accepted cert hs hg hh,
    fun i _ => original_bound_ceiling cert hs.1 i,
    fun lo hi hc i hiP => original_checker_minimal cert lo hi hc i hiP⟩

end PaperCyclicMinima
