import P196.Certificates.Returns.SignedPadding.Cycles
import P196.Certificates.Returns.MinimumInterfaceWidth.CertificateInterface

/-! REPORT_208 §6: complete signed-cycle equivalence and its intrinsic
canonical-interface obstruction for the unchanged original checker. -/

namespace PaperSignedPadding

open Agent109 Agent109.Cert Agent110.Accounting

theorem canonical_acceptance_iff (C : SignedCycle) (hv : SignedValid C) :
    (0≤signedTotalG C ∧ 0≤signedTotalH C) ↔
    (∃ cert : Certificate,check cert=true ∧ cert.P=C.P ∧
      (∀ i<C.P,cert.st i=canonical (C.states i)) ∧
      totalG cert=signedTotalG C ∧ totalH cert=signedTotalH C ∧
      (∀ i<C.P,Canonical (cert.st i))) := by
  constructor
  · rintro ⟨hG,hH⟩
    exact signed_to_original C hv hG hH
  · rintro ⟨cert,hc,_,_,hG,hH,_⟩
    have hk:=check_sound cert hc
    have hg:=totalG_nonneg cert hk
    have hh:=totalH_nonneg cert hk
    exact ⟨by omega,by omega⟩

theorem normalized_clock (C : SignedCycle) (hv : SignedValid C)
    (cert : Certificate) (hp : cert.P=C.P)
    (hs : ∀ i<C.P,cert.st i=canonical (C.states i)) :
    totalGam cert=sumPrefix (fun i=>(gam (C.states i):Int)) C.P := by
  unfold totalGam
  rw [hp]
  apply sumPrefix_congr
  intro i hi
  rw [hs i hi,canonical_gamma (C.states i) (hv.2 i hi).1]

theorem normalized_phase_safety (C : SignedCycle) (hv : SignedValid C)
    (cert : Certificate) (hs : ∀ i<C.P,cert.st i=canonical (C.states i)) :
    ∀ i<C.P,gam (cert.st i)=gam (C.states i) ∧
      (StepPal (cert.st i).c (cert.st i).B (cert.st i).A (cert.st i).C ↔
        StepPal (C.states i).c (C.states i).B (C.states i).A (C.states i).C) := by
  intro i hi
  rw [hs i hi]
  exact ⟨canonical_gamma (C.states i) (hv.2 i hi).1,
    canonical_safety (C.states i) (hv.2 i hi).1⟩

theorem original_canonical_normalization (cert : Certificate) (hc : check cert=true) :
    ∃ target : Certificate,check target=true ∧ target.P=cert.P ∧
      (∀ i<cert.P,target.st i=canonical (cert.st i)) ∧
      totalG target=totalG cert ∧ totalH target=totalH cert ∧
      (∀ i<cert.P,Canonical (target.st i)) := by
  have hv:=original_to_signed cert hc
  obtain ⟨target,ht,hp,hs,hg,hh,hr⟩:=signed_to_original (originalSigned cert) hv.1
    hv.2.2.2.2.1 hv.2.2.2.2.2
  exact ⟨target,ht,hp,hs,hg.trans hv.2.2.1,hh.trans hv.2.2.2.1,hr⟩

theorem signed_canonical_interface (C : SignedCycle) (hv : SignedValid C)
    (hG : 0≤signedTotalG C) (hH : 0≤signedTotalH C) :
    ∃ i,i<C.P ∧ 3≤(canonical (C.states i)).A.length := by
  obtain ⟨cert,hc,hp,hs,_⟩:=signed_to_original C hv hG hH
  obtain ⟨i,hi,hw⟩:=Agent208.Interface.checked_has_wide_interface cert hc
  have hb : i<C.P := by omega
  rw [hs i hb] at hw
  exact ⟨i,hb,hw⟩

theorem original_canonical_interface (cert : Certificate) (hc : check cert=true) :
    ∃ i,i<cert.P ∧ 3≤(canonical (cert.st i)).A.length := by
  have hv:=original_to_signed cert hc
  exact signed_canonical_interface (originalSigned cert) hv.1 hv.2.2.2.2.1 hv.2.2.2.2.2

end PaperSignedPadding

#print axioms PaperSignedPadding.canonical_acceptance_iff
#print axioms PaperSignedPadding.normalized_clock
#print axioms PaperSignedPadding.normalized_phase_safety
#print axioms PaperSignedPadding.original_canonical_normalization
#print axioms PaperSignedPadding.signed_canonical_interface
#print axioms PaperSignedPadding.original_canonical_interface
