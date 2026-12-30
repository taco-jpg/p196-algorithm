import P196.ReturnGuardCertificates.SignedCycleSoundness.Orbit
import P196.ReturnGuardCertificates.SignedCycleSoundness.Original

/-! Complete guarded actual-cycle soundness in REPORT_218 section 4,
including realization by the original admissible-center/exterior predicate. -/

namespace PaperSignedCycleSoundness

open Agent109 Agent109.Cert PaperSignedPadding

theorem initial_realized (cert : GuardedCertificate) (hv : Valid cert)
    (U M : Word) (ha : Admissible0 (stateCertificate cert) U M)
    (G H : Nat) (hG : (cert.lk 0).lo≤G) (_hH : (cert.lk 0).lo'≤H) :
    ∃ n,pairWord n=word (cert.st 0) G H := by
  have hl:=hv.2 0 hv.1
  have hs:=hl.1
  have h2:=hl.2.2.2.1
  obtain ⟨hC,hM,he,hB0⟩:=ha
  simp only [stateCertificate_st] at hC hB0
  have hm : Mirr (cert.st 0).C := by rw [hC]; exact mirr_of_split U M hM he
  exact template_realized _ _ _ _ G H hs.1 (by omega) hs.2.1 hs.2.2.1 hs.2.2.2 hm hB0

/-- Every allowed pair of initial band lengths has an actual realization
whose first successor is palindrome-free at every time, including time zero. -/
theorem checked_realization (cert : GuardedCertificate) (hc : check cert=true)
    (U M : Word) (ha : Admissible0 (stateCertificate cert) U M)
    (G H : Nat) (hG : (cert.lk 0).lo≤G) (hH : (cert.lk 0).lo'≤H) :
    ∃ n,pairWord n=word (cert.st 0) G H ∧ ∀ t,¬ Palindrome (orbit (step n) t) := by
  obtain ⟨n,hn⟩:=initial_realized cert (check_sound cert hc) U M ha G H hG hH
  exact ⟨n,hn,certificate_sound cert hc n G H hn hG hH⟩

theorem certificate_existence (cert : GuardedCertificate) (hc : check cert=true)
    (U M : Word) (ha : Admissible0 (stateCertificate cert) U M) :
    ∃ m,∀ t,¬ Palindrome (orbit m t) := by
  obtain ⟨n,_,hn⟩:=checked_realization cert hc U M ha
    (cert.lk 0).lo (cert.lk 0).lo' (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨step n,hn⟩

/-- A finite Boolean checker for all hypotheses of the source criterion.
It uses the unchanged initial-admissibility predicate. -/
def checkWithInitial (cert : GuardedCertificate) (U M : Word) : Bool :=
  check cert && decide (Admissible0 (stateCertificate cert) U M)

theorem checkWithInitial_iff (cert : GuardedCertificate) (U M : Word) :
    checkWithInitial cert U M=true ↔ Valid cert ∧ Admissible0 (stateCertificate cert) U M := by
  simp only [checkWithInitial,Bool.and_eq_true,decide_eq_true_eq,check_iff]

theorem wider_checker_sound (cert : GuardedCertificate) (U M : Word)
    (hc : checkWithInitial cert U M=true) : ∃ m,∀ t,¬ Palindrome (orbit m t) := by
  have hh:=(checkWithInitial_iff cert U M).mp hc
  exact certificate_existence cert ((check_iff cert).mpr hh.1) U M hh.2

end PaperSignedCycleSoundness

#print axioms PaperSignedCycleSoundness.initial_realized
#print axioms PaperSignedCycleSoundness.checked_realization
#print axioms PaperSignedCycleSoundness.certificate_existence
#print axioms PaperSignedCycleSoundness.checkWithInitial_iff
#print axioms PaperSignedCycleSoundness.wider_checker_sound
