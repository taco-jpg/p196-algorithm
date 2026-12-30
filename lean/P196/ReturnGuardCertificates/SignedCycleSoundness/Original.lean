import P196.ReturnGuardCertificates.SignedCycleSoundness.Model

/-! The new local guards include every accepted unchanged original link.
The adapter preserves all state representatives, periods and initial data. -/

namespace PaperSignedCycleSoundness

open Agent109 Agent109.Cert PaperSignedPadding

def ofOriginalLink (L : Agent109.Cert.Link) : GuardedLink :=
  ⟨zero,linkVector L,L.lo,L.lo'⟩

theorem original_local (s t : State) (L L' : Agent109.Cert.Link)
    (h : Agent109.Cert.LocalOK s t L L') :
    GuardedLocal s t (ofOriginalLink L) (ofOriginalLink L') := by
  obtain ⟨hc,hB,hA,hC,hphase,hBr,hAr,hCr,hnp,h2,h2',hn,hn'⟩:=h
  refine ⟨⟨hc,hB,hA,hC⟩,original_signed_link s t L ⟨hc,hB,hA,hC,hphase,hBr,hAr,hCr⟩,
    hnp,h2,h2',?_,?_,?_,?_⟩
  all_goals simp only [ofOriginalLink,zero,linkVector]
  all_goals omega

def ofOriginal (cert : Agent109.Cert.Certificate) : GuardedCertificate :=
  ⟨cert.states,cert.links.map ofOriginalLink⟩

theorem ofOriginal_P (cert : Agent109.Cert.Certificate) : (ofOriginal cert).P=cert.P := rfl
theorem ofOriginal_st (cert : Agent109.Cert.Certificate) (i : Nat) :
    (ofOriginal cert).st i=cert.st i := rfl
theorem ofOriginal_lk (cert : Agent109.Cert.Certificate) (i : Nat) :
    (ofOriginal cert).lk i=ofOriginalLink (cert.lk i) := by
  simp only [ofOriginal,GuardedCertificate.lk,Agent109.Cert.Certificate.lk,
    List.getD_eq_getElem?_getD,List.getElem?_map]
  cases cert.links[i]? <;> rfl

theorem original_valid (cert : Agent109.Cert.Certificate) (hv : Agent109.Cert.Valid cert) :
    Valid (ofOriginal cert) := by
  refine ⟨hv.1,?_⟩
  intro i hi
  simp only [ofOriginal_P,ofOriginal_st,ofOriginal_lk]
  exact original_local _ _ _ _ (hv.2 i hi)

theorem original_accepted (cert : Agent109.Cert.Certificate) (hc : Agent109.Cert.check cert=true) :
    check (ofOriginal cert)=true :=
  (check_iff _).mpr (original_valid cert (Agent109.Cert.check_sound cert hc))

theorem original_admissible_iff (cert : Agent109.Cert.Certificate) (H M : Word) :
    Admissible0 (stateCertificate (ofOriginal cert)) H M ↔ Admissible0 cert H M := Iff.rfl

end PaperSignedCycleSoundness

#print axioms PaperSignedCycleSoundness.original_local
#print axioms PaperSignedCycleSoundness.original_valid
#print axioms PaperSignedCycleSoundness.original_accepted
#print axioms PaperSignedCycleSoundness.original_admissible_iff
