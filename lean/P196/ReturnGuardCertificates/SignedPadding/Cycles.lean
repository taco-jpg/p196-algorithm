import P196.ReturnGuardCertificates.SignedPadding.Links

/-! Cyclic signed padding is exactly reducible to the unchanged original
return checker, preserving the displayed period and both signed gains. -/

namespace PaperSignedPadding

open Agent109 Agent109.Cert Agent110.Accounting Agent208.CertificateBounds

structure SignedCycle where
  P : Nat
  states : Nat → State
  left : Nat → Vector
  right : Nat → Vector

def SignedValid (C : SignedCycle) : Prop :=
  0<C.P ∧ ∀ i<C.P,Legal (C.states i) ∧
    SignedLink (C.states i) (C.states ((i+1)%C.P)) (C.left i) (C.right i)

def signedTotalG (C : SignedCycle) : Int :=
  sumPrefix (fun i=>signedG (C.states i) (C.left i) (C.right i)) C.P
def signedTotalH (C : SignedCycle) : Int :=
  sumPrefix (fun i=>signedH (C.states i) (C.left i) (C.right i)) C.P

def canonicalCertificate (C : SignedCycle) : Certificate :=
  ⟨(List.range C.P).map (fun i=>canonical (C.states i)),
    (List.range C.P).map (fun i=>trimLink (C.states i))⟩

theorem canonicalCertificate_P (C : SignedCycle) : (canonicalCertificate C).P=C.P := by
  simp only [canonicalCertificate,Certificate.P,List.length_map,List.length_range]

theorem canonicalCertificate_st (C : SignedCycle) (i : Nat) (hi : i<C.P) :
    (canonicalCertificate C).st i=canonical (C.states i) := by
  simp [canonicalCertificate,Certificate.st,List.getD_eq_getElem?_getD,List.getElem?_map,hi]

theorem canonicalCertificate_lk (C : SignedCycle) (i : Nat) (hi : i<C.P) :
    (canonicalCertificate C).lk i=trimLink (C.states i) := by
  simp [canonicalCertificate,Certificate.lk,List.getD_eq_getElem?_getD,List.getElem?_map,hi]

theorem canonicalCertificate_structural (C : SignedCycle) (hv : SignedValid C) :
    StructuralValid (canonicalCertificate C) := by
  refine ⟨by rw [canonicalCertificate_P]; exact hv.1,?_⟩
  intro i hi
  rw [canonicalCertificate_P] at hi ⊢
  have hn : (i+1)%C.P<C.P := Nat.mod_lt _ hv.1
  rw [canonicalCertificate_st C i hi,canonicalCertificate_st C _ hn,
    canonicalCertificate_lk C i hi]
  exact signed_structural_local _ _ _ _ (hv.2 i hi).1 (hv.2 _ hn).1 (hv.2 i hi).2

theorem canonical_totalG (C : SignedCycle) (hv : SignedValid C) :
    totalG (canonicalCertificate C)=signedTotalG C := by
  unfold totalG signedTotalG
  rw [canonicalCertificate_P]
  symm
  calc
    sumPrefix (fun i=>signedG (C.states i) (C.left i) (C.right i)) C.P =
        sumPrefix (fun i=>dg ((canonicalCertificate C).st i) ((canonicalCertificate C).lk i)-
          ((outerReserve (C.states ((i+1)%C.P)):Int)-outerReserve (C.states i))) C.P := by
      apply sumPrefix_congr
      intro i hi
      have hn : (i+1)%C.P<C.P := Nat.mod_lt _ hv.1
      have hh:=(signed_gain_coboundary _ _ _ _ (hv.2 i hi).1 (hv.2 _ hn).1 (hv.2 i hi).2).1
      rw [canonicalCertificate_st C i hi,canonicalCertificate_lk C i hi]
      omega
    _=sumPrefix (fun i=>dg ((canonicalCertificate C).st i) ((canonicalCertificate C).lk i)) C.P := by
      rw [sumPrefix_sub,sumPrefix_cyclic_difference (fun i=>(outerReserve (C.states i):Int)) C.P]
      omega

theorem canonical_totalH (C : SignedCycle) (hv : SignedValid C) :
    totalH (canonicalCertificate C)=signedTotalH C := by
  unfold totalH signedTotalH
  rw [canonicalCertificate_P]
  symm
  calc
    sumPrefix (fun i=>signedH (C.states i) (C.left i) (C.right i)) C.P =
        sumPrefix (fun i=>dh ((canonicalCertificate C).st i) ((canonicalCertificate C).lk i)-
          ((innerReserve (C.states ((i+1)%C.P)):Int)-innerReserve (C.states i))) C.P := by
      apply sumPrefix_congr
      intro i hi
      have hn : (i+1)%C.P<C.P := Nat.mod_lt _ hv.1
      have hh:=(signed_gain_coboundary _ _ _ _ (hv.2 i hi).1 (hv.2 _ hn).1 (hv.2 i hi).2).2
      rw [canonicalCertificate_st C i hi,canonicalCertificate_lk C i hi]
      omega
    _=sumPrefix (fun i=>dh ((canonicalCertificate C).st i) ((canonicalCertificate C).lk i)) C.P := by
      rw [sumPrefix_sub,sumPrefix_cyclic_difference (fun i=>(innerReserve (C.states i):Int)) C.P]
      omega

theorem signed_to_original (C : SignedCycle) (hv : SignedValid C)
    (hG : 0≤signedTotalG C) (hH : 0≤signedTotalH C) :
    ∃ cert : Certificate,check cert=true ∧ cert.P=C.P ∧
      (∀ i<C.P,cert.st i=canonical (C.states i)) ∧
      totalG cert=signedTotalG C ∧ totalH cert=signedTotalH C ∧
      (∀ i<C.P,Canonical (cert.st i)) := by
  have hs:=canonicalCertificate_structural C hv
  have hg:=canonical_totalG C hv
  have hh:=canonical_totalH C hv
  obtain ⟨b,h,hcheck⟩:=(bounds_exist_iff (canonicalCertificate C)).mpr
    ⟨hs,by omega,by omega⟩
  refine ⟨withBounds (canonicalCertificate C) b h,hcheck,canonicalCertificate_P C,?_,?_,?_,?_⟩
  · intro i hi
    exact canonicalCertificate_st C i hi
  · exact (gainG_withBounds _ _ _).trans hg
  · exact (gainH_withBounds _ _ _).trans hh
  · intro i hi
    rw [withBounds_st,canonicalCertificate_st C i hi]
    exact canonical_reduced _

def originalSigned (cert : Certificate) : SignedCycle :=
  ⟨cert.P,cert.st,fun _=>zero,fun i=>linkVector (cert.lk i)⟩

theorem original_signed_valid (cert : Certificate) (hc : check cert=true) :
    SignedValid (originalSigned cert) := by
  have hv:=valid_structural cert (check_sound cert hc)
  refine ⟨hv.1,?_⟩
  intro i hi
  have hh:=hv.2 i hi
  exact ⟨⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩,original_signed_link _ _ _ hh⟩

theorem original_signed_totals (cert : Certificate) :
    signedTotalG (originalSigned cert)=totalG cert ∧
    signedTotalH (originalSigned cert)=totalH cert := by
  constructor
  · apply sumPrefix_congr
    intro i hi
    exact (original_signed_gains (cert.st i) (cert.lk i)).1
  · apply sumPrefix_congr
    intro i hi
    exact (original_signed_gains (cert.st i) (cert.lk i)).2

theorem original_to_signed (cert : Certificate) (hc : check cert=true) :
    SignedValid (originalSigned cert) ∧ (originalSigned cert).P=cert.P ∧
      signedTotalG (originalSigned cert)=totalG cert ∧
      signedTotalH (originalSigned cert)=totalH cert ∧
      0≤signedTotalG (originalSigned cert) ∧ 0≤signedTotalH (originalSigned cert) := by
  have hg:=original_signed_totals cert
  have hv:=check_sound cert hc
  exact ⟨original_signed_valid cert hc,rfl,hg.1,hg.2,
    by rw [hg.1]; exact totalG_nonneg cert hv,
    by rw [hg.2]; exact totalH_nonneg cert hv⟩

theorem signed_padding_equivalence (P : Nat) :
    (∃ C : SignedCycle,SignedValid C ∧ C.P=P ∧ 0≤signedTotalG C ∧ 0≤signedTotalH C) ↔
    (∃ cert : Certificate,check cert=true ∧ cert.P=P) := by
  constructor
  · rintro ⟨C,hv,hP,hG,hH⟩
    obtain ⟨cert,hc,hp,_⟩:=signed_to_original C hv hG hH
    exact ⟨cert,hc,hp.trans hP⟩
  · rintro ⟨cert,hc,hP⟩
    have hh:=original_to_signed cert hc
    exact ⟨originalSigned cert,hh.1,hP,hh.2.2.2.2⟩

end PaperSignedPadding

#print axioms PaperSignedPadding.canonicalCertificate_structural
#print axioms PaperSignedPadding.canonical_totalG
#print axioms PaperSignedPadding.canonical_totalH
#print axioms PaperSignedPadding.signed_to_original
#print axioms PaperSignedPadding.original_signed_valid
#print axioms PaperSignedPadding.original_signed_totals
#print axioms PaperSignedPadding.original_to_signed
#print axioms PaperSignedPadding.signed_padding_equivalence
