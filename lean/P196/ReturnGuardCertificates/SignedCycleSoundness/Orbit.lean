import P196.ReturnGuardCertificates.SignedCycleSoundness.Local

/-! Iteration on the actual ordinary integer, retaining the original cycle
index and explicitly computed natural lengths at every time. -/

namespace PaperSignedCycleSoundness

open Agent109 Agent109.Cert PaperSignedPadding

def outerAt (cert : GuardedCertificate) (G : Nat) : Nat → Nat
  | 0 => G
  | t+1 => nextG (cert.st (t%cert.P)) (cert.lk (t%cert.P)) (outerAt cert G t)

def innerAt (cert : GuardedCertificate) (H : Nat) : Nat → Nat
  | 0 => H
  | t+1 => nextH (cert.st (t%cert.P)) (cert.lk (t%cert.P)) (innerAt cert H t)

theorem orbit_templates (cert : GuardedCertificate) (hv : Valid cert) (n G H : Nat)
    (hn : pairWord n=word (cert.st 0) G H)
    (hG : (cert.lk 0).lo≤G) (hH : (cert.lk 0).lo'≤H) (t : Nat) :
    pairWord (orbit n t)=word (cert.st (t%cert.P)) (outerAt cert G t) (innerAt cert H t) ∧
      (cert.lk (t%cert.P)).lo≤outerAt cert G t ∧
      (cert.lk (t%cert.P)).lo'≤innerAt cert H t := by
  induction t with
  | zero => simpa only [orbit,outerAt,innerAt,Nat.zero_mod] using And.intro hn (And.intro hG hH)
  | succ t ih =>
    have hs:=guarded_actual_step (cert.st (t%cert.P)) (cert.st (((t%cert.P)+1)%cert.P))
      (cert.lk (t%cert.P)) (cert.lk (((t%cert.P)+1)%cert.P))
      (orbit n t) (outerAt cert G t) (innerAt cert H t)
      (hv.2 _ (Nat.mod_lt _ hv.1)) ih.2.1 ih.2.2 ih.1
    have he : ((t%cert.P)+1)%cert.P=(t+1)%cert.P := by simp [Nat.add_mod]
    simpa only [orbit,outerAt,innerAt,he] using hs

theorem orbit_signed_increments (cert : GuardedCertificate) (hv : Valid cert) (n G H : Nat)
    (hn : pairWord n=word (cert.st 0) G H)
    (hG : (cert.lk 0).lo≤G) (hH : (cert.lk 0).lo'≤H) (t : Nat) :
    (outerAt cert G (t+1):Int)=(outerAt cert G t:Int)+
      signedG (cert.st (t%cert.P)) (cert.lk (t%cert.P)).left (cert.lk (t%cert.P)).right ∧
    (innerAt cert H (t+1):Int)=(innerAt cert H t:Int)+
      signedH (cert.st (t%cert.P)) (cert.lk (t%cert.P)).left (cert.lk (t%cert.P)).right := by
  have hh:=orbit_templates cert hv n G H hn hG hH t
  exact guarded_affine_increments _ _ _ _ _ _ (hv.2 _ (Nat.mod_lt _ hv.1)) hh.2.1 hh.2.2

private theorem orbit_from_successor (n t : Nat) :
    orbit (step n) t=step (orbit n t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (orbit (step n) t)=step (step (orbit n t))
    rw [ih]

theorem valid_certificate_sound (cert : GuardedCertificate) (hv : Valid cert) (n G H : Nat)
    (hn : pairWord n=word (cert.st 0) G H)
    (hG : (cert.lk 0).lo≤G) (hH : (cert.lk 0).lo'≤H) :
    ∀ t,¬ Palindrome (orbit (step n) t) := by
  intro t
  have hh:=orbit_templates cert hv n G H hn hG hH t
  rw [orbit_from_successor]
  exact guarded_successor_not_palindrome _ _ _ _ _ _ _
    (hv.2 _ (Nat.mod_lt _ hv.1)) hh.2.1 hh.2.2 hh.1

/-- Soundness for every supplied ordinary realization, with no initial
admissibility premise or assumed orbit/length recurrence. -/
theorem certificate_sound (cert : GuardedCertificate) (hc : check cert=true) (n G H : Nat)
    (hn : pairWord n=word (cert.st 0) G H)
    (hG : (cert.lk 0).lo≤G) (hH : (cert.lk 0).lo'≤H) :
    ∀ t,¬ Palindrome (orbit (step n) t) :=
  valid_certificate_sound cert (check_sound cert hc) n G H hn hG hH

end PaperSignedCycleSoundness

#print axioms PaperSignedCycleSoundness.orbit_templates
#print axioms PaperSignedCycleSoundness.orbit_signed_increments
#print axioms PaperSignedCycleSoundness.valid_certificate_sound
#print axioms PaperSignedCycleSoundness.certificate_sound
