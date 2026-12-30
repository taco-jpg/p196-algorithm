import P196.Periodic.ReturnConstraints.Saturated612.Orbit
import P196.Bands.SaturatedEightCycle.SaturatedProfile

/-! Saturated accepted certificates force the actual alternating overflow
itinerary. Their 6/12 phase sequence is independently derived from LocalOK. -/

namespace PaperSaturated612

open Agent109 Agent109.Cert Agent110.Accounting
open Agent110.CertificateSaturation

theorem saturated_clock_profile (cert : Certificate) (hc : check cert=true)
    (hsat : 2*totalGam cert=(cert.P:Int)) :
    cert.P%8=0 ∧ ∃ r : Fin 8,∀ t,gam (cert.st (t%cert.P))=(r.val+t)%2 := by
  have hv:=check_sound cert hc
  obtain ⟨H,M,ha⟩:=P196.Certificates.Returns.CertificateToLychrel.Admissibility.automatic_admissibility cert hc
  have hpos:=Agent110.CarryBudget.exterior_pos (cert.st 0) (hv.2 0 hv.1).1 ha.2.2.2
  obtain ⟨path⟩:=certificate_closed_prefix_path cert hv hpos
  have hcount:=path_total_eq_totalGam cert path
  have hn : 2*P196.Agent4.Saturation.total
      (fun i=>(P196.Agent4.Saturation.advance (path.state i) (path.input i)).2) cert.P=cert.P := by omega
  have h8:=P196.Agent4.Saturation.saturated_closed_prefix_period path.state path.input cert.P
    path.valid path.input_le (fun i hi=>congrArg Prod.fst (path.transition i hi)) path.closed hn
  obtain ⟨r,hr⟩:=Agent2.SaturatedProfile.saturated_overflow_profile path.state path.input cert.P
    path.valid path.input_le (fun i hi=>congrArg Prod.fst (path.transition i hi)) path.closed hn
  refine ⟨h8,r,?_⟩
  intro t
  have ht : t%cert.P<cert.P := Nat.mod_lt _ hv.1
  have hh:=(congrArg Prod.snd (path.transition (t%cert.P) ht)).symm.trans (hr _ ht).2
  have h2 : 2∣cert.P := Nat.dvd_of_mod_eq_zero (by omega)
  have hm:=Nat.mod_mod_of_dvd t h2
  omega

theorem saturated_shifted_clock (cert : Certificate) (hc : check cert=true)
    (hsat : 2*totalGam cert=(cert.P:Int)) :
    cert.P%8=0 ∧ ∃ k,k≤1 ∧ ∀ t,gam (cert.st ((k+t)%cert.P))=t%2 := by
  obtain ⟨h8,r,hr⟩:=saturated_clock_profile cert hc hsat
  refine ⟨h8,r.val%2,by omega,?_⟩
  intro t
  have hh:=hr (r.val%2+t)
  omega

def phase612 (t : Nat) : Nat := if t%2=0 then 6 else 12

theorem phase612_values (t : Nat) : phase612 t=6 ∨ phase612 t=12 := by
  unfold phase612
  split <;> simp

theorem phase612_step (t : Nat) : tOf (phase612 t)+tOf (phase612 t)=phase612 (t+1) := by
  by_cases ht : t%2=0
  · have hh : (t+1)%2=1 := by omega
    simp [phase612,ht,hh,tOf,kOf]
  · have hh : (t+1)%2=0 := by omega
    simp [phase612,ht,hh,tOf,kOf]

theorem phase612_complement (t : Nat) : phase612 (t+1)=18-phase612 t := by
  by_cases ht : t%2=0
  · have hh : (t+1)%2=1 := by omega
    simp [phase612,ht,hh]
  · have hh : (t+1)%2=0 := by omega
    simp [phase612,ht,hh]

theorem phase612_even_stride (t j : Nat) : phase612 (t+2*j)=phase612 t := by
  have hh : (t+2*j)%2=t%2 := by omega
  simp only [phase612,hh]

theorem phase612_injective_mod (t u : Nat) (h : phase612 t=phase612 u) : t%2=u%2 := by
  by_cases ht : t%2=0 <;> by_cases hu : u%2=0 <;> simp [phase612,ht,hu] at h <;> omega

theorem certificate_phase_sequence (cert : Certificate) (hv : Valid cert) (a : Nat)
    (h0 : (cert.st 0).c=phase612 a) (t : Nat) :
    (cert.st (t%cert.P)).c=phase612 (a+t) := by
  induction t with
  | zero => simpa only [Nat.zero_mod,Nat.add_zero] using h0
  | succ t ih =>
      have hh:=(hv.2 (t%cert.P) (Nat.mod_lt _ hv.1)).2.2.2.2.1
      rw [ih,phase612_step] at hh
      have hi : ((t%cert.P)+1)%cert.P=(t+1)%cert.P := by simp [Nat.add_mod]
      rw [hi] at hh
      simpa only [Nat.add_assoc] using hh.symm

theorem source_phase_offset (cert : Certificate)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12) :
    ∃ a,(cert.st 0).c=phase612 a := by
  rcases h0 with h0|h0
  · exact ⟨0,by simpa [phase612] using h0⟩
  · exact ⟨1,by simpa [phase612] using h0⟩

theorem certificate_612_period_even (cert : Certificate) (hv : Valid cert)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12) : cert.P%2=0 := by
  obtain ⟨a,ha⟩:=source_phase_offset cert h0
  have hh:=certificate_phase_sequence cert hv a ha cert.P
  rw [Nat.mod_self,ha] at hh
  have hm:=phase612_injective_mod a (a+cert.P) hh
  omega

theorem certificate_phase_pairs (cert : Certificate) (hv : Valid cert)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12) (k : Nat) :
    ∃ d,(d=6 ∨ d=12) ∧ ∀ j,(cert.st ((k+2*j)%cert.P)).c=d ∧
      (cert.st ((k+2*j+1)%cert.P)).c=18-d := by
  obtain ⟨a,ha⟩:=source_phase_offset cert h0
  refine ⟨phase612 (a+k),phase612_values _,?_⟩
  intro j
  rw [certificate_phase_sequence cert hv a ha,certificate_phase_sequence cert hv a ha]
  have he : a+(k+2*j)=(a+k)+2*j := by omega
  have ho : a+(k+2*j+1)=(a+k+1)+2*j := by omega
  rw [he,ho,phase612_even_stride,phase612_even_stride,phase612_complement]
  exact ⟨rfl,rfl⟩

end PaperSaturated612

#print axioms PaperSaturated612.saturated_clock_profile
#print axioms PaperSaturated612.saturated_shifted_clock
#print axioms PaperSaturated612.certificate_phase_sequence
#print axioms PaperSaturated612.certificate_612_period_even
#print axioms PaperSaturated612.certificate_phase_pairs
