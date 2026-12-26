import P196.Periodic.ReturnConstraints.Saturated612.Strip

/-! REPORT_218 section2: original checker acceptance in the 6/12 phase
family forces strict overflow density below one half, without any cap. -/

namespace PaperSaturated612

open Agent109 Agent109.Cert Agent110.Accounting Agent110.CarryBudget

theorem checked_strict_clock_bound (cert : Certificate) (hc : check cert=true)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12) :
    2*totalGam cert<(cert.P:Int) := by
  have hv:=check_sound cert hc
  obtain ⟨H,M,ha⟩:=P196.Certificates.Returns.CertificateToLychrel.Admissibility.automatic_admissibility cert hc
  have hb:=(certificate_carry_budget cert hv H M ha).2.1
  have hg:=Agent110.Consequences.totalGam_eq_carryCount cert
  have hn : 2*totalGam cert≠(cert.P:Int) := fun he=>saturated_612_impossible cert hc h0 he
  omega

theorem checked_integral_clock_bound (cert : Certificate) (hc : check cert=true)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12) :
    cert.P%2=0 ∧ 2*totalGam cert≤(cert.P:Int)-2 ∧ 2*carryCount cert≤cert.P-2 := by
  have hv:=check_sound cert hc
  have hp:=certificate_612_period_even cert hv h0
  have hb:=checked_strict_clock_bound cert hc h0
  have hg:=Agent110.Consequences.totalGam_eq_carryCount cert
  exact ⟨hp,by omega,by omega⟩

theorem saturated_612_rejected (cert : Certificate)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12)
    (hsat : 2*totalGam cert=(cert.P:Int)) : check cert=false := by
  cases hc : check cert with
  | false => rfl
  | true => exact False.elim (saturated_612_impossible cert hc h0 hsat)

end PaperSaturated612

#print axioms PaperSaturated612.checked_strict_clock_bound
#print axioms PaperSaturated612.checked_integral_clock_bound
#print axioms PaperSaturated612.saturated_612_rejected
