import P196.UniformCapLeftTailDynamics.DomainCertificate
import P196.UniformLeftTemporal.Returning

/-! Select the existing checked phase-two and phase-three last domains.

Resource split of source8026530e after its compiler reached the1200-second
wall limit with no diagnostic. Statements and proof bodies are unchanged;
three former private helpers use RootThirdInternal for cross-module reuse.
Compilation and official replay of this split remain pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace RootThirdInternal

theorem actual_opening_last_domains (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) :
    (tail0 (Q 2)=8 ∨ tail0 (Q 2)=17) ∧
    (tail0 (Q 3)=12 ∨ tail0 (Q 3)=16) := by
  have h2 := UniformCapLeftTailDomains.returning_left_domain
    ⟨0,by decide⟩ Q h ⟨2,by decide⟩
  have h3 := UniformCapLeftTailDomains.returning_left_domain
    ⟨0,by decide⟩ Q h ⟨3,by decide⟩
  have hd2 : UniformCapLeftTailDomains.admissibleLast 0 2=[8,17] := by
    decide +kernel
  have hd3 : UniformCapLeftTailDomains.admissibleLast 0 3=[12,16] := by
    decide +kernel
  change tail0 (Q 2)∈UniformCapLeftTailDomains.admissibleLast 0 2 at h2
  change tail0 (Q 3)∈UniformCapLeftTailDomains.admissibleLast 0 3 at h3
  rw [hd2] at h2
  rw [hd3] at h3
  exact ⟨by simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using h2,
    by simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using h3⟩

end RootThirdInternal

#print axioms RootThirdInternal.actual_opening_last_domains
end UniformCapLeftTailDynamics
