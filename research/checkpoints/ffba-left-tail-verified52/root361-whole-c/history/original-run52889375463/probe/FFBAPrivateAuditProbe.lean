import Lean

namespace FFBAPrivateAuditProbeNS

private def outerValue : Nat := 7
#print axioms outerValue

namespace Inner
private def nestedValue : Nat := 9
#print axioms nestedValue
end Inner

end FFBAPrivateAuditProbeNS
