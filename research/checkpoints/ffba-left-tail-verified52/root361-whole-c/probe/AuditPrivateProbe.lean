import FFBAPrivateAuditProbe
import Lean.Elab.Print
import Lean.PrivateName

macro "ffba_probe_outer_audit" : command => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `FFBAPrivateAuditProbe `FFBAPrivateAuditProbeNS.outerValue)
  `(#print axioms $id:ident)
ffba_probe_outer_audit

macro "ffba_probe_nested_audit" : command => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `FFBAPrivateAuditProbe `FFBAPrivateAuditProbeNS.Inner.nestedValue)
  `(#print axioms $id:ident)
ffba_probe_nested_audit
