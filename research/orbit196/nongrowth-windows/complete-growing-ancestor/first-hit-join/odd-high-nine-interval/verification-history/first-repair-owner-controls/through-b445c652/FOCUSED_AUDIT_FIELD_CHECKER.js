function verifyAuditAuthorityField(manifest,publishedAudit) {
  const actual=manifest.source_authority.full_literal_audit;
  const expected=publishedAudit.pin;
  return {name:"Whole metadata repeats exact current source authority: corrected full_literal_audit selector",pass:JSON.stringify(actual)===JSON.stringify(expected),actual_field:"source_authority.full_literal_audit",candidate_changed:false};
}
