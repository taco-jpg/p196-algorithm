function buildAudit(p) {
  return p.header+p.assertions+"\n"+p.bodyChecks+"\n"+p.prints;
}
