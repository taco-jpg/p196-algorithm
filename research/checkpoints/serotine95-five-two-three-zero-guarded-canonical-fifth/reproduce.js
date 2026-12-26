// Portable pure-JS source/static recovery, not Lean compilation.
// Load evidence_utilities.js and verify_source_packet.js in one JS scope.
function reproduceGuardedCanonicalFifth(inputJson) {
  const inputs = typeof inputJson === "string" ? JSON.parse(inputJson) : inputJson;
  return verifyGuardedCanonicalFifth(inputs, makeEvidenceUtilities(), makeStreamingDigests());
}
