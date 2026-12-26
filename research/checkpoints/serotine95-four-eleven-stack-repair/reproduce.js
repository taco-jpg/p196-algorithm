// Portable source/API/static replay only; no Lean or native execution.
function reproduceFourElevenStackRepair(inputJson) {
  const I = typeof inputJson === 'string' ? JSON.parse(inputJson) : inputJson;
  return verifyFourElevenStackRepair(I, makeEvidenceUtilities(), makeStreamingDigests());
}
