// Pure verification of ordinary source records. No network or collector invocation.
function reproduce(hashUtilitiesText, gitIntegrityText, verifierText, inputsText) {
  const load = key => {
    if (key !== "RootRecoveryUtilitiesSource") throw new Error("Unexpected utility lookup");
    return hashUtilitiesText;
  };
  const H = eval(hashUtilitiesText);
  const G = eval(gitIntegrityText);
  const verify = eval("(" + verifierText + ")");
  const result = verify(JSON.parse(inputsText), H, G);
  if (result.failed !== 0 || result.status !== "PASS") throw new Error("Verification failed");
  return result;
}
