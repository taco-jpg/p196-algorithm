function reproduceEvenExitReview(rawByGitBlob, bindings) {
  const utilityRaw = rawByGitBlob[bindings.utilities.git_blob];
  if (typeof utilityRaw !== "string") throw Error("Missing exact hash/parser utility");
  const {H} = new Function(utilityRaw + ";return {H};")();
  const exact = (raw,p,label) => {
    if (typeof raw !== "string") throw Error("Missing " + label);
    const a = H.textPin(raw);
    for (const k of ["bytes","sha256","git_blob"]) if (a[k] !== p[k]) throw Error("Identity mismatch: " + label + " " + k);
    return raw;
  };
  exact(utilityRaw,bindings.utilities,"utility");
  const manifest = JSON.parse(exact(rawByGitBlob[bindings.inputManifest.git_blob],bindings.inputManifest,"input manifest"));
  const inputRaw = manifest.parts.map(p => exact(rawByGitBlob[p.git_blob],p,p.path)).join("");
  exact(inputRaw,manifest.wholeComputed,"reconstructed full input");
  const checkerRaw = exact(rawByGitBlob[bindings.checker.git_blob],bindings.checker,"selected checker");
  const input = JSON.parse(inputRaw);
  const report = new Function(checkerRaw + ";return inspectEvenExitReturn;")()(input);
  const reportRaw = JSON.stringify(report,null,2) + "\n";
  exact(reportRaw,bindings.expectedReport,"complete deterministic report");
  return {report,reportRaw,pin:H.textPin(reportRaw),nativeInvocations:0,oldSuiteInvocations:0};
}
