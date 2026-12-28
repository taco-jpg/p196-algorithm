function reproduceCorrectedGrowthImageReview(files) {
  const input = JSON.parse(files["review/INPUT.json"]);
  const { H } = new Function(input.hashAndParser + ";return{H};")();
  const checker = files["review/CHECKER.js"];
  if (H.textPin(checker).git_blob !== "14be65aa25f255d96746358866e17b6e17ead110") throw Error("checker identity");
  if (H.textPin(files["review/INPUT.json"]).git_blob !== "26b166e882511055441ce6d48135552c44319459") throw Error("input identity");
  const review = new Function(checker + ";return reviewCorrectedGrowthImage;")();
  const result = review(input);
  const raw = JSON.stringify(result, null, 2) + "\n";
  if (raw !== files["review/REPORT.json"]) throw Error("whole report mismatch");
  return { status: result.status, checks: result.checks, findings: result.findings.length, report: H.textPin(raw), native: 0 };
}
