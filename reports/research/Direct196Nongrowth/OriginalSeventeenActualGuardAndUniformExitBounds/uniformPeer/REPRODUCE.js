function reproduceIncomingNineUniform(inputRaw, checkerRaw) {
  const input = JSON.parse(inputRaw);
  const { H } = new Function(input.hashAndParser + ";return {H};")();
  if (H.textPin(inputRaw).git_blob !== "8c22227f44105f221b6840db707347ab1a77e682") throw Error("input identity");
  if (H.textPin(checkerRaw).git_blob !== "9ede86e252d9c6ea763430aa0f0872c72a33a228") throw Error("checker identity");
  const report = new Function(checkerRaw + ";return inspectIncomingNine;")()(input);
  const raw = JSON.stringify(report, null, 2) + "\n";
  if (H.textPin(raw).git_blob !== "d02b35003571fea9f93028ce7063a90069c0ca52") throw Error("report identity");
  return raw;
}
