async function reproduce(fetchRaw) {
  const code = await fetchRaw("d6e840ac59911e7cb1c568cf534e995565daf583");
  const manifest = JSON.parse(await fetchRaw("4c2133e794813cf9ccc4380a42ed6b97ce509db3"));
  const {U} = new Function(code + "\nreturn {U};")();
  const pieces = [];
  for (const p of manifest.parts) {
    const raw = await fetchRaw(p.git_blob);
    const actual = U.pin(raw);
    if (actual.git_blob !== p.git_blob || actual.sha256 !== p.sha256 || actual.bytes !== p.bytes) throw Error("Part mismatch");
    pieces.push(raw);
  }
  const complete = pieces.join("");
  const actual = U.pin(complete);
  for (const k of ["git_blob","sha256","bytes"]) if (actual[k] !== manifest.target[k]) throw Error("Complete input mismatch");
  const review = new Function(code + "\nreturn reviewTwelveEightChain;")();
  const report = JSON.stringify(review(JSON.parse(complete)), null, 2) + "\n";
  if (U.pin(report).git_blob !== "ec7e99a4f604918e1901b4f40b498fb9fb6cf2ef") throw Error("Report mismatch");
  return report;
}
