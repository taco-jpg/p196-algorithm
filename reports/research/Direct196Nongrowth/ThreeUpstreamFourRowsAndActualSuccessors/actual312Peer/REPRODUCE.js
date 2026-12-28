async function reproduceActualThreeFollowing24(readBlob, sha256GitPin) {
  const code = await readBlob("4580e4bf2ee5898ae0ea0ddba5818ddc75a11de7");
  const manifest = JSON.parse(await readBlob("d47f6c52fe41af7ae93813b348778d8ca4f58d32"));
  const bodies = [];
  for (const part of manifest.parts) {
    const raw = await readBlob(part.pin.git_blob);
    const pin = sha256GitPin(raw);
    for (const key of ["bytes","sha256","git_blob"]) if (pin[key] !== part.pin[key]) throw Error("input part mismatch");
    bodies.push(raw);
  }
  const rawInput = bodies.join("");
  const inputPin = sha256GitPin(rawInput);
  for (const key of ["bytes","sha256","git_blob"]) if (inputPin[key] !== manifest.whole[key]) throw Error("whole input mismatch");
  if (sha256GitPin(code).git_blob !== "4580e4bf2ee5898ae0ea0ddba5818ddc75a11de7") throw Error("checker mismatch");
  const review = new Function(code + "\nreturn reviewActualThreeFollowing24;")();
  return JSON.stringify(review(JSON.parse(rawInput)), null, 2) + "\n";
}
