function reproduceUniformEven(readUtf8) {
  const code = readUtf8("CHECK.js");
  const api = new Function(code + "\nreturn {H,U,reviewUniformEven};")();
  const manifest = JSON.parse(readUtf8("INPUT_MANIFEST.json"));
  if (api.H.textPin(code).git_blob !== manifest.checker.git_blob) throw Error("Checker identity mismatch");
  const input = manifest.parts.map(part => {
    const raw = readUtf8(part.path);
    if (api.H.textPin(raw).git_blob !== part.git_blob) throw Error("Input part mismatch: " + part.path);
    return raw;
  }).join("");
  if (api.H.textPin(input).git_blob !== manifest.assembled.git_blob) throw Error("Assembled input mismatch");
  return api.U.json(api.reviewUniformEven(JSON.parse(input)));
}
