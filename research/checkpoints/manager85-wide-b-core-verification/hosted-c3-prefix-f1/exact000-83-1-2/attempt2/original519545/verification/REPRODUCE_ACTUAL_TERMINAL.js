async function reproduceStoredExact000(readText, H, canonical, options) {
  if (!options || options.replayOriginalDataAudit !== true) throw Error("Explicit DATA-audit replay required; the original root invocation is already spent.");
  async function checked(p) {
    const b = await readText(p.git_blob);
    if (typeof b !== "string" || H.utf8(b).length !== p.bytes || H.sha256(b) !== p.sha256 || H.gitBlob(b) !== p.git_blob) throw Error("Immutable input mismatch: " + p.git_blob);
    return b;
  }
  const input = JSON.parse(await checked({git_blob:"7f24406abf4ef2e32dc06d1933cb878ced68b9b8",bytes:78710,sha256:"e7e2add61b7799a5819bc3340b04bab88f86d22e6020e8b056b3ae9364d81ada"}));
  const index = JSON.parse(await checked({git_blob:"5962d3f6144d5cd53432ab925997df134dd9a94f",bytes:3047,sha256:"d6b6b14c76344fdb99ea73694b94fbf53a92531177921778a887cb6c32d1c28c"}));
  let joined = "";
  for (const p of index.parts) joined += await checked(p);
  if (H.utf8(joined).length !== index.whole.bytes || H.sha256(joined) !== index.whole.sha256 || H.gitBlob(joined) !== index.whole.git_blob) throw Error("Complete frozen preparation mismatch");
  const prep = JSON.parse(joined), delta = input.exact_binding_delta;
  const f = prep.files.find(x => x.path === delta.path);
  if (canonical(f) !== canonical(delta.before)) throw Error("Binding preimage differs");
  Object.assign(f, delta.after);
  const frames = [];
  for (const p of input.frames) {
    let body;
    if (p.git_blob === input.readiness_reassembly.joined_git_blob) {
      body = "";
      for (const part of input.readiness_reassembly.source_parts) body += await checked(part);
      if (H.utf8(body).length !== p.bytes || H.sha256(body) !== p.sha256 || H.gitBlob(body) !== p.git_blob) throw Error("Lossless original readiness differs");
    } else body = await checked(p);
    frames.push({label:p.label,utf8:body,bytes:p.bytes,sha256:p.sha256});
  }
  const actual = {...input.actual_small_fields, frames};
  const entry = prep.files.find(x => x.path === "audit/reproduce.js");
  const run = Function(entry.body + "\nreturn reproducePrefix83TerminalIntake;")();
  const result = run(prep, actual);
  const expected = await checked({git_blob:"789ff10aa66d081c5b63fcfeab7d0ec69e0a3ed7",bytes:84518,sha256:"4a8030e2f5fb84df4326997d67870868b9dfcbe60bb2c88bea4783df5e32860f"});
  if (canonical(result) !== expected) throw Error("Replay differs from the preserved original failed result");
  return result;
}
