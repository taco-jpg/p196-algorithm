function decodeFull34SavedGzipBodies(pakoSource, capsule, U) {
  const expectedUtility = "1a98d5055b5c8a0c21914c063dfada51e235115f";
  const utilityIdentity = U.rawIdentity(U.utf8Encode(pakoSource, U.LIMITS.logicalBytes));
  if (utilityIdentity.computed_git_blob !== expectedUtility) throw Error("Utility identity mismatch");
  const allowed = [
    "objects/ImportedAudits/SelectedAudit.ilean",
    "objects/ImportedAudits/SelectedAudit.olean",
    "objects/P196/Direct196Nongrowth/HighSeventeenZeroNextNineAllowedRows.ilean",
    "objects/P196/Direct196Nongrowth/HighSeventeenZeroNextNineAllowedRows.olean"
  ].sort();
  if (capsule.actual.git_blob !== "150db269d191f9e42060cda9b236e332b5145537")
    throw Error("Wrong immutable actual capsule");
  const members = capsule.members.filter(m => m.encoding === "gzip_base64").sort((a,b)=>a.path.localeCompare(b.path));
  if (members.length !== 4 || JSON.stringify(members.map(m=>m.path).sort()) !== JSON.stringify(allowed))
    throw Error("Saved binary member set differs");
  const exported = {}, moduleObject = {exports:exported};
  const pako = Function("exports","module","tools","load","store","notify","text","Function",
    "globalThis","self","window","process","require","fetch",
    pakoSource + "\n;return module.exports;")(exported,moduleObject);
  if (typeof pako.Inflate !== "function") throw Error("Missing Inflate export");
  const equalIdentity = (actual, expected) =>
    actual.bytes === expected.bytes && actual.sha256 === expected.sha256 &&
    actual.computed_git_blob === (expected.git_blob || expected.computed_git_blob);
  const output = [];
  let aggregateRawBytes = 0, aggregateCompressedBytes = 0;
  for (const member of members) {
    if (!Number.isSafeInteger(member.identity.bytes) || member.identity.bytes < 1 ||
        member.identity.bytes > 8*1024*1024 || member.body.length > 4*Math.ceil(2*1024*1024/3))
      throw Error("Per-member size cap");
    const compressed = U.decodeCanonicalBase64(member.body);
    if (compressed.length > 2*1024*1024 || compressed[0] !== 31 ||
        compressed[1] !== 139 || compressed[2] !== 8) throw Error("Gzip input cap or header");
    const compressedIdentity = U.rawIdentity(compressed);
    if (!equalIdentity(compressedIdentity, member.compressed_identity)) throw Error("Compressed identity mismatch");
    const chunks = []; let total = 0;
    const inflater = new pako.Inflate({windowBits:31,chunkSize:65536});
    inflater.onData = chunk => {
      total += chunk.length;
      if (total > member.identity.bytes || total > 8*1024*1024)
        throw Error("Decoded output exceeds exact declared size");
      chunks.push(new Uint8Array(chunk));
    };
    const ok = inflater.push(compressed, true);
    if (!ok || inflater.err !== 0 || !inflater.ended || inflater.strm.avail_in !== 0 ||
        total !== member.identity.bytes) throw Error("Incomplete gzip, trailing input, checksum, or length failure");
    const bytes = new Uint8Array(total); let offset = 0;
    for (const chunk of chunks) { bytes.set(chunk,offset); offset += chunk.length; }
    const rawIdentity = U.rawIdentity(bytes);
    if (!equalIdentity(rawIdentity, member.identity)) throw Error("Raw output identity mismatch");
    aggregateRawBytes += total; aggregateCompressedBytes += compressed.length;
    if (aggregateRawBytes > 32*1024*1024 || aggregateCompressedBytes > 8*1024*1024)
      throw Error("Aggregate cap");
    output.push({path:member.path,compressed_identity:compressedIdentity,
      identity:rawIdentity,encoding:"base64",body:U.encodeCanonicalBase64(bytes)});
  }
  return {schema:"p196-full34-four-saved-gzip-bodies-data-v1",
    status:"PASS_EXACT_FOUR_RAW_BINARY_IDENTITIES",utility:utilityIdentity,
    bounds:{members:4,compressed_per_member:2097152,raw_per_member:8388608,
      chunk_bytes:65536,aggregate_raw:33554432,aggregate_compressed:8388608},
    actual:"150db269d191f9e42060cda9b236e332b5145537",
    aggregate_raw_bytes:aggregateRawBytes,aggregate_compressed_bytes:aggregateCompressedBytes,
    members:output,Lean_calls:0,native_calls:0,accepted_parent_replays:0,
    provider_original_intakes:0,selected_source_mutations:0};
}
