function verifyRaw3Archive(zip, index, originalMap, carrierFiles, U, gitBlob, inflateRaw) {
  const checks = [], records = [], texts = {};
  const C = (name, pass) => { checks.push({name, pass:!!pass}); if (!pass) throw Error(name); };
  C("original ZIP/member map exact count", index.count === 174 && originalMap.member_count === 174 && Object.keys(originalMap.members).length === 174);
  C("original ZIP decompressed limit", index.uncompressed_bytes === originalMap.uncompressed_bytes && index.uncompressed_bytes <= 268435456);
  C("complete original path set", JSON.stringify(index.entries.map(e=>e.path).sort()) === JSON.stringify(Object.keys(originalMap.members).sort()));
  for (const e of index.entries) {
    const pin = originalMap.members[e.path], carrier = carrierFiles[pin.carrier_path];
    C(e.path+" original ZIP metadata", e.bytes === pin.bytes && e.compressed_bytes === pin.compressed_bytes && e.method === pin.compression && e.crc32 === pin.crc32 && e.bytes <= 67108864);
    const compressed = zip.subarray(e.data_offset,e.data_offset+e.compressed_bytes);
    const body = e.method === 0 ? compressed : inflateRaw(compressed);
    const actual = {path:e.path,bytes:body.length,sha256:U.sha256(body),crc32:U.crc32(body).toString(16).padStart(8,"0"),git_blob:gitBlob(body),carrier_path:pin.carrier_path,verified:true};
    C(e.path+" exact original payload", actual.bytes === pin.bytes && actual.sha256 === pin.sha256 && actual.crc32 === pin.crc32 && actual.git_blob === pin.git_blob);
    C(e.path+" exact carrier file identity", !!carrier && carrier.bytes === actual.bytes && carrier.sha256 === actual.sha256 && carrier.git_blob === actual.git_blob);
    records.push(actual);
    if (body.length <= 300000 && /\.(?:json|log|py|txt|lean|md|yml)$/.test(e.path)) texts[e.path] = U.utf8decode(body);
  }
  const manifest = JSON.parse(texts["artifact-bindings.json"]);
  return {checks,records,texts,manifest};
}