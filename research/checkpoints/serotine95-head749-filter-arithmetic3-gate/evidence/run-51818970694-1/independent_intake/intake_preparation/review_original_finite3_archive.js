function reviewOriginalFiniteThreeArchive(chunkBodies, cfg, U, gitBlob, pako) {
  const checks = [];
  function check(id, ok, details) {
    checks.push({id, status: ok ? "PASS" : "FAIL", details});
    if (!ok) throw Object.assign(new Error(id), {checks});
  }
  check("archive_size_cap", cfg.chunks.bytes <= 64 * 1024 * 1024, cfg.chunks.bytes);
  check("four_exact_chunks", chunkBodies.length === 4 && cfg.chunks.chunks.length === 4, chunkBodies.length);
  const raw = new Uint8Array(cfg.chunks.bytes);
  let offset = 0;
  for (let i = 0; i < chunkBodies.length; i++) {
    const part = U.b64decode(chunkBodies[i]), pin = cfg.chunks.chunks[i];
    check("chunk_extent_" + i, pin.index === i && pin.offset === offset && part.length === pin.bytes, {offset, bytes:part.length});
    raw.set(part, offset);
    offset += part.length;
  }
  check("archive_complete", offset === raw.length, offset);
  const archive = {bytes:raw.length, sha256:U.sha256(raw), git_blob:gitBlob(raw)};
  check("archive_sha256", archive.sha256 === cfg.chunks.sha256 && archive.sha256 === cfg.expected.artifact_sha256, archive.sha256);
  check("archive_git_blob", archive.git_blob === cfg.chunks.original_zip_git_blob, archive.git_blob);
  check("archive_bytes", archive.bytes === cfg.expected.artifact_bytes, archive.bytes);
  const index = U.indexZip(raw);
  check("member_cap", index.count <= 240, index.count);
  check("uncompressed_cap", index.uncompressed_bytes <= 256 * 1024 * 1024, index.uncompressed_bytes);
  check("member_count", index.count === cfg.members.member_count && index.count === cfg.receipt.original_member_count, index.count);
  check("member_paths", JSON.stringify(index.entries.map(x=>x.path).sort()) === JSON.stringify(Object.keys(cfg.members.members).sort()), index.count);
  check("original_uncompressed_bytes", index.uncompressed_bytes === cfg.members.uncompressed_bytes, index.uncompressed_bytes);
  const texts = {}, observations = {};
  for (const e of index.entries) {
    const pin = cfg.members.members[e.path];
    check("entry_metadata:" + e.path, e.bytes === pin.bytes && e.compressed_bytes === pin.compressed_bytes && e.method === pin.compression && e.crc32 === pin.crc32, e);
    check("member_size_cap:" + e.path, e.bytes <= 64 * 1024 * 1024, e.bytes);
    const compressed = raw.subarray(e.data_offset, e.data_offset + e.compressed_bytes);
    let body;
    if (e.method === 0) body = compressed;
    else {
      const inflator = new pako.Inflate({raw:true, chunkSize:65536});
      const parts = [];
      let length = 0;
      inflator.onData = part => {
        length += part.length;
        if (length > e.bytes || length > 64 * 1024 * 1024) throw new Error("Inflation exceeds declared size: " + e.path);
        parts.push(part);
      };
      inflator.push(compressed, true);
      check("inflate_complete:" + e.path, !inflator.err && inflator.ended && length === e.bytes, {error:inflator.err, length});
      body = new Uint8Array(length);
      let p = 0;
      for (const part of parts) {body.set(part,p);p += part.length;}
    }
    const observed = {bytes:body.length, crc32:U.crc32(body).toString(16).padStart(8,"0"), sha256:U.sha256(body), git_blob:gitBlob(body)};
    check("original_member_hashes:" + e.path, observed.bytes === pin.bytes && observed.crc32 === pin.crc32 && observed.sha256 === pin.sha256 && observed.git_blob === pin.git_blob, observed);
    const file = cfg.files.files[pin.carrier_path];
    check("carrier_member_binding:" + e.path, !!file && file.bytes === observed.bytes && file.sha256 === observed.sha256 && file.git_blob === observed.git_blob, {carrier_path:pin.carrier_path});
    observations[e.path] = {...observed, carrier_path:pin.carrier_path, compressed_bytes:e.compressed_bytes, compression:e.method};
    if (/\.(json|lean|txt|py|md|log|yml|yaml|trace)$/.test(e.path)) {
      const text = U.utf8decode(body);
      check("text_roundtrip:" + e.path, U.sha256(U.utf8encode(text)) === observed.sha256, observed.sha256);
      texts[e.path] = text;
    }
  }
  return {schema:"p196-finite-three-original-zip-member-intake-v1", status:"PASS", checks_failed:0, archive, index, observations, texts, checks, stage:"ARCHIVE_MEMBER_BYTES_VERIFIED_NATIVE_PROGRESS_PENDING", original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS", mathematical_acceptance:null};
}