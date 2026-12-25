async function consumeOneOriginalChunk(kind, tools, load, store) {
  if (kind !== "zip" && kind !== "object") throw Error("STREAM_KIND");
  const key = "q9OriginalIntake_" + kind + "State";
  const state = load(key);
  if (!state || state.finished) throw Error("NO_UNFINISHED_STREAM");
  const part = state.expected.chunks[state.next_index];
  if (!part) throw Error("NO_NEXT_PART");
  const D = new Function(load("q9CustodyReview_stream") + "\nreturn makeStreamingDigests();")();
  const A = new Function("D", load("q9CustodyReview_integrity") + "\nreturn makeQ9ChunkIntake(D);")(D);
  const decode = new Function(load("q9OriginalIntake_decoderSource") + "\nreturn decodeBase64Strict;")();
  store("q9OriginalIntake_binaryGetCount", load("q9OriginalIntake_binaryGetCount") + 1);
  const response = await tools.mcp__codex_apps__github_fetch_file({
    repository_full_name: "taco-jpg/p196-algorithm",
    ref: load("q9OriginalIntake_carrier"),
    path: load("q9OriginalIntake_prefix") + "/" + part.path,
    encoding: "base64"
  });
  if (response.isError) throw Error("ORIGINAL_CHUNK_GET_FAILED: " + JSON.stringify(response));
  const blob = response.structuredContent;
  if (blob.sha !== part.git_blob || blob.encoding !== "base64")
    throw Error("ORIGINAL_BLOB_METADATA");
  const bytes = decode(blob.content, part.bytes);
  const receipt = A.append(state, bytes);
  const records = load("q9OriginalIntake_chunkReceipts");
  records.push({kind, ...receipt});
  store(key, state);
  store("q9OriginalIntake_chunkReceipts", records);
  const checkpoint = {
    schema: "p196-q9-original-intake-stream-checkpoint-v1",
    status: "IN_PROGRESS",
    carrier: load("q9OriginalIntake_carrier"),
    zip_state: load("q9OriginalIntake_zipState"),
    object_state: load("q9OriginalIntake_objectState"),
    chunk_receipts: records,
    raw_git_chunk_GETs: load("q9OriginalIntake_binaryGetCount"),
    last_completed_chunk: {kind, index: receipt.index, git_blob: receipt.git_blob},
    retained_raw_chunks: 0,
    mathematical_acceptance: null
  };
  const content = JSON.stringify(checkpoint, null, 2) + "\n";
  store("q9OriginalIntake_checkpoint", checkpoint);
  const saved = await tools.mcp__codex_apps__github_update_file({
    repository_full_name: "taco-jpg/p196-algorithm",
    branch: "research/serotine126-separated-copy-lift-20261224",
    path: load("q9OriginalIntake_checkpointPath"),
    sha: load("q9OriginalIntake_checkpointBlob"),
    content,
    message: "Checkpoint original Q9 " + kind + " bytes through part " + receipt.index
  });
  if (saved.isError) throw Error("DIGEST_CHECKPOINT_PUBLICATION_FAILED: " + JSON.stringify(saved));
  store("q9OriginalIntake_checkpointBlob", saved.structuredContent.content_sha);
  store("q9OriginalIntake_lastCommit", saved.structuredContent.commit_sha);
  return {kind, index: receipt.index, bytes: receipt.bytes, cumulative_bytes: state.bytes,
    complete_parts: state.next_index, total_parts: state.expected.chunks.length,
    checkpoint_commit: saved.structuredContent.commit_sha};
}
