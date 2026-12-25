function verifyFifthControllerDelta(baseline, corrected, delta, originalF141, firstCandidate) {
  function require(condition, message) {
    if (!condition) throw new Error(message);
  }
  function positions(text, needle) {
    const out = [];
    let offset = 0;
    while ((offset = text.indexOf(needle, offset)) >= 0) {
      out.push(offset);
      offset += needle.length;
    }
    return out;
  }
  require(baseline === originalF141, "Baseline differs from actual original f141 bytes");
  let current = baseline;
  const patches = [];
  for (const [index, patch] of delta.patches.entries()) {
    const found = positions(current, patch.before);
    require(JSON.stringify(found) === JSON.stringify(patch.before_positions),
      "Unexpected before positions at patch " + (index + 1));
    require(found.length === patch.count, "Unexpected occurrence count");
    const expectedAfter = found.map((p, i) =>
      p + i * (patch.after.length - patch.before.length));
    require(JSON.stringify(expectedAfter) === JSON.stringify(patch.after_positions),
      "Unexpected after positions");
    for (const p of [...found].reverse()) {
      current = current.slice(0, p) + patch.after +
        current.slice(p + patch.before.length);
    }
    for (const p of patch.after_positions) {
      require(current.slice(p, p + patch.after.length) === patch.after,
        "Replacement bytes mismatch");
    }
    patches.push({ index: index + 1, occurrences: patch.count });
  }
  require(current === corrected, "Forward reconstruction differs");
  for (const patch of [...delta.patches].reverse()) {
    for (const p of [...patch.after_positions].reverse()) {
      require(current.slice(p, p + patch.after.length) === patch.after,
        "Inverse source bytes mismatch");
      current = current.slice(0, p) + patch.before +
        current.slice(p + patch.after.length);
    }
  }
  require(current === baseline, "Inverse reconstruction differs");
  require(firstCandidate.replace("for index in range(1,2):",
    "for index in range(1,3):") === corrected,
    "Final collector correction changes more than the intended character");
  return {
    status: "EXACT_BYTE_DELTA_PASS_NO_NATIVE_EXECUTION",
    patches: patches.length,
    occurrences: patches.reduce((sum, p) => sum + p.occurrences, 0),
    forward_reconstruction_exact: true,
    inverse_reconstruction_exact: true,
    original_f141_equal: true,
    collector_correction_exact: true,
    per_patch: patches
  };
}
