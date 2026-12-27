export function applyTextRegions(text, regions, reverse = false) {
  const ordered = reverse ? [...regions].reverse() : regions;
  for (const region of ordered) {
    const before = reverse ? region.after : region.before;
    const after = reverse ? region.before : region.after;
    const offset = region.offset_utf16;
    if (text.slice(offset, offset + before.length) !== before) throw new Error("Exact region mismatch: " + region.label);
    text = text.slice(0, offset) + after + text.slice(offset + before.length);
  }
  return text;
}
export function derive({baselineSource, inverse, oldOutputTransport, outputInverse, resultPlans, oldDigest, newDigest}) {
  const source = applyTextRegions(baselineSource, inverse.regions);
  if (applyTextRegions(source, inverse.regions, true) !== baselineSource) throw new Error("Whole inverse mismatch");
  const e = outputInverse.edits[0];
  if (oldOutputTransport.slice(e.start_utf16, e.start_utf16 + e.old_text.length) !== oldDigest) throw new Error("Output baseline mismatch");
  const outputTransport = oldOutputTransport.slice(0, e.start_utf16) + newDigest + oldOutputTransport.slice(e.start_utf16 + oldDigest.length);
  const plans = resultPlans.map(text => {
    const plan = JSON.parse(text);
    if (plan.intake_sha256 !== oldDigest || text.split(oldDigest).length !== 2) throw new Error("Result plan mismatch");
    return text.replace(oldDigest, newDigest);
  });
  return {source, outputTransport, plans};
}
