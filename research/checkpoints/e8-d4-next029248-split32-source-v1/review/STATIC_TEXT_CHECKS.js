/* Fixed source-text audit. The complete prior6012-check report is preserved separately. */
function checkFixedNext029248(collection, inverses, textPin) {
  if (collection.sources.length !== 160 || collection.source_bytes !== 214752) throw Error("scope");
  const byModule = Object.fromEntries(collection.sources.map(s => [s.module, s]));
  let groups = 0;
  for (const item of inverses.template_derivatives.concat(inverses.original_32_facade_derivatives)) {
    let text = byModule[item.module].text;
    if (textPin(text).git_blob !== item.derived.git_blob) throw Error("full image");
    for (let i = item.groups.length - 1; i >= 0; i--) {
      const g = item.groups[i];
      if (!g.after || text.split(g.after).length - 1 !== g.occurrences) throw Error("reverse count");
      text = text.split(g.after).join(g.before);
      if (textPin(text).git_blob !== g.before_pin.git_blob) throw Error("reverse pin");
      groups++;
    }
    if (textPin(text).git_blob !== item.original.git_blob) throw Error("full inverse");
  }
  if (groups !== 736) throw Error("fixed736 groups");
  const children = collection.sources.filter(s => s.range.count === 32);
  if (children.length !== 128) throw Error("fixed128 children");
  children.forEach((s,i) => {
    if (s.range.start !== 29248 + 32*i || s.range.end_exclusive !== 29280 + 32*i) throw Error("partition");
  });
  return { sources: 160, source_bytes: 214752, exact_inverse_groups: 736,
           unique_source_indices: 4096, interval: [29248,33344],
           predicate_evaluations: 0, compiler_invocations: 0 };
}
