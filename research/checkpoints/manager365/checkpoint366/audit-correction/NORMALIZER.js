return function normalizeAuditImports(text, mask) {
  if (mask.length !== text.length) throw new Error("mask length mismatch");
  const spans = [...mask.matchAll(/^import[ \t]+[^\r\n]*(?:\r?\n|$)/gm)].map(m => ({
    offset: m.index, text: text.slice(m.index, m.index + m[0].length)
  }));
  const lines = [], seen = new Set();
  for (const span of spans) {
    const line = span.text.replace(/\r?\n$/, "");
    if (!seen.has(line)) { seen.add(line); lines.push(line); }
  }
  const header = lines.join("\n") + (lines.length ? "\n" : "");
  let remainder = text;
  for (const span of [...spans].reverse())
    remainder = remainder.slice(0, span.offset) + remainder.slice(span.offset + span.text.length);
  const body = header + remainder;
  let inverse = body.slice(header.length);
  for (const span of spans)
    inverse = inverse.slice(0, span.offset) + span.text + inverse.slice(span.offset);
  if (inverse !== text) throw new Error("inverse mismatch");
  return { body, header, spans, import_count: spans.length, unique_import_count: lines.length };
};
