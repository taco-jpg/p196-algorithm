(function scanPythonBrackets(source) {
  const stack = [], pairs = [], errors = [], skipped = { strings: 0, comments: 0 };
  const matching = { ")": "(", "]": "[", "}": "{" };
  const lineAt = pos => source.slice(0, pos).split("\n").length;
  let i = 0;
  while (i < source.length) {
    const c = source[i];
    if (c === "#") {
      skipped.comments++;
      const end = source.indexOf("\n", i);
      i = end < 0 ? source.length : end + 1;
      continue;
    }
    if (c === "'" || c === '"') {
      const start = i, triple = source.slice(i, i + 3) === c.repeat(3);
      const quote = triple ? c.repeat(3) : c;
      skipped.strings++; i += quote.length;
      let closed = false;
      while (i < source.length) {
        if (source[i] === "\\") { i += 2; continue; }
        if (source.slice(i, i + quote.length) === quote) {
          i += quote.length; closed = true; break;
        }
        if (!triple && source[i] === "\n") break;
        i++;
      }
      if (!closed) errors.push({kind: "unterminated_string", offset: start, line: lineAt(start)});
      continue;
    }
    if ("([{".includes(c)) stack.push({char: c, offset: i});
    else if (Object.hasOwn(matching, c)) {
      const top = stack.at(-1);
      if (!top || top.char !== matching[c]) {
        errors.push({kind: "unmatched_closing_bracket", char: c, offset: i, line: lineAt(i),
          expected_open: matching[c], actual_open: top?.char ?? null});
      } else {
        stack.pop(); pairs.push({open: top.offset, close: i, kind: top.char + c});
      }
    }
    i++;
  }
  for (const open of stack) errors.push({kind: "unclosed_opening_bracket",
    char: open.char, offset: open.offset, line: lineAt(open.offset)});
  return {balanced: errors.length === 0, errors, matched_pairs: pairs.length, pairs, skipped};
})
