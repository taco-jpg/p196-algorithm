function repairUnusedPrivateBinder(source) {
  const marker = "private theorem growing_s_second\n";
  const start = source.indexOf(marker);
  if (start < 0 || source.indexOf(marker, start + 1) >= 0) throw Error("Unique helper required");
  const end = source.indexOf("\nprivate ", start + 1);
  if (end < 0) throw Error("Next declaration required");
  const block = source.slice(start, end), oldName = "(ha : a ≤ 1)", newName = "(_ha : a ≤ 1)";
  if (block.split(oldName).length !== 2) throw Error("Unique private binder required");
  const afterBlock = block.replace(oldName, newName);
  const result = source.slice(0, start) + afterBlock + source.slice(end);
  if (result.slice(0, start) + block + result.slice(start + afterBlock.length) !== source) throw Error("Inverse mismatch");
  return result;
}
