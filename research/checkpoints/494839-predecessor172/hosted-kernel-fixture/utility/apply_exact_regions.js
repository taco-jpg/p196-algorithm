function applyExactFixtureRegions(source, operations, inverse) {
  const edits = inverse ? [...operations].reverse() : operations;
  let result = source;
  for (const edit of edits) {
    const before = inverse ? edit.new : edit.old;
    const after = inverse ? edit.old : edit.new;
    if (result.split(before).length !== 2) throw Error("Expected one complete fixture region");
    result = result.replace(before, after);
  }
  return result;
}
