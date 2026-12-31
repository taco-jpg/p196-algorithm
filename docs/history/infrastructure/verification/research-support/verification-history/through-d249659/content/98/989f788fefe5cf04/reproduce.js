// Pure source/metadata reproduction; no Lean, host, objects or refs.
function reproduceW14Integration(inputText, checkerText, expectedResultText) {
  const input = JSON.parse(inputText);
  const actual = new Function("INPUT", checkerText)(input);
  const expected = JSON.parse(expectedResultText);
  if (JSON.stringify(actual) !== JSON.stringify(expected)) throw new Error("Exact result mismatch");
  if (actual.checks.failed !== 0) throw new Error("Review check failure");
  return actual;
}
return reproduceW14Integration;

