// Pure V8 reproduction. Supply exact UTF8 text bodies from this packet.
// Does not invoke Lean, a compiler, a checker, a host, a provider, or a ref.
function reproduceW14ConsumerReview(inputText, checkerText, expectedResultText) {
  const input = JSON.parse(inputText);
  const actual = new Function("INPUT", checkerText)(input);
  const expected = JSON.parse(expectedResultText);
  if (JSON.stringify(actual) !== JSON.stringify(expected)) {
    throw new Error("Exact result mismatch");
  }
  if (actual.checks.failed !== 0) throw new Error("Source review checks failed");
  return actual;
}
return reproduceW14ConsumerReview;

