function reproduceReview(inputRaw, checkerRaw) {
  return new Function(checkerRaw + "\n;return verify;")()(JSON.parse(inputRaw));
}
