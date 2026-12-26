function reproduceOneSevenSixReview(files) {
  const D=Function(files["utilities/streaming_digests.js"]+";return makeStreamingDigests();")();
  const H=Function("D",files["utilities/hash_text.js"]+";return hashText;")(D);
  const P=Function(files["utilities/lean_parser.js"]+";return {declarations,explicitArguments,auditExamples};")();
  const review=Function(files["review_source.js"]+";return reviewOneSevenSix;")();
  return review(JSON.parse(files["REVIEW_INPUTS.json"]),H,P);
}
