function reproduceSevenSixNine(files) {
  const D=Function(files["utilities/streaming_digests.js"]+";return makeStreamingDigests();")();
  const H=Function("D",files["utilities/hash_text.js"]+";return hashText;")(D);
  const P=Function(files["utilities/lean_parser.js"]+";return {declarations,explicitArguments,auditExamples};")();
  const verify=Function(files["check_source.js"]+";return verifySevenSixNinePacket;")();
  return verify(JSON.parse(files["AUTHOR_INPUTS.json"]),H,P);
}
