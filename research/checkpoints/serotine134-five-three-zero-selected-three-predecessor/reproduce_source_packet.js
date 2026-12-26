function reproduceSourcePacket(files) {
  function get(name) { if(typeof files[name]!=="string") throw Error("Missing text "+name); return files[name]; }
  const D=Function(get("utilities/streaming_digests.js")+";return makeStreamingDigests();")();
  const hash=Function("D",get("utilities/hash_text.js")+";return hashText;")(D);
  const parser=Function(get("utilities/lean_parser.js")+";return {declarations,explicitArguments,auditExamples};")();
  const input=JSON.parse(get("AUTHOR_INPUTS.json"));
  const check=Function(get("check_source.js")+";return checkSourcePacket;")();
  const observed=check(input,hash,parser);
  const expected=JSON.parse(get("AUTHOR_CHECKS.json"));
  return {schema:"p196-static-source-reproduction-v1",exact_serialized_result:JSON.stringify(observed)===JSON.stringify(expected),checks_passed:observed.checks_passed,checks_failed:observed.checks_failed,scalar_enumeration_repeated:false,native_invocations:0,validator_or_intake_invocations:0};
}
