function reproduceTwoNineAuthorChecks(files) {
  const D=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
  const pin=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(D);
  const parse=new Function(files["declarations.js"]+"\nreturn declarations;")();
  const verify=new Function(files["verify_source.js"]+"\nreturn checkTwoNineSource;")();
  return verify(JSON.parse(files["AUTHOR_INPUTS.json"]),pin,parse);
}
