function reproduceFiveNineNine(files) {
 const D=Function(files["DIGESTS.js"]+";return makeStreamingDigests();")();
 const H=Function("D",files["HASH_TEXT.js"]+";return hashText;")(D);
 const check=Function(files["verify_source_api.js"]+";return reviewFiveNineNine;")();
 const result=check(JSON.parse(files["REVIEW_INPUTS.json"]),H);
 if(result.checks_failed!==0)throw Error(JSON.stringify(result.failed));
 return result;
}
