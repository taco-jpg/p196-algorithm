function reproduceResidualFour(files) {
 const D=Function(files["preparation/streaming_digests.js"]+";return makeStreamingDigests();")();
 const H=Function("D",files["preparation/hash_text.js"]+";return hashText;")(D);
 const R=Function(files["preparation/python_regions.js"]+";return pythonRegions;")();
 const build=Function(files["preparation/build_residual_four.js"]+";return buildResidualFourSuccessor;")();
 const result=build(JSON.parse(files["preparation/RESIDUAL_FOUR_INPUTS.json"]),H,R);
 if(result.checks.some(x=>!x.pass))throw Error("Static preparation checks failed");
 return result;
}
