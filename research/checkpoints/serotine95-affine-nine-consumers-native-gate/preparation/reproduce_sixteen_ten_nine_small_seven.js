function reproduceSixteenTenNineSmallSeven(files) {
 const D=Function(files["preparation/streaming_digests.js"]+";return makeStreamingDigests();")();
 const H=Function("D",files["preparation/hash_text.js"]+";return hashText;")(D);
 const R=Function(files["preparation/python_regions.js"]+";return pythonRegions;")();
 const build=Function(files["preparation/build_sixteen_ten_nine_small_seven.js"]+";return buildSixteenTenNineSmallSeven;")();
 const result=build(JSON.parse(files["preparation/SIXTEEN_TEN_NINE_SMALL_SEVEN_INPUTS.json"]),H,R);
 if(result.checks.some(x=>!x.pass))throw Error("Static preparation checks failed");
 return result;
}
