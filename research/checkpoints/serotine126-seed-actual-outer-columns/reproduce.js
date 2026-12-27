function reproduce(readText){
 const loadFunction=name=>Function("return ("+readText(name)+")")();
 const H=loadFunction("hash_factory.js")(readText("streaming_digests.js"),readText("hash_text.js"));
 const manifest=JSON.parse(readText("AUTHOR_INPUTS_MANIFEST.json"));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let whole="";
 for(const p of manifest.parts){
  const s=readText(p.file),pin=H(s);
  if(pin.bytes!==p.bytes||pin.sha256!==p.sha256||pin.git_blob!==p.git_blob)throw Error("Input part mismatch "+p.file);
  whole+=s;
 }
 if(!same(H(whole),manifest.whole))throw Error("Whole input mismatch");
 const inputs=JSON.parse(whole),config=JSON.parse(readText("AUTHOR_CONFIG.json"));
 const result=loadFunction("check_source.js")(inputs,config,H);
 const expected=JSON.parse(readText("AUTHOR_CHECKS.json"));
 if(!same(result,expected))throw Error("Saved result differs");
 if(result.failed!==0)throw Error("Source checker failed");
 return result;
}