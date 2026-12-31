"use strict";
async function reproduce(fetchBlobText, reviewerText) {
  const helper = await fetchBlobText("7d7b238906d71611d127b26f82e32e94647fed9b");
  const H = new Function(helper)();
  if(H.pin(helper).git_blob!=="7d7b238906d71611d127b26f82e32e94647fed9b")throw new Error("Hash helper identity");
  const mapText=await fetchBlobText("f3c2bcb30dfc7c6662e5b1af024ace52c88a2308");
  const expected={bytes:8055,sha256:"61ae90baa67fe1886dda75d856a6d6d30743c12f45fee5c99ff271233c5df9f7",git_blob:"f3c2bcb30dfc7c6662e5b1af024ace52c88a2308"};
  const pin=H.pin(mapText);if(JSON.stringify(pin)!==JSON.stringify(expected))throw new Error("Map identity");
  const files={};
  for(const r of JSON.parse(mapText).files){
    const text=await fetchBlobText(r.git_blob),p=H.pin(text);
    if(p.git_blob!==r.git_blob||p.sha256!==r.sha256||p.bytes!==r.bytes)throw new Error("Input identity: "+r.relative_path);
    files[r.relative_path]=text;
  }
  return new Function(reviewerText)()({hash_helper:helper,map_text:mapText,expected_map:expected,files});
}
if(typeof module!=="undefined")module.exports=reproduce;
