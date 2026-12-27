/* Exact complete source-input assembly; no actual/native/provider invocation. */
function loadFull34RecoveryIndependentSource(parts,U){
 const expected={"whole":{"bytes":7325248,"computed_git_blob":"de0ca0bf410cac19883923c4699f01e7f1cec1a4","sha256":"3b6027f10d1a0163ddd643e65977dd9c930cdd0f363c4cf23a7b5bae775c3099"},"parts":[{"number":1,"offset":0,"record":{"bytes":902014,"computed_git_blob":"50d7887ce87fbc99e4ca049957db8a68f7ecd52c","sha256":"43fa5850cae94c3beb873fb497da96bdd4b79c7e63d9712f6478c624992bc103"}},{"number":2,"offset":902014,"record":{"bytes":901868,"computed_git_blob":"b6639c1e4a3ca5bfb402314118ad7afdfebe8d9d","sha256":"454ab9eae0f74bf54bd04e29177d33708a56118a1cb419febeca33ff34b91110"}},{"number":3,"offset":1803882,"record":{"bytes":901442,"computed_git_blob":"c8dad359104d3836370584a761bbc3b5a15e4942","sha256":"33a96979ec0db1b4dd1ddae219096341671f0337c5787db4e2f45efc7a4d2fff"}},{"number":4,"offset":2705324,"record":{"bytes":902014,"computed_git_blob":"7ff6d712129757c15f3741d8d084738135647d36","sha256":"c92726fb98031e54b062752bc2fcdfa090b3b65095964dbf696531495ad4ffac"}},{"number":5,"offset":3607338,"record":{"bytes":901090,"computed_git_blob":"9e7178c679e203e86c7cd90a40980f82671be5be","sha256":"8d59e8bf2acc3bb766e6cdf339421dc56644709efc61ede00de18a2cd1423b52"}},{"number":6,"offset":4508428,"record":{"bytes":901276,"computed_git_blob":"c32aa6c249a3f888b68f2d108da4ef994283f3bf","sha256":"487d71c550495d2c2653036b51a2b7f3954658fe6b742a622b6966b5a8e3f5e9"}},{"number":7,"offset":5409704,"record":{"bytes":901940,"computed_git_blob":"2416e3e7a4acbc5a221d3c970a6410e91f33d061","sha256":"defe52f06a2c585552b2056d7c5292e509b9fa9b109aa5aa583204a99a180e51"}},{"number":8,"offset":6311644,"record":{"bytes":900794,"computed_git_blob":"b84aad46224ea8d0f7282110beffa25c87b375c2","sha256":"46b55d22d9c4618b2a275976042c87c05b504e7b4baf2df1b52f110f91175ab1"}},{"number":9,"offset":7212438,"record":{"bytes":112810,"computed_git_blob":"459727cf19cb75a87759451cebd9e04ae843ec25","sha256":"0b106321492e985407f1da53e9dbeecf461cfa71fb173a340114a8fab1d1504e"}}]};
 if(!Array.isArray(parts)||parts.length!==expected.parts.length)throw Error("Exact source part count required");
 let body="",offset=0;
 for(let i=0;i<expected.parts.length;i++){
  const p=parts[i],e=expected.parts[i],raw=typeof p==="string"?p:p.body;
  if(typeof raw!=="string"||e.number!==i+1||e.offset!==offset)throw Error("Exact source part ordering required");
  const actual=U.rawIdentity(U.utf8Encode(raw,33554432));U.assertIdentity(actual,e.record,"Source input part "+e.number);
  offset+=actual.bytes;body+=raw;
 }
 U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),expected.whole,"Complete assembled source input");
 if(offset!==expected.whole.bytes)throw Error("Complete byte coverage required");
 return JSON.parse(body);
}
