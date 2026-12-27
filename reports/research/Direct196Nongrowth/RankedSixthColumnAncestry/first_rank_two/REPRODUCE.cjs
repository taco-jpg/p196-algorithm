"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const [checkerPath,inputPath,outDir]=process.argv.slice(2);
if(!checkerPath||!inputPath)throw Error("Usage: node REPRODUCE.cjs AUTHOR_CHECKER.js AUTHOR_INPUTS.json [OUTPUT_DIR]");
const code=fs.readFileSync(checkerPath,"utf8"),raw=fs.readFileSync(inputPath,"utf8");
const sha=s=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
if(sha(code)!=="a618f23f4ac8acf116a372866bd2e31755451d4ba48d50edcc8985e6718d9dd7"||sha(raw)!=="418eb3291bd78c7746518d613fefcdf3e10e08887543e7bdd3fbfdc0211b9413")throw Error("input pin mismatch");
const files=new Function(code+";return reproduce;")()(JSON.parse(raw)),expected={"generic/FirstOlderRankTwoPredecessor.lean.txt":{"bytes":4788,"sha256":"f1f03e9641a91593f97ca4053eff6a510034f31ea77e6a0583218b31407ddcd3","git_blob":"6d32949cff5232fafaac0fe4fdbd051bc5c5d389"},"generic/ImportedAudit.lean.txt":{"bytes":1923,"sha256":"21accb939d48fd820270f8b2ce7220cb4a72151db0db768948cf4ce210dde434","git_blob":"45b9934e4a338ab1d327b008083df9adf5806145"},"generic/ENDPOINTS.json":{"bytes":3352,"sha256":"f611aece769d4b134fcf4260ab8a2366e6ae8dea869e7a9be35d2f9d15655fd5","git_blob":"71c3c53578896a761562f1da676915247a7a6fcb"},"actual/ActualElevenFirstOlderRankTwo.lean.txt":{"bytes":19798,"sha256":"8e331142bb3fc863c88021073dc328758842ebcdeb2ff5088746b694eff5e11f","git_blob":"1c2e36abb180285b42d4c8fde2ccf60e9ead5256"},"actual/ImportedAudit.lean.txt":{"bytes":21286,"sha256":"933962f02461992e330c31e75678aaa2648b95b8dd0a547dd08e0423533169e0","git_blob":"da53bdb11283d242b282e72d0de95755a61e72a9"},"actual/ENDPOINTS.json":{"bytes":37091,"sha256":"5d9f6ecfa06ed4f76a6c2414a5c1a6cb597cd9b4b59d207a56b84e4a690b7383","git_blob":"eed791b5237124a5df00b8263952b26d11e53a59"},"AUTHOR_REPORT.json":{"bytes":150483,"sha256":"3aba7546b9a57dce8976146de836da7e2b43eab396f443a11258b9a7c3e0d159","git_blob":"65d3ee3828da6b42e234d37bbdf8f1cbc8f23a9e"}};
for(const [name,text]of Object.entries(files)){
 if(Buffer.byteLength(text)!==expected[name].bytes||sha(text)!==expected[name].sha256)throw Error("output pin mismatch: "+name);
 if(outDir){const p=path.join(outDir,name);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,text);}
}
process.stdout.write(JSON.stringify({status:"EXACT_DATA_SOURCE_REPRODUCTION",outputs:Object.keys(files).length,source_only:true,native:0})+"\n");
