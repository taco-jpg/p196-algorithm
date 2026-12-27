import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const [inputPath="INPUTS.json",codePath="author_check.js",outDir="reproduced"]=process.argv.slice(2);
const raw=fs.readFileSync(inputPath,"utf8"),code=fs.readFileSync(codePath,"utf8");
const pin=s=>({bytes:Buffer.byteLength(s),sha256:crypto.createHash("sha256").update(s).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+"\0"+s).digest("hex")});
if(pin(raw).git_blob!=="b3a328aa432375d0350c306663c76f8cdd8ba673"||pin(code).git_blob!=="656a008ebf9bdbf85c853d02eaedf1e9b36377a9")throw Error("input/code pin mismatch");
const review=new Function(code+";return review;")();
const a=JSON.stringify(review(JSON.parse(raw)),null,2)+"\n",b=JSON.stringify(review(JSON.parse(raw)),null,2)+"\n";
if(a!==b||pin(a).sha256!=="deb5273f76c0c2f78af72661a50c6a5d64036b5d9012f85aac5347076e9f7ca4")throw Error("complete author report mismatch");
const R=JSON.parse(raw),build=new Function(R.builder.raw)(),outputs=build(JSON.parse(R.build_input.raw));
fs.mkdirSync(outDir,{recursive:true});fs.writeFileSync(path.join(outDir,"AUTHOR_REPORT.json"),a);
const names={source:"ActualElevenOlderThirdSeventeenSmallPhase.lean",audit:"ImportedAudit.lean",metadata:"ENDPOINTS.json",ledger:"CALLER_LEDGER.json",note:"PROOF.md"};
for(const [name,o]of Object.entries(outputs)){if(JSON.stringify(o)!==JSON.stringify(R.outputs[name]))throw Error("generated output mismatch:"+name);fs.writeFileSync(path.join(outDir,names[name]),o.raw);}
console.log(JSON.stringify({counts:JSON.parse(a).counts,report:pin(a),outputs:Object.fromEntries(Object.entries(outputs).map(([k,v])=>[k,v.pin]))}));
