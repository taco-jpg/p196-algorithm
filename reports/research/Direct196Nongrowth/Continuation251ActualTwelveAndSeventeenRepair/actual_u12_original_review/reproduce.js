"use strict";
const fs=require("fs"),path=require("path"),zlib=require("zlib"),crypto=require("crypto"),vm=require("vm");
const root=__dirname;
function pin(b){if(typeof b==="string")b=Buffer.from(b);return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+String.fromCharCode(0))).update(b).digest("hex")};}
function check(b,p,name){const x=pin(b);for(const k of["bytes","sha256","git_blob"])if(x[k]!==p[k])throw Error(name+" "+k+" mismatch");return x;}
const manifest=JSON.parse(fs.readFileSync(path.join(root,"INPUTS_MANIFEST.json"),"utf8"));
const encoded=fs.readFileSync(path.join(root,"INPUTS.json.gz.b64"),"utf8");
check(encoded,manifest.whole_base64,"whole base64");
let at=0;for(const p of manifest.parts){const x=encoded.slice(at,at+p.bytes);check(x,p,"part "+p.index);at+=p.bytes;}
if(at!==encoded.length)throw Error("Part length sum differs");
const compressed=Buffer.from(encoded,"base64");check(compressed,manifest.gzip,"gzip");const input=zlib.gunzipSync(compressed);check(input,manifest.decoded_inputs,"decoded exact inputs");
const program=fs.readFileSync(path.join(root,"review_original.js"),"utf8");check(program,manifest.checker,"reviewer");
const report=vm.runInThisContext(program,{filename:"review_original.js"})(JSON.parse(input.toString("utf8")));
const raw=JSON.stringify(report,null,2)+"\n";const outputPin=check(raw,manifest.expected_report,"entire independent report");const original=fs.readFileSync(path.join(root,"ORIGINAL_REVIEW.json"),"utf8");if(raw!==original)throw Error("Whole report not byte identical");
fs.writeFileSync(path.join(root,"REPRODUCED_REVIEW.json"),raw);
const result={schema:"p196-actual-paired-twelve-original-review-reproduction-v1",status:"PASS_WHOLE_REPORT_BYTE_IDENTICAL",runtime:process.version,reviewer:pin(program),input:pin(input),report:outputPin,checks:report.check_count,findings:report.finding_count,native_processes:0,provider_original_acquisitions:0,ref_mutations:0};
fs.writeFileSync(path.join(root,"REPRODUCTION_RESULT.json"),JSON.stringify(result,null,2)+"\n");console.log(JSON.stringify(result,null,2));
