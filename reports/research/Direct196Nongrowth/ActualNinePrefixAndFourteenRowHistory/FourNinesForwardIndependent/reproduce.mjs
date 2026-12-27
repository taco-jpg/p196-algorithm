import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath="INPUTS.json",checkerPath="review_four_nines_leaf.js",expectedPath="REPORT.json",outputPath="REPLAY.json"]=process.argv.slice(2);
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),expected=fs.readFileSync(expectedPath,"utf8");
const fixed={"inputs":{"bytes":820963,"sha256":"6ccc58822b0f9da10533defa9ab7d3cf84609b97268868949e10134ff48b466f","git_blob":"1cbf64c2f3aea95455efb11c8212b3c4b74c5bea"},"checker":{"bytes":33383,"sha256":"e8b469a8f11afc008846ed4142aab38276b6c90e1f24942c585a21ba6b774c9e","git_blob":"1510bb72b75900a491ca7094e1b82defde19f587"},"report":{"bytes":99854,"sha256":"9e214a57aadaadd0625435cee041a67d9f96383f73486174f50939e18442fd51","git_blob":"0af2337bea1c83cd65acfa2b9d4eb80c8e472765"}};
for(const [name,raw] of [["inputs",input],["checker",checker],["report",expected]])if(JSON.stringify(pin(raw))!==JSON.stringify(fixed[name]))throw Error(name+" identity mismatch");
const out=new Function(checker+"\nreturn reviewFourNinesLeaf;")()(JSON.parse(input)).report;
if(out!==expected)throw Error("Complete independent four-nines report differs");
fs.writeFileSync(outputPath,out);
const r=JSON.parse(out);process.stdout.write(JSON.stringify({status:r.status,checks:r.checks_passed,findings:r.findings_count,report:pin(out),native:0})+"\n");
