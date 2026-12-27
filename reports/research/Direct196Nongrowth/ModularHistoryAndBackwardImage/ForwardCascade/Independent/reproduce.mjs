import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath="INPUTS.json",checkerPath="review_cascade.js",expectedPath="REPORT.json",outputPath="REPLAY.json"]=process.argv.slice(2);
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),expected=fs.readFileSync(expectedPath,"utf8");
const fixed={"inputs":{"bytes":805172,"sha256":"b32a764418b08da2f9c3f3dac1a41a72fa9464fb3cf56444054f7cc96e26588a","git_blob":"6b0280d2ccc37e315490e9809fda5d4b225bfe32"},"checker":{"bytes":37034,"sha256":"82b3a78e91cdf8ef0d16b979be67c2574e8e3b1964dcf1e934d110577df91667","git_blob":"c533252b85307e8a5b5d0a96eb2d3e84bd230a1f"},"report":{"bytes":123248,"sha256":"3e6424dd6f90235f9c666089134e7717e79fba10b42503b8f9fb30d812c29fc7","git_blob":"72c86467f019bb9139b225cd34ccd39832a65246"}};
for(const [name,raw] of [["inputs",input],["checker",checker],["report",expected]])if(JSON.stringify(pin(raw))!==JSON.stringify(fixed[name]))throw Error(name+" identity mismatch");
const out=new Function(checker+"\nreturn reviewForwardCascade;")()(JSON.parse(input)).report;
if(out!==expected)throw Error("Complete independent cascade report differs");
fs.writeFileSync(outputPath,out);
const r=JSON.parse(out);process.stdout.write(JSON.stringify({status:r.status,checks:r.checks_passed,findings:r.findings_count,report:pin(out),native:0})+"\n");
