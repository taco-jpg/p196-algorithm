import fs from "node:fs";
import crypto from "node:crypto";
const [handoffPath="NATIVE_SOURCE_HANDOFF.json",checkerPath="check_handoff.js",expectedPath="REPORT.json",outputPath="REPLAY.json"]=process.argv.slice(2);
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
const handoff=fs.readFileSync(handoffPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),expected=fs.readFileSync(expectedPath,"utf8");
const fixed={"handoff":{"bytes":92636,"sha256":"3587392aa5b1124f9ba57ecce7ac071091b649d3d95299551663ea864a32e114","git_blob":"d5417634eabe94c0a7ed151a0684a4ecfee989b8"},"checker":{"bytes":29332,"sha256":"6ddafa1e2ba58c386b8d5d97485213b3691fe57cf5576dbb1159c601b0c6dd05","git_blob":"ef836206886d45033c2731c5a15920898052049a"},"report":{"bytes":111991,"sha256":"cd103a2c705958aa577379af93f4b9aacff3befa350ed1aaaacb306ff4e86836","git_blob":"fab0db9f763a8dba5b88171a7674bc1b13d35ae0"}};
for(const [name,raw] of [["handoff",handoff],["checker",checker],["report",expected]])if(JSON.stringify(pin(raw))!==JSON.stringify(fixed[name]))throw Error(name+" identity mismatch");
const out=new Function(checker+"\nreturn checkNineChainHandoff;")()(JSON.parse(handoff)).report;
if(out!==expected)throw Error("Complete inactive three-module handoff report differs");
fs.writeFileSync(outputPath,out);
const r=JSON.parse(out);process.stdout.write(JSON.stringify({status:r.status,checks:r.checks_passed,findings:r.findings_count,report:pin(out),native:0})+"\n");
