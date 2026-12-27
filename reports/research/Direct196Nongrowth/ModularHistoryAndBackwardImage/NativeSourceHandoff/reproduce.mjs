import fs from "node:fs";
import crypto from "node:crypto";
const [handoffPath="NATIVE_SOURCE_HANDOFF.json",checkerPath="check_handoff.js",expectedPath="HANDOFF_REPORT.json",outputPath="REPLAY.json"]=process.argv.slice(2);
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
const handoff=fs.readFileSync(handoffPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),expected=fs.readFileSync(expectedPath,"utf8");
const fixed={"handoff":{"bytes":128205,"sha256":"74df420cd436647e13a4327f1ae2fa27acf961c14468e3c6baf1840916120629","git_blob":"8863bc4b11c8aa626bc4528a8498c984dff12c80"},"checker":{"bytes":22903,"sha256":"94c03cf745d999684c2520cbace6809aad953cf04d8069656fab938f54d4983c","git_blob":"a771d247b56e6fb79251e982c7f344b4e90c7f17"},"report":{"bytes":68668,"sha256":"88b672db4e2f8f2ac5352acf678fb9c461fd770c46aca0ed9fbdf3c92ecd5ec5","git_blob":"f00d430f10a4d3c5a1b816e9e049a0a4bc37949b"}};
for(const [name,raw] of [["handoff",handoff],["checker",checker],["report",expected]])if(JSON.stringify(pin(raw))!==JSON.stringify(fixed[name]))throw Error(name+" identity");
const out=new Function(checker+"\nreturn checkNativeSourceHandoff;")()(JSON.parse(handoff)).report;
if(out!==expected)throw Error("Complete handoff report mismatch");
fs.writeFileSync(outputPath,out);
const r=JSON.parse(out);process.stdout.write(JSON.stringify({status:r.status,checks:r.checks_passed,findings:r.findings_count,report:pin(out),native:0})+"\n");
