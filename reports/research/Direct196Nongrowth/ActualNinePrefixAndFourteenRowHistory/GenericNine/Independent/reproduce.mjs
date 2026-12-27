import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath="INPUTS.json",checkerPath="review_ninth_column_obstruction.js",expectedPath="REPORT.json",outputPath="REPLAY.json"]=process.argv.slice(2);
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),expected=fs.readFileSync(expectedPath,"utf8");
const fixed={"inputs":{"bytes":844764,"sha256":"19c16eb85769762281f92b50398119e052bc9bf313a554aee466cf6bd5717028","git_blob":"2714f935fffc370c0e4771d21e5e410b12412cc3"},"checker":{"bytes":37689,"sha256":"bdf68653de2f526bebe7da330f2ddb5121fcb8a89aa1a84a69258950144eb310","git_blob":"8a410b498170740108923419c4129f1783419ba7"},"report":{"bytes":147508,"sha256":"ebee44a4162c87436ff17fd4b3a065d2ad23c5a33356a66eba7e21847f55f48f","git_blob":"336160577b01302967506dcf1d294d16bfdaaee4"}};
for(const [name,raw] of [["inputs",input],["checker",checker],["report",expected]])if(JSON.stringify(pin(raw))!==JSON.stringify(fixed[name]))throw Error(name+" identity mismatch");
const out=new Function(checker+"\nreturn reviewNinthColumnObstruction;")()(JSON.parse(input)).report;
if(out!==expected)throw Error("Complete independent ninth-column report differs");
fs.writeFileSync(outputPath,out);
const r=JSON.parse(out);process.stdout.write(JSON.stringify({status:r.status,checks:r.checks_passed,findings:r.findings_count,report:pin(out),native:0})+"\n");
