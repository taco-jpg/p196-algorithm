import fs from "node:fs";
const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const m=JSON.parse(read("INPUTS_MANIFEST.json"));let raw="";
for(const p of m.parts){const s=read(p.path),h=H(s);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("Input part differs");raw+=s;}
if(JSON.stringify(H(raw))!==JSON.stringify(m.input))throw Error("Whole input differs");
const f=new Function(read("review_self_manifest.js")+";return reviewSelfManifestRepair;")();
const result=f(JSON.parse(raw),H),expected=JSON.parse(read("CHECKS.json"));
if(JSON.stringify(result)!==JSON.stringify(expected)||result.checks_failed!==0)throw Error("Current review differs");
const report=JSON.parse(read("CONTROL_REVIEW.json"));
if(report.checks_passed!==result.checks_passed||report.checks_failed!==0||report.reviewed_commit!=="c82286b6b691a2093f6d7350ce3b211e57945fd2")throw Error("Report differs");
process.stdout.write(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,current_binding_checked:result.current_binding_checked})+"\n");
