import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),read=name=>fs.readFileSync(path.join(here,name),"utf8");
const digests=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const hash=new Function("D",read("hash_text.js")+"\nreturn hashText;")(digests),memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,hash(s));return memo.get(s);};
const m=JSON.parse(read("INPUT_MANIFEST.json"));let text="";
for(const p of m.parts){const s=read(p.path),h=H(s);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("input part "+p.path);text+=s;}
const whole=H(text);if(whole.bytes!==m.whole.bytes||whole.sha256!==m.whole.sha256||whole.git_blob!==m.whole.git_blob)throw Error("whole inputs");
const I=JSON.parse(text),P=new Function(read("declarations.js")+"\nreturn declarations;")(),R=new Function(read("python_regions.js")+"\nreturn pythonRegions;")(),U=new Function(read("source_api_helpers.js")+"\nreturn {same,stable,assignment,forward,fullAudit,constructExpectedThree};")();
const core=new Function(read("verify_current_controls.js")+"\nreturn reviewMinimalThree;")()(I,H,P,R,U);
const publication=new Function(read("verify_publication.js")+"\nreturn reviewPublication;")()(I,H,U);
const current={checks_passed:core.checks_passed+publication.checks_passed,checks_failed:core.checks_failed+publication.checks_failed,core,publication};
if(JSON.stringify(current)!==JSON.stringify(JSON.parse(read("CHECK_RESULTS.json"))))throw Error("current exact reproduction");
const report=JSON.parse(read("COMBINED_REVIEW.json"));
const contract=new Function(read("verify_report_contract.js")+"\nreturn verifyReportContract;")()(report,I,H,core,publication);
if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("contract exact reproduction");
if(current.checks_failed||contract.checks_failed)throw Error("failed checks");
process.stdout.write(JSON.stringify({status:"EXACT_SERIALIZED_REPRODUCTION",current_checks:current.checks_passed,contract_checks:contract.checks_passed,failed:0,native_invocations:0})+"\n");
