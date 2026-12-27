import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const here=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const D=Function(here("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const rawHash=Function("D",here("hash_text.js")+"\nreturn hashText;")(D),memo=new Map();
const H=s=>{if(!memo.has(s))memo.set(s,rawHash(s));return memo.get(s);};
const M=JSON.parse(here("INPUT_METADATA_MANIFEST.json"));
const whole=M.parts.map(p=>{const s=here(p.path),h=H(s);if(["bytes","sha256","git_blob"].some(k=>h[k]!==p[k]))throw Error("Metadata part "+p.path);return s;}).join("");
if(JSON.stringify(H(whole))!==JSON.stringify(M.whole))throw Error("Complete review metadata");
const P=JSON.parse(here("INPUT_REFERENCES.json")),T={};
for(const r of P.files){
 if(!/^[0-9a-f]{40}$/.test(r.commit)||r.identity!==r.commit+":"+r.path||r.body_kind!=="ordinary_utf8")throw Error("Reference identity");
 T[r.identity]=execFileSync("git",["show",r.identity],{encoding:"utf8",maxBuffer:32*1024*1024});
}
const call=(path,name)=>Function(here(path)+"\nreturn "+name+";")();
const I=call("assemble_input.js","assembleNative117Review")(JSON.parse(whole),P,T,H);
const C={assignment:call("assignment.js","assignment"),regions:call("python_regions.js","regions"),
 restoration:call("check_restoration.js","checkNative117Restoration"),data:call("check_data.js","checkNative117Data"),
 models:call("snapshot_models.js","checkReviewedSnapshotModels"),frames:call("check_runtime_frames.js","checkNative117RuntimeFrames"),
 runtimeBindings:call("check_runtime_bindings.js","checkNative117RuntimeBindings"),
 binding:call("check_current_binding.js","checkNative117CurrentBinding")};
const result=call("run_checks.js","runNative117Review")(I,H,C);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(here("CHECKS.json"))))throw Error("Saved current checks differ");
const report=JSON.parse(here("CONTROL_REVIEW.json"));
const contract=JSON.parse(I.groups.current_bound_files["CONTROL_REVIEW_CONTRACT.json"]);
const reportChecks=call("check_report.js","checkNative117Report")(report,contract,result,I.root.report);
if(JSON.stringify(reportChecks)!==JSON.stringify(JSON.parse(here("REPORT_CONTRACT_CHECKS.json"))))throw Error("Current report contract differs");
console.log(JSON.stringify({status:"PASS",current_checks:result.checks_passed,contract_checks:reportChecks.checks_passed,failed:0,reviewed_commit:report.reviewed_commit,original_requests:0,native_processes:0}));
