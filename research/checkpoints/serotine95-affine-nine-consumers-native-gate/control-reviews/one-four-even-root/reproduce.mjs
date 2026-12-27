import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const make=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")();
const H=new Function("D",read("hash_text.js")+"\nreturn hashText;")(make());
const D=JSON.parse(read("INPUT_DESCRIPTOR.json")),G=D.gate,P=D.preparation_prefix;
const git=(commit,p)=>execFileSync("git",["show",commit+":"+p],{encoding:"utf8",maxBuffer:32*1024*1024});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(text,want)=>{const h=H(text);if(!same(h,{bytes:want.bytes,sha256:want.sha256,git_blob:want.git_blob}))throw Error("Immutable text pin mismatch");};
const manifestText=git(D.reviewed_core,D.core_manifest.path);pin(manifestText,D.core_manifest);
const manifest=JSON.parse(manifestText),coreFiles={"CURRENT_CORE_FILE_MANIFEST.json":manifestText};
for(const e of manifest.entries){const text=git(D.reviewed_core,G+"/"+e.path);pin(text,e);coreFiles[e.path]=text;}
const files={...coreFiles};for(const e of D.bound_files){const text=git(e.commit,G+"/"+e.path);pin(text,e.pin);files[e.path]=text;}
const im=JSON.parse(coreFiles[P+"INPUTS_MANIFEST.json"]),parts=im.parts.map(e=>{const s=coreFiles[P+e.file];pin(s,e.pin);return s;}),text=parts.join("");pin(text,im.complete_input_pin);
const p=JSON.parse(text),I={...D.materialized_input,files,core_files:coreFiles,manifest};
I.baseline={frozen_scope:JSON.parse(p.frozen_scope.content),project:JSON.parse(p.baseline["PROJECT_CLOSURE.json"].content),controller:p.baseline["prepare_affine_nine_consumers_gate.py"].content,workflow:p.baseline["research-serotine95-affine-nine-consumers.yml.txt"].content,fixed_pins:Object.fromEntries(p.unchanged_files.map(n=>[n,{bytes:p.baseline[n].bytes,sha256:p.baseline[n].sha256,git_blob:p.baseline[n].git_blob}])),excluded:JSON.parse(p.baseline["PREPARATION_MANIFEST.json"].content).known_accepted_targets_excluded};
I.accepted_latest=JSON.parse(p.saved_result.content).partition.accepted;I.saved_result=JSON.parse(p.saved_result.content);I.saved_latch=JSON.parse(p.saved_latch.content);I.old_source=p.repair.old_source.content;I.old_audit=p.repair.old_audit.content;
const L=new Function(read("declarations.js")+"\nreturn {declarations,auditExamples,explicitArguments};")();
const PY=new Function(read("python_regions.js")+"\nreturn pythonRegions;")();
const review=new Function(read("root_one_control_review.js")+"\nreturn rootOneControlReview;")();
const R=review(I,H,L,PY),expected=JSON.parse(read("CONTROL_REVIEW.json"));
if(R.checks_failed||R.checks_passed!==expected.checks_passed||!same(R.checks,expected.checks))throw Error("Review reproduction mismatch");
console.log(JSON.stringify({status:R.status,checks_passed:R.checks_passed,checks_failed:R.checks_failed,core:R.reviewed_commit,native_runs:0,original_requests:0,accepted_proof_replays:0}));
