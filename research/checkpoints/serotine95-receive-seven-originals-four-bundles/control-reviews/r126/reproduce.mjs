import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),read=p=>fs.readFileSync(path.join(here,p),"utf8");
const H=Function(read("hash_factory.js")+"\nreturn makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const stable=x=>JSON.stringify(x),same=(a,b)=>stable(a)===stable(b);
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
let raw="";for(const p of manifest.parts){const s=read(p.path);if(!same(H(s),p.pin))throw Error("Input part pin: "+p.path);raw+=s;}
if(!same(H(raw),manifest.whole_pin))throw Error("Whole input pin");
const I=JSON.parse(raw),load=(file,name)=>Function(read(file)+"\nreturn "+name+";")();
const phases=[
 ["boundary",[...load("check_files.js","checkReceiverFiles")(I,H),...load("check_cases.js","checkReceiverCases")(I,H)]],
 ["runtime",load("check_runtime.js","checkReceiverRuntime")(I,H)],
 ["binding",load("check_binding.js","checkReceiverBinding")(I,H)],
 ["parent",load("check_parent.js","checkReceiverParent")(I,H)]
];
const checks=phases.flatMap(([section,rows])=>rows.map(r=>({section,...r})));
const report=JSON.parse(read("CONTROL_REVIEW.json"));
if(checks.some(x=>!x.pass)||!same(checks,report.checks)||checks.length!==report.checks_passed||report.checks_failed!==0)throw Error("Independent check result differs");
const files=Object.fromEntries([...Object.entries(I.files),...Object.entries(I.author_seal.files)].map(([p,f])=>[p,f.content]));
const author=load("run_returned_author.js","runReturnedReceiverAuthor")(files);
if(author.result.author.checks_failed||author.result.models.checks_failed||author.result.binding.checks_failed)throw Error("Returned author runner failed");
const result={schema:"p196-r126-seven-receiver-review-reproduction-v1",status:"PASS",independent:{passed:checks.length,failed:0,sections:phases.map(([name,rows])=>({name,passed:rows.length,failed:0}))},author_attributed:{static:author.result.author.checks_passed,models:author.result.models.checks_passed,binding:author.result.binding.checks_passed,failed:0},source_commit:I.source_commit,original_payload_requests:0,python_executions:0,native_processes:0,ref_changes:0};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
