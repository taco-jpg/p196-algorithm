import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(here,n),"utf8");
const H=Function(read("hash_factory.js")+"\nreturn makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
const refs=JSON.parse(read("INPUT_REFERENCES.json")),texts={},files={},bindingFiles={};
for(const r of refs.files){
 const text=process.env.P196_REVIEW_UTF8_DIR
  ?fs.readFileSync(path.join(process.env.P196_REVIEW_UTF8_DIR,r.git_blob+".txt"),"utf8")
  :execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 if(stable(H(text))!==stable({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}))throw Error("Complete UTF8 input pin "+r.key);
 texts[r.key]=text;if(r.key.startsWith("core:"))files[r.key.slice(5)]=text;else if(r.key.startsWith("binding:"))bindingFiles[r.key.slice(8)]=text;
}
const cm=JSON.parse(read("CONTEXT_MANIFEST.json")),wholeContext=cm.parts.map(p=>{const s=read(p.path);if(stable(H(s))!==stable({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Context part pin");return s;}).join("");
if(stable(H(wholeContext))!==stable(cm.complete))throw Error("Complete context pin");
const context=JSON.parse(wholeContext),im=JSON.parse(files["binder_revision/INPUT_MANIFEST.json"]),wholeInput=im.parts.map(p=>files["binder_revision/"+p.path]).join("");
if(stable(H(wholeInput))!==stable({bytes:im.bytes,sha256:im.sha256,git_blob:im.git_blob}))throw Error("Complete current author input pin");
if(stable(JSON.parse(texts.prior_report))!==stable(context.prior_review))throw Error("Prior complete report differs");
const input={context,files,binding_files:bindingFiles,author_input:JSON.parse(wholeInput),repair_text:texts.repair_text,core_manifest_text:files["binder_revision/CURRENT_FILE_MANIFEST.json"],data_manifest_text:texts.data_manifest,final_receipt:texts.final_receipt};
const sourceCheck=Function(read("check_source_bindings.js")+"\nreturn checkSourceDelta;")();
const actual=Function(read("check_runtime_delta.js")+"\nreturn reviewBinderRuntimeDelta;")()(input,H,sourceCheck),expected=JSON.parse(read("CHECKS.json"));
if(stable(actual)!==stable(expected)||actual.checks_failed!==0)throw Error("Independent delta result differs");
const report=JSON.parse(read("COMBINED_REVIEW.json")),contract=JSON.parse(bindingFiles["CONTROL_REVIEW_CONTRACT.json"]);
const contractActual=Function(read("check_report.js")+"\nreturn checkRuntimeReport;")()(report,contract,actual,H,files,context);
if(stable(contractActual)!==stable(JSON.parse(read("REPORT_CONTRACT_CHECKS.json")))||contractActual.checks_failed!==0)throw Error("Report contract differs");
process.stdout.write(JSON.stringify({status:"EXACT_RETURNED_INDEPENDENT_DELTA_REPRODUCTION",checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,report_contract_checks:contractActual.checks_passed,full_text_inputs:refs.files.length,reviewed_core:context.core.sha,author_final:context.final.sha,prior_checks_reexecuted:false,lean:0,python:0,native:0,original_log_reads:0,original_payload_reads:0,original_parser_runs:0,ref_actions:0},null,2)+"\n");
