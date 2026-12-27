"use strict";
const fs=require("fs"),path=require("path");
const root=path.resolve(process.argv[2]||"."),out=process.argv[3];
if(!out)throw Error("usage: node REPRODUCE_CONTEXT_DATA.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),recipe=JSON.parse(read("DATA_INPUT_RECIPE.json"));
const H=eval(read(recipe.hash_helpers.file)+"\n({fingerprint,canon})");
const pin=(text,row)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>H.fingerprint(text)[k]===row[k]);
if(!pin(read(recipe.hash_helpers.file),recipe.hash_helpers))throw Error("hash helper identity");
const files={};for(const row of recipe.files){const text=read(row.physical_file);if(!pin(text,row))throw Error("input identity: "+row.logical_file);files[row.logical_file]=text;}
const names=["reviewTwentiethOwnerRetryContextBase","reviewTwentiethOwnerRetryControlJoin","reviewTwentiethOwnerRetryFinalJoin"];
const parts=recipe.checkers.map((row,i)=>{const source=read(row.file);if(!pin(source,row))throw Error("checker identity");return eval(source+"\n"+names[i])(files,H);});
const checks=parts.flatMap(x=>x.checks),failed=checks.filter(x=>!x.pass);
const report={schema:1,status:failed.length?"REJECTED_TWENTIETH60_OWNER_STRING_RETRY_ORIGINAL_CONTEXT_DATA":"PASS_TWENTIETH60_OWNER_STRING_RETRY_ORIGINAL_CONTEXT_DATA",candidate:recipe.candidate,context:recipe.context,check_count:checks.length,failed,checks,components:parts.map((x,i)=>({name:["bounded_base_context","current_control_receipt_join","final_control_and_closure_context_join"][i],check_count:x.check_count,status:x.status})),execution:{original_provider_requests:0,decoder_invocations:0,success_verifier_invocations:0,controller:0,Lean:0,native:0,ref_mutations:0,historical_suites_rerun:false,author_reports_reexecuted:false},author_reports_authenticated:[{context:"7be8c71c4f35f1b9ec69e90416ae536d4d6165a1",checks:119},{context:"7251dfbc985bb3cd4235dc29b0dc892b882245e6",checks:67}]};
const text=H.canon(report)+"\n";if(text!==read(recipe.expected_report.file))throw Error("sealed report differs");fs.writeFileSync(out,text);process.stdout.write(JSON.stringify({check_count:checks.length,failed:failed.length})+"\n");
