"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto"),vm=require("vm");
const packet="/workspace/scratch/f86b97150128/rate_recovery/cap_tail_gate_f2/packet";
const output="/workspace/scratch/f86b97150128/rate_recovery/audit_tail47_review";
const hash=(b,a="sha256")=>crypto.createHash(a).update(b).digest("hex");
function fingerprint(b){return{bytes:b.length,sha256:hash(b),git_blob_sha1:hash(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]),"sha1")};}
const actual=JSON.parse(fs.readFileSync(path.join(output,"ACTUAL_GIT_PACKET.json"),"utf8"));
if(actual.truncated!==false||actual.sha!=="6edf085959942bd8510550dc4b4d77a90ae1e6dc")throw Error("wrong actual tree");
const real=new Map(actual.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
const reads=[],files={};
function read(relative){if(relative.startsWith("/")||relative.split("/").some(s=>s===".."||s==="."||s==="")||/TRANSFER_PRIVATE/i.test(relative))throw Error("unsafe path");
 const full=path.join(packet,relative),st=fs.lstatSync(full);if(!st.isFile()||st.isSymbolicLink())throw Error("not regular");const b=fs.readFileSync(full),fp=fingerprint(b),r=real.get(relative);
 if(!r||r.mode!=="100644"||r.sha!==fp.git_blob_sha1||r.size!==fp.bytes)throw Error("actual Git body mismatch "+relative);
 const text=b.toString("utf8");if(!Buffer.from(text,"utf8").equals(b))throw Error("non-UTF8 "+relative);
 files[relative]=text;reads.push({path:relative,mode:"100644",...fp,local_mode:(st.mode&511).toString(8),full_body_authenticated:true});return text;
}
const recipe=JSON.parse(read("AUTHOR_DATA_INPUT_RECIPE.json"));
for(const name of recipe.input.files.paths){if(!Object.hasOwn(files,name))read(name);}
if(Object.keys(files).length!==240||recipe.input.files.paths.length!==240)throw Error("wrong supplied file count");
const pins=JSON.parse(files["gate_pins.json"]),current_rows=actual.tree.filter(r=>r.type==="blob").map(r=>({path:r.path,mode:r.mode,bytes:r.size,sha256:r.path==="gate_pins.json"?fingerprint(Buffer.from(files[r.path])).sha256:pins.files[r.path],git_blob_sha1:r.sha}));
const p=JSON.parse(files["BASELINE46_PRESERVATION.json"]),pick=r=>({path:r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
const input={files,current_rows,baseline_rows:p.files.map(pick),source_rows:JSON.parse(files["CURRENT_SOURCE_BODY_BINDINGS.json"]).rows,expected_claim:JSON.parse(files["ACTUAL_NATIVE_CLAIM.json"]).task,object_readback:JSON.parse(files["ACCEPTED_ZEROTAIL_OBJECT_READBACK.json"])};
const expected=JSON.parse(files["AUTHOR_DATA_CHECKS.json"]);
const result=vm.runInNewContext(files["AUTHOR_DATA_CHECKER.js"]+"\nverifySevenFourteenthGate(input)",{input},{timeout:120000});
const exact=JSON.stringify(result)===JSON.stringify(expected);
const receipt={schema:1,status:result.failed_count===0&&exact?"PASS":"FAIL",entry:"verifySevenFourteenthGate",candidate:"edea7de78a71d6ac6fdf003bc01c54e797451cc5",packet_tree:actual.sha,current_rows:current_rows.length,supplied_complete_files:Object.keys(files).length,check_count:result.check_count,failed:result.failed,exact_entire_saved_report:exact,source_or_control_processes:0,Lean:0,models:0,provider_requests:0,ref_actions:0,checker:fingerprint(Buffer.from(files["AUTHOR_DATA_CHECKER.js"])),recipe:fingerprint(Buffer.from(files["AUTHOR_DATA_INPUT_RECIPE.json"]))};
fs.writeFileSync(path.join(output,"AUTHOR_REPORT_REPRODUCED.json"),JSON.stringify(result,null,2)+"\n");
fs.writeFileSync(path.join(output,"AUTHOR_REPRODUCTION_RECEIPT.json"),JSON.stringify(receipt,null,2)+"\n");
fs.writeFileSync(path.join(output,"LOCAL_COMPLETE_BODY_BINDINGS.json"),JSON.stringify({schema:1,rows:reads},null,2)+"\n");
fs.writeFileSync(path.join(output,"CURRENT_ACTUAL_ROWS.json"),JSON.stringify(current_rows,null,2)+"\n");
console.log(JSON.stringify(receipt));
if(!exact||result.failed_count)process.exitCode=1;
