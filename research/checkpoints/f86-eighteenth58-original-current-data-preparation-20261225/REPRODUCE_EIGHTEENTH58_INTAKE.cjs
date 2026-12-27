#!/usr/bin/env node
"use strict";
/* Saved-file DATA only. This wrapper never invokes a subprocess or a network API. */
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm"),crypto=require("node:crypto");
const args=process.argv.slice(2);if(args.length!==3)throw Error("usage: node REPRODUCE_EIGHTEENTH58_INTAKE.cjs PREPARATION_DIR ROOT_ORIGINAL_INPUT_DIR NEW_OUTPUT_DIR");
const packet=fs.realpathSync(args[0]),inputRoot=fs.realpathSync(args[1]),outputRoot=path.resolve(args[2]);
function safeRelative(p){return typeof p==="string"&&p.length>0&&!path.isAbsolute(p)&&!p.includes("\\")&&!p.includes("\0")&&!p.includes(":")&&!p.split("/").some(x=>x===""||x==="."||x==="..");}
function existing(root,p){if(!safeRelative(p))throw Error("unsafe input path");const x=fs.realpathSync(path.join(root,p));if(!x.startsWith(root+path.sep))throw Error("input outside root");return x;}
const strictUTF8=b=>new TextDecoder("utf-8",{fatal:true}).decode(b);
const read=(root,p)=>strictUTF8(fs.readFileSync(existing(root,p)));
const fingerprint=b=>({bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob_sha1:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")});
const manifest=JSON.parse(read(packet,"SOURCE_MANIFEST.json")),files={};
for(const row of manifest.files){const b=fs.readFileSync(existing(packet,row.path)),fp=fingerprint(b);if(!["bytes","sha256","git_blob_sha1"].every(k=>fp[k]===row[k]))throw Error("preparation binding mismatch: "+row.path);files[row.path]=strictUTF8(b);}
const context=vm.createContext({Uint8Array,Uint32Array,Int32Array,ArrayBuffer,DataView,TextDecoder,TextEncoder});
vm.runInContext(files["HASH_HELPERS.js"]+"\nthis.H={utf8,sha1bytes,sha256bytes,fingerprint,canon};",context,{timeout:10000});
vm.runInContext(files["COMPACT_PROJECTION_CODEC.js"]+"\nthis.C={decodeCompactProjection,compactBase64Decode,compactUTF8};",context,{timeout:10000});
vm.runInContext(files["VERIFY_EIGHTEENTH58_ORIGINAL.js"]+"\nthis.V=verifyEighteenth58Original;",context,{timeout:10000});
vm.runInContext(files["PREPARATION_CHECKER.js"]+"\nthis.P=verifyEighteenth58Preparation;",context,{timeout:10000});
context.files=files;
const prep=vm.runInContext("P(files,H,C,V)",context,{timeout:60000});
if(prep.status!=="PASS_DATA_PREPARATION_ONLY"||JSON.stringify(prep)!==JSON.stringify(JSON.parse(files["PREPARATION_DATA_REPORT.json"])))throw Error("preparation report mismatch");
const rootInputText=read(inputRoot,"ROOT_INPUT.json"),rootInput=JSON.parse(rootInputText),names=rootInput.files||{};
for(const key of ["original_log","active_pins","current_control_review","run_metadata","job_metadata"])if(!safeRelative(names[key]))throw Error("missing saved Root input "+key);
const loaded=Object.fromEntries(Object.entries(names).map(([key,p])=>[key,read(inputRoot,p)]));
const E=JSON.parse(files["CONTEXT.json"]),reference=Object.fromEntries(Object.keys(E.reference_bindings).map(p=>[p,files["reference/"+p]]));
context.intake={context:E,actual:rootInput.actual,original_log:loaded.original_log,active_pins_text:loaded.active_pins,control_review_text:loaded.current_control_review,control_review_commit:rootInput.control_review_commit,run_metadata:JSON.parse(loaded.run_metadata),job_metadata:JSON.parse(loaded.job_metadata),reference,decoder_source:files["COMPACT_PROJECTION_CODEC.js"]};
fs.mkdirSync(outputRoot,{recursive:false});
function save(p,b){if(!safeRelative(p))throw Error("unsafe output path");const f=path.join(outputRoot,p);fs.mkdirSync(path.dirname(f),{recursive:true});fs.writeFileSync(f,b,{flag:"wx"});}
save("ROOT_INPUT.json",rootInputText);save("ORIGINAL_JOB_LOG.txt",loaded.original_log);save("ACTIVE_GATE_PINS.json",loaded.active_pins);save("GENUINE_CONTROL_REVIEW.json",loaded.current_control_review);save("ORIGINAL_RUN_METADATA.json",loaded.run_metadata);save("ORIGINAL_JOB_METADATA.json",loaded.job_metadata);
let report;try{report=vm.runInContext("V(intake,H,C)",context,{timeout:120000});}catch(error){report={schema:1,status:"DATA_VERIFIER_EXCEPTION",error:String(error),native_acceptance:false,original_endpoint_requests:0,project_processes_executed:0};}
const decoded=report.decoded_files||report.files||[],rows=[];
for(const row of decoded){const b=Buffer.from(row.base64,"base64"),fp=fingerprint(b);if(fp.bytes!==row.bytes||fp.sha256!==row.sha256||fp.git_blob_sha1!==row.git_blob_sha1)throw Error("decoded identity mismatch");save("selected_originals/"+row.path,b);rows.push({path:"selected_originals/"+row.path,...fp,crc32:row.crc32,original_zip_mode:row.original_zip_mode,original_zip_mode_raw:row.original_zip_mode_raw,original_permission_mode:row.original_permission_mode});}
delete report.decoded_files;delete report.files;
report.selected_original_files=rows;
save("INDEPENDENT_DATA_REPORT.json",JSON.stringify(report,null,2)+"\n");save("PREPARATION_REPRODUCED.json",JSON.stringify(prep,null,2)+"\n");
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count||0,failed:report.failed?.length||0,selected_files:rows.length,native_acceptance:false})+"\n");
if(report.status!=="PASS_EIGHTEENTH58_ORIGINAL_DATA_FOR_ROOT_ADMISSION_REVIEW")process.exitCode=2;
