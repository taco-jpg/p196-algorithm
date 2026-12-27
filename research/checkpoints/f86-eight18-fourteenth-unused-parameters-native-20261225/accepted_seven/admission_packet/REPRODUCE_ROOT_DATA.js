"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const fp=t=>{const b=Buffer.from(t,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob_sha1:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex"),mode:"100644"};};
const H={fingerprint:fp},ctx=JSON.parse(read("ROOT_DATA_INPUTS.json"));
const run=(f,c)=>new Function("ctx","H",read(f)+";return verifyOriginalPrefixNative(ctx,H);")(c,H);
const current=run("ROOT_DATA_CHECKER.js",ctx),expected=JSON.parse(read("ROOT_DATA_CHECKS.json"));
if(JSON.stringify(current)!==JSON.stringify(expected))throw Error("Current report differs");
const oldCtx={...ctx};delete oldCtx.handoff_text;delete oldCtx.controller_text;
const history=JSON.parse(read("ROOT_DATA_HISTORY.json"));
if(JSON.stringify(fp(JSON.stringify(oldCtx,null,2)+"\n"))!==JSON.stringify(history.initial_context_binding))throw Error("Original context binding differs");
const initial=run("INITIAL_ROOT_DATA_CHECKER.js",oldCtx);
if(JSON.stringify(initial)!==JSON.stringify(JSON.parse(read("INITIAL_ROOT_DATA_CHECKS.json"))))throw Error("Initial failed report differs");
if(current.failed.length||initial.failed.length!==1||initial.failed[0].id!=="exact-current-handoff")throw Error("Unexpected validation result");
console.log(JSON.stringify({status:current.status,current_checks:current.check_count,initial_failed_history_reproduced:true,native_processes:0,network_requests:0}));

