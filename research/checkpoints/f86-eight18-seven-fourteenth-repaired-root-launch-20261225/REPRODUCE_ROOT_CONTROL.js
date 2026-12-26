"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=__dirname,I=JSON.parse(fs.readFileSync(path.join(root,"ROOT_CONTROL_INPUT.json"),"utf8"));
const fp=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob_sha1:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex"),mode:"100644"}};
const verify=require("./ROOT_CONTROL_CHECKER.js");
const out=verify(I,{fp}),actual=JSON.stringify(out,null,2)+"\n";
const expected=fs.readFileSync(path.join(root,"ROOT_CONTROL_CHECKS.json"),"utf8");
if(actual!==expected)throw Error("Current complete DATA report differs");
const history=JSON.parse(fs.readFileSync(path.join(root,"ROOT_CONTROL_HISTORY.json"),"utf8"));
const initial=new Function(history.initial_checker+";return verifyFiveRootControls;")()(I,{fp});
if(fp(JSON.stringify(initial,null,2)+"\n").sha256!==history.initial_report_binding.sha256)throw Error("Initial DATA history differs");
if(out.failed.length)throw Error("Current DATA checks failed");
console.log(JSON.stringify({status:out.status,current_checks:out.check_count,initial_history_reproduced:true,native_execution:0}));

