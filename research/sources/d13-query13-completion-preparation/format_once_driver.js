"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto"),vm=require("vm"),zlib=require("zlib");
const root="/dev/shm/d13-packet-query13-completion";
const prep=path.join(root,"preparation");
const hash=raw=>{const b=Buffer.from(raw,"utf8");return {sha256:crypto.createHash("sha256").update(b).digest("hex"),bytes:b.length};};
const gitBlob=b=>crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
const expect=(ok,message)=>{if(!ok)throw Error(message);};
const same=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]);
const filePin=p=>{const b=fs.readFileSync(p);return {blob:gitBlob(b),sha256:crypto.createHash("sha256").update(b).digest("hex"),bytes:b.length};};
const writeOnce=(p,raw)=>{const fd=fs.openSync(p,"wx");try{fs.writeFileSync(fd,raw);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}};
const formatterPin={blob:"3c3d2ae4c633fac3d997f7f0d38548f60af9b439",sha256:"2c38ecca54f5d24a7d0062c95ef12acd7183ac8ac132a2f07d28f2fa031a1a3a",bytes:15929};
const planPin={blob:"9ef93064138031affeffd73b850710d197e57938",sha256:"7c4da7065af50ad7fadff4c2977fabc7be661cfaf902ab014f924a596c36040b",bytes:6794};
expect(process.argv.length===3,"supply the already consumed immutable intent file");
const intentPath=path.resolve(process.argv[2]),intent=JSON.parse(fs.readFileSync(intentPath,"utf8"));
expect(intent.status==="CONSUMED" && intent.guard==="query13_remaining_proof_format01" && intent.invocations===1,"consumed intent");
expect(same(intent.formatter,formatterPin) && same(intent.plan,planPin),"intent source identities");
const sourcePath=path.join(prep,"format_remaining_proofs01.js"),planPath=path.join(prep,"SOURCE_PLAN.json");
expect(same(filePin(sourcePath),formatterPin) && same(filePin(planPath),planPin),"exact frozen formatter and plan");
const plan=JSON.parse(fs.readFileSync(planPath,"utf8"));
const contextPath=path.join(prep,"CONTEXT538.json");
expect(same(filePin(contextPath),plan.accepted_context),"exact accepted538 context");
const ctx=JSON.parse(fs.readFileSync(contextPath,"utf8"));
expect(Object.keys(ctx.modules).length===538 && Object.keys(ctx.files).length===1256,"actual538 counts");
const input={schema:"p196-query13-remaining-proof-format-input-v1",accepted_context:plan.accepted_context,sources:{},pins:plan.source_inputs,originals:{},original_pins:plan.original_sources};
for(const [name,pin] of Object.entries(input.pins)){
 const p=path.join(root,"inputs",name+".lean");expect(same(filePin(p),pin),"source input "+name);input.sources[name]=fs.readFileSync(p,"utf8");
}
for(const [name,pin] of Object.entries(input.original_pins)){
 const p=path.join(root,"inputs",name+".lean");expect(same(filePin(p),pin),"original source "+name);input.originals[name]=fs.readFileSync(p,"utf8");
}
const guardPath=path.join(root,"FORMAT_GUARD.json"),resultPath=path.join(root,"FORMATTED_RESULT.json");
expect(!fs.existsSync(guardPath) && !fs.existsSync(resultPath),"never repeat a formatting attempt");
let state={schema:"p196-query13-remaining-proof-format-guard-v1",guard:intent.guard,status:"RUNNING",invocations:1,formatter:formatterPin,plan:planPin,accepted_context:plan.accepted_context,consumed_intent:filePin(intentPath),formatter_calls:0,compiler_calls:0,checker_calls:0,monitor_calls:0,query_calls:0,object_decodes:0};
writeOnce(guardPath,JSON.stringify(state,null,2)+"\n");
const started=Date.now();
try {
 const source=fs.readFileSync(sourcePath,"utf8");
 const format=vm.runInNewContext("("+source+")",Object.create(null),{timeout:1000});
 expect(typeof format==="function","formatter function");
 state.formatter_calls=1;
 const result=format(input,hash);
 const raw=JSON.stringify(result,null,2)+"\n";
 expect(Buffer.byteLength(raw)<=32*1024*1024,"bounded textual result");
 writeOnce(resultPath,raw);
 const resultPin=filePin(resultPath);
 writeOnce(path.join(root,"FORMATTED_RESULT_PIN.json"),JSON.stringify(resultPin,null,2)+"\n");
 const gz=zlib.gzipSync(Buffer.from(raw,"utf8"),{level:9,mtime:0}),b64=gz.toString("base64")+"\n";
 writeOnce(path.join(root,"FORMATTED_RESULT.json.gz.b64"),b64);
 state={...state,status:"RETURNED",elapsed_ms:Date.now()-started,result:resultPin,result_gzip:{sha256:crypto.createHash("sha256").update(gz).digest("hex"),bytes:gz.length},encoded_result:filePin(path.join(root,"FORMATTED_RESULT.json.gz.b64")),counts:result.counts,never_invoke_again:true};
 writeOnce(path.join(root,"FORMAT_RETURNED.json"),JSON.stringify(state,null,2)+"\n");
 const tmp=guardPath+".returned";writeOnce(tmp,JSON.stringify(state,null,2)+"\n");fs.renameSync(tmp,guardPath);
 console.log(JSON.stringify(state));
} catch(error) {
 const failed={...state,status:"FAILED_DO_NOT_RETRY_SAME_SOURCE",elapsed_ms:Date.now()-started,error:String(error),stack:error.stack};
 writeOnce(path.join(root,"FORMAT_FAILED.json"),JSON.stringify(failed,null,2)+"\n");
 const tmp=guardPath+".failed";writeOnce(tmp,JSON.stringify(failed,null,2)+"\n");fs.renameSync(tmp,guardPath);
 throw error;
}

