"use strict";
function runReturned(readText){
 const hm={exports:{}};new Function("module",readText("hash_runtime.cjs"))(hm);const H=hm.exports.H;
 const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const manifest=JSON.parse(readText("INPUTS_MANIFEST.json"));let text="",fragmentChecks=0;
 manifest.parts.forEach((p,i)=>{const raw=readText(p.path);if(!samePin(H(raw),p))throw Error("Fragment pin "+p.path);fragmentChecks++;const f=JSON.parse(raw);if(f.index!==i||f.schema!=="p196-complete-input-fragment-v1")throw Error("Fragment index");fragmentChecks++;text+=f.text;});
 if(!samePin(H(text),manifest.combined_input_pin))throw Error("Combined input pin");fragmentChecks++;
 const input=JSON.parse(text);if(input.records.length!==manifest.record_count)throw Error("Complete reference count");fragmentChecks++;
 if(input.records.reduce((n,r)=>n+r.pin.bytes,0)!==manifest.whole_reference_bytes)throw Error("Reference bytes");fragmentChecks++;
 const cm={exports:{}};new Function("module",readText("check_source.cjs"))(cm);
 const result=cm.exports.run(input,H);if(result.failed)throw Error(JSON.stringify(result.failures));
 return {schema:"p196-complete-returned-source-reproduction-v1",source_commit:input.source_commit,binding_commit:input.binding_commit,fragment_checks:fragmentChecks,complete_references:input.records.length,whole_reference_bytes:manifest.whole_reference_bytes,result,executions:{lean:0,scalar_enumeration:0,original:0,native:0,parser:0,archive:0,old_suite:0}};
}
module.exports={runReturned};
if(typeof require==="function"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path"),base=process.argv[2]||__dirname;
 const out=runReturned(name=>fs.readFileSync(path.join(base,name),"utf8"));
 process.stdout.write(JSON.stringify(out,null,2)+"\n");
}
