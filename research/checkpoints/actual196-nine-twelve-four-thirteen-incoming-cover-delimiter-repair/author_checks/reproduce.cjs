"use strict";
const fs=require("node:fs"),path=require("node:path");
const {H}=require("./hash_runtime.cjs");
const {run}=require("./check_source.cjs");
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function main(base=__dirname){
 const read=p=>fs.readFileSync(path.join(base,p),"utf8");
 const m=JSON.parse(read("INPUTS_MANIFEST.json"));
 let assembled="",packaging=0;
 for(const p of m.parts){const t=read(p.path);if(!equal(H(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Part pin mismatch "+p.path);const o=JSON.parse(t);if(o.part!==p.part||o.start_utf16!==assembled.length)throw Error("Part order mismatch "+p.path);assembled+=o.chunk;packaging++;}
 if(!equal(H(assembled),m.assembled_input))throw Error("Complete input pin mismatch");packaging++;
 const input=JSON.parse(assembled);if(input.refs.length!==m.complete_references)throw Error("Reference count mismatch");packaging++;
 const result=run(input);
 const expected=JSON.parse(read("CHECKS.json"));
 if(!equal(result,expected))throw Error("Current author result differs from published CHECKS");packaging++;
 if(result.failed)throw Error("Current source checks failed");
 return {schema:"p196-returned-source-author-reproduction-v1",task:"M190R",source_passed:result.passed,source_failed:result.failed,packaging_passed:packaging,packaging_failed:0,complete_references:input.refs.length,source_commit:input.candidate.core,binding_commit:input.candidate.binding,diagnostic_invocations:0,lean_invocations:0,native_invocations:0,parser_invocations:0,archive_requests:0,results:result};
}
module.exports={main};
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
