import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const base=process.argv[2]||".";
const own=n=>readFileSync(base+"/"+n,"utf8");
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(v,m)=>{if(!v)throw Error(m);};
const I=JSON.parse(own("INPUTS.json")),F=JSON.parse(own("FILES.json")),B={};
for(const[n,p]of Object.entries(F.files))need(eq(H(own(n)),p),"whole author file "+n);
for(const[k,r]of Object.entries(I.references)){B[k]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});need(eq(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"whole ordinary reference "+k);}
const C=Function(own("check_source.js")+";return checkTask52C;")()(B,I,H);
need(C.checks_failed===0&&eq(C,JSON.parse(own("AUTHOR_CHECKS.json"))),"current source checks");
const A=JSON.parse(own("API_BINDINGS.json"));
const AC=Function(own("check_api.js")+";return checkTask52CApi;")()(A,C,I,H);
need(AC.checks_failed===0&&eq(AC,JSON.parse(own("API_CHECKS.json"))),"current API checks");
console.log(JSON.stringify({status:"PASS",source_core:I.source_core,author_source_checks:C.checks_passed,author_api_checks:AC.checks_passed,checks_failed:0,ordinary_references:Object.keys(I.references).length,native_processes:0,old_suite_executions:0,scalar_diagnostic_reexecutions:0}));
