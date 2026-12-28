import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const base=process.argv[2]||".";
const own=n=>readFileSync(base+"/"+n,"utf8");
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(ok,m)=>{if(!ok)throw Error(m);};
const I=JSON.parse(own("INPUTS.json")),F=JSON.parse(own("FILES.json")),B={};
for(const[n,p]of Object.entries(F.files))need(eq(H(own(n)),p),"whole own file "+n);
for(const[n,r]of Object.entries(I.references)){B[n]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});need(eq(H(B[n]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"whole ordinary reference "+n);}
const C=Function(own("check_source.js")+";return checkTerminalSource;")()(B,I,H);
need(C.checks_failed===0&&eq(C,JSON.parse(own("AUTHOR_CHECKS.json"))),"author source checks");
const A=JSON.parse(own("API_BINDINGS.json"));
const AC=Function(own("check_api.js")+";return checkTerminalApi;")()(A,C,I,H);
need(AC.checks_failed===0&&eq(AC,JSON.parse(own("API_CHECKS.json"))),"author API checks");
const R=JSON.parse(own("AUTHOR_REPORT.json"));
need(R.source_commit===I.core&&R.source_checks_passed===C.checks_passed&&R.api_checks_passed===AC.checks_passed,"author attribution");
need(R.native_acceptance===false&&R.independent_review_pending===true,"source-only qualification");
console.log(JSON.stringify({status:"PASS",source_commit:I.core,author_source_checks:C.checks_passed,author_api_checks:AC.checks_passed,checks_failed:0,complete_ordinary_refs:Object.keys(I.references).length,old_suite_replays:0,new_arithmetic_reruns:0,native_processes:0,independent_review:false}));
