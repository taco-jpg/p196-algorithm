function independentReceiver6Boundaries(I){
const tests=[],add=(id,expected,fn)=>{let actual;try{actual=!!fn();}catch{actual=false;}tests.push({id,expected,actual,pass:actual===expected});},clone=x=>JSON.parse(JSON.stringify(x));
const cases=["run-52148455639","run-52155028193"].map(n=>JSON.parse(I.files["cases/"+n+"/CASE.json"])),P=JSON.parse(I.files["RECEIVE_PLAN.json"]);
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const mutable=new Set(["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]),projection=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!mutable.has(k)));
add("frozen identity fields may bind",true,()=>{const x={...P,status:"FROZEN_TWO_ORIGINAL_RECEIVE",activation_base:"a".repeat(40),reviewed_source_commit:I.source_commit,prepared_plan_sha256:"b".repeat(64)};return eq(projection(x),projection(P));});
for(const[k,v]of[["original_download_limit",3],["per_original_download_limit",2],["automatic_retry",true],["native_processes",1],["selected_member_count",49],["full_endpoint_count",9],["output_prefix",P.output_prefix+"-other"],["forbidden_active_workflows",[]]])add("frozen scope rejects "+k,false,()=>eq(projection({...P,[k]:v}),projection(P)));
const safe=s=>typeof s==="string"&&!!s&&!s.startsWith("/")&&!s.includes("\0")&&!s.includes("\\")&&s.split("/").every(x=>x&&x!=="."&&x!=="..");
for(const [p,yes]of[["members/actual.olean",true],["/members/actual.olean",false],["members/../actual.olean",false],["members//actual.olean",false],["members/./actual.olean",false],["members/actual.olean/",false],["members\\actual.olean",false]])add("canonical path "+JSON.stringify(p),yes,()=>safe(p));
const exact=(x,p)=>x.bytes===p.bytes&&x.sha256===p.sha256;
for(let g=0;g<2;g++){const c=cases[g],zip={bytes:c.original.zip_bytes,sha256:c.original.zip_sha256};add("exact ZIP "+g,true,()=>exact(zip,zip));add("cross-group ZIP "+g,false,()=>exact({bytes:cases[1-g].original.zip_bytes,sha256:cases[1-g].original.zip_sha256},zip));add("one byte ZIP overrun "+g,false,()=>exact({...zip,bytes:zip.bytes+1},zip));}
const m=cases[1].providers.find(x=>x.object.bytes===4572216).object;
for(const [n,expected]of[[4572216,true],[4572215,false],[4572217,false],[4194304,false]])add("measured object byte boundary "+n,expected,()=>exact({...m,bytes:n},m));
const request=(n,total,state)=>n===0&&total<2&&state==="UNREQUESTED0";
add("first original unrequested",true,()=>request(0,0,"UNREQUESTED0"));
add("second original unrequested",true,()=>request(0,1,"UNREQUESTED0"));
for(const s of["UNKNOWN_NO_RETRY","CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED","CLOSED_VERIFIED_PUBLICATION_INCOMPLETE","CLOSED_VERIFIED_PUBLISHED"])add("spent state never retried "+s,false,()=>request(1,1,s));
add("third original request forbidden",false,()=>request(0,2,"UNREQUESTED0"));
const first=JSON.parse(I.author.groups[1].inputs.files.acceptance.text).stages.find(x=>x.name==="02-replay"),c=cases[1],provider=c.providers[1];
const stagePredicate=s=>s.status==="PASS"&&s.kind==="replay"&&s.module===provider.module&&s.returncode===0&&s.failure===null&&!s.warning_seen&&!s.timed_out&&!s.interrupted&&s.dependency_context_sha256===c.dependency_context_sha256&&eq(s.object_hashes_before,s.object_hashes_after)&&eq(s.object_hashes_after[provider.module],provider.object)&&s.address_space_limit_bytes===8589934592&&s.environment.LEAN_NUM_THREADS==="1";
add("saved exact replay metadata",true,()=>stagePredicate(first));
for(const[k,v]of[["warning_seen",true],["returncode",1],["dependency_context_sha256","0".repeat(64)],["address_space_limit_bytes",17179869184]])add("stage mutation "+k,false,()=>stagePredicate({...first,[k]:v}));
add("replay substituted object rejected",false,()=>{const x=clone(first);x.object_hashes_after[provider.module].sha256="0".repeat(64);return stagePredicate(x);});
add("replay thread widening rejected",false,()=>{const x=clone(first);x.environment.LEAN_NUM_THREADS="2";return stagePredicate(x);});
const api=(method,path)=>method==="POST"?["git/blobs","git/trees","git/commits"].includes(path):method==="GET"&&(/^git\/(?:commits|trees)\/[0-9a-f]{40}$/.test(path)||cases.some(c=>["actions/artifacts/"+c.original.artifact_id,"actions/artifacts/"+c.original.artifact_id+"/zip","actions/runs/"+c.original.run_id,"actions/runs/"+c.original.run_id+"/jobs?filter=all&per_page=100"].includes(path)));
for(const [method,path,expected]of[["GET","actions/artifacts/17991352850/zip",true],["GET","actions/artifacts/17994600286/zip",true],["GET","actions/artifacts/17986867919/zip",false],["GET","actions/jobs/161274610555/logs",false],["PATCH","git/refs/heads/main",false],["POST","git/commits",true]])add("bounded API "+method+" "+path,expected,()=>api(method,path));
return {schema:"p196-r134-receiver6-independent-boundary-models-v1",status:tests.every(x=>x.pass)?"PASS":"FAIL",checks_passed:tests.filter(x=>x.pass).length,checks_failed:tests.filter(x=>!x.pass).length,tests,qualification:"Independent JavaScript predicate models linked to inspected Python guards; no Python execution, native process, original request, synthetic proof data or archive payload."};
}