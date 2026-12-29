function review232A(){
const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
const c=load("root232_control_carrier"),f=c.files,d=load("root232_control_descriptor"),rb=load("root232_control_readback"),checks=[];
const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root232_root_current_control_checks",checks);};
const eq=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
const byPath=Object.fromEntries(c.manifest.map(x=>[x.path,x]));
ck("all93 candidate bodies",Object.keys(f).length===93&&c.manifest.length===93&&rb.files.length===93);
for(const [p,raw]of Object.entries(f))ck("whole candidate:"+p,eq(H.fingerprint(raw),byPath[p])&&eq(H.fingerprint(raw),rb.files.find(x=>x.path===p)));
ck("carrier descriptor binding",eq(H.fingerprint(load("root232_control_carrier_raw")),d.complete_custody.carrier));
ck("readback descriptor binding",eq(H.fingerprint(load("root232_control_readback_raw")),d.complete_custody.whole_readback));
const base231=load("root231_controller_files"),base228=load("root228r1t2_controller_files"),dx=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]);
for(const [tag,old]of [["derivation231",base231],["baseline228r1",base228]])for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt"])ck("original exact "+tag+"/"+p,f["reference/"+tag+"/"+p]===old[p]);
const repl=(s,b,a,n)=>{if(!b||s.split(b).length-1!==n)throw Error("Exact occurrence count");return s.split(b).join(a);};
for(const [which,ops,p,old]of [["runner",dx.runner_operations,"HOSTED_RUNNER.py","reference/derivation231/HOSTED_RUNNER.py"],["workflow",dx.workflow_operations,"HOSTED_WORKFLOW.yml.txt","reference/derivation231/HOSTED_WORKFLOW.yml.txt"]]){
 let forward=f[old];for(const op of ops)forward=repl(forward,op.before,op.after,op.count);ck(which+" whole forward current delta",forward===f[p]);
 let inverse=f[p];for(const op of [...ops].reverse())inverse=repl(inverse,op.after,op.before,op.count);ck(which+" whole inverse current delta",inverse===f[old]);
}
ck("only6 current runner and5 workflow groups",dx.runner_operations.length===6&&dx.workflow_operations.length===5);
const section=(raw,s,e)=>{const i=raw.indexOf(s);if(i<0||raw.indexOf(s,i+1)!==-1)throw Error("Unique section start "+s);const j=raw.indexOf(e,i+s.length);if(j<0)throw Error("Missing section end");return raw.slice(i,j);};
for(const x of dx.protected_native_engine_and_helpers){const cur=section(f["HOSTED_RUNNER.py"],x.start_anchor,x.end_anchor),old=section(base228["HOSTED_RUNNER.py"],x.start_anchor,x.end_anchor);ck("unchanged actual engine:"+x.name,cur===old&&eq(H.fingerprint(cur),x.pin));}
const bs=dx.protected_bootstrap_fetch;ck("unchanged transport02 bounded fetch",section(f["HOSTED_WORKFLOW.yml.txt"],bs.start_anchor,bs.end_anchor)===section(base228["HOSTED_WORKFLOW.yml.txt"],bs.start_anchor,bs.end_anchor));
const inp=JSON.parse(f["INPUT_BINDINGS.json"]);for(const [name,pin]of Object.entries(inp.pins))ck("operative pin:"+name,typeof inp.pin_paths[name]==="string"&&eq(H.fingerprint(f[inp.pin_paths[name]]),pin));
store("root232_controller_files",f);return {checks:checks.length,failed:checks.filter(x=>!x.pass)};
}