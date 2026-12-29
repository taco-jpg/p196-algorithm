function review229r1A(){
const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
const c=load("root229r1_control_carrier"),f=c.files,d=load("root229r1_control_descriptor"),rb=load("root229r1_control_readback"),base=load("root229_controller_files"),checks=[];
const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root229r1_root_current_control_checks",checks);};
const eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
const pins=Object.fromEntries(c.manifest.map(x=>[x.path,x])),rows=[...rb.individual_new_whole_readbacks,...rb.exact_existing_body_reuses],fps={};
ck("160 complete bodies",Object.keys(f).length===160&&c.manifest.length===160&&rows.length===160);
for(const [p,raw]of Object.entries(f)){fps[p]=H.fingerprint(raw);ck("whole candidate:"+p,eq(fps[p],pins[p])&&eq(fps[p],rows.find(x=>x.path===p)));}
ck("whole carrier exact descriptor",eq(H.fingerprint(load("root229r1_control_carrier_raw")),d.complete_custody.carrier));
ck("whole readback exact descriptor",eq(H.fingerprint(load("root229r1_control_readback_raw")),d.complete_custody.whole_readback));
for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt"])ck("actual229 whole baseline:"+p,f["history/original229/"+p]===base[p]);
const dx=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]),repl=(s,b,a,n)=>{if(!b||s.split(b).length-1!==n)throw Error("Exact occurrence count");return s.split(b).join(a);};
for(const [name,ops,p]of [["runner",dx.runner_operations,"HOSTED_RUNNER.py"],["workflow",dx.workflow_operations,"HOSTED_WORKFLOW.yml.txt"]]){
 let fw=f["history/original229/"+p];for(const op of ops)fw=repl(fw,op.before,op.after,op.count);ck(name+" whole forward repair delta",fw===f[p]);
 let inv=f[p];for(const op of [...ops].reverse())inv=repl(inv,op.after,op.before,op.count);ck(name+" whole inverse repair delta",inv===f["history/original229/"+p]);
}
ck("only6runner5workflow groups",dx.runner_operations.length===6&&dx.workflow_operations.length===5);
const inp=JSON.parse(f["INPUT_BINDINGS.json"]);for(const [name,pin]of Object.entries(inp.pins))ck("operative pin:"+name,eq(fps[inp.pin_paths[name]],pin));
store("root229r1_controller_files",f);store("root229r1_candidate_fingerprints",fps);return{checks:checks.length,failed:checks.filter(x=>!x.pass)};
}