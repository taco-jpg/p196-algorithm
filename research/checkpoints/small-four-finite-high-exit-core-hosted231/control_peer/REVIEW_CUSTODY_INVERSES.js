function review231CustodyAndInverses(F,outer,H){
const checks=[];function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
const pin=b=>H.fingerprint(b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const match=(p,b)=>typeof b==="string"&&p.bytes===pin(b).bytes&&p.sha256===pin(b).sha256&&p.git_blob_sha1===pin(b).git_blob_sha1;
ck("outer_descriptor",match(outer.expected_descriptor,outer.descriptor));
ck("outer_carrier",match(outer.expected_carrier,outer.carrier));
ck("outer_readback",match(outer.expected_readback,outer.readback));
const man=JSON.parse(F["FILE_MANIFEST.json"]),obj=JSON.parse(outer.carrier);
ck("carrier_current63",obj.body_count===63&&Object.keys(F).length===63&&same(obj.files,F));
ck("manifest62_plus_self",man.body_count===62&&man.records.length===62&&new Set(man.records.map(x=>x.path)).size===62);
for(const row of man.records)ck("member:"+row.path,match(row,F[row.path]));
ck("manifest_own_carrier_binding",match(obj.manifest,F["FILE_MANIFEST.json"]));
const delta=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]);
ck("runner_group_count16",delta.runner_operations.length===16&&delta.runner_group_count===16);
ck("workflow_group_count7",delta.workflow_operations.length===7&&delta.workflow_group_count===7);
const occurrences=(s,t)=>s.split(t).length-1;
for(const [kind,currentPath,basePath]of[["runner","HOSTED_RUNNER.py","reference/baseline228r1/HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt","reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"]]){
 const old=F[basePath],cur=F[currentPath],ops=delta[kind+"_operations"];
 ck(kind+":baseline_pin",match(delta.baseline[kind],old));ck(kind+":current_pin",match(delta.current[kind],cur));
 let s=old;for(const op of ops){const n=occurrences(s,op.before);ck(kind+":forward:"+op.id,n===op.count,{actual:n,expected:op.count});s=s.split(op.before).join(op.after);}ck(kind+":whole_forward",s===cur);
 s=cur;for(const op of [...ops].reverse()){const n=occurrences(s,op.after);ck(kind+":inverse:"+op.id,n===op.count,{actual:n,expected:op.count});s=s.split(op.after).join(op.before);}ck(kind+":whole_inverse",s===old);
}
const md=JSON.parse(F["EXACT_METADATA_DELTA.json"]);ck("metadata_documents5",md.documents.length===5);
for(const d of md.documents){
const before=F[d.before_path],after=F[d.after_path],b=JSON.parse(before),a=JSON.parse(after);
ck("metadata:"+d.id+":before_pin",match(d.before_pin,before));ck("metadata:"+d.id+":after_pin",match(d.after_pin,after));
ck("metadata:"+d.id+":before_key_order",same(Object.keys(b),d.before_key_order));ck("metadata:"+d.id+":after_key_order",same(Object.keys(a),d.after_key_order));
for(const o of d.operations){ck("metadata:"+d.id+":operation:"+o.key,Object.hasOwn(b,o.key)===o.before_present&&Object.hasOwn(a,o.key)===o.after_present&&(!o.before_present||same(b[o.key],o.before))&&(!o.after_present||same(a[o.key],o.after)));}
function apply(x,reverse){const y={...x};for(const o of d.operations){const present=reverse?o.before_present:o.after_present,val=reverse?o.before:o.after;if(present)y[o.key]=val;else delete y[o.key];}const keys=reverse?d.before_key_order:d.after_key_order;return JSON.stringify(Object.fromEntries(keys.map(k=>[k,y[k]])),null,2)+"\n";}
ck("metadata:"+d.id+":full_forward",apply(b,false)===after);ck("metadata:"+d.id+":full_inverse",apply(a,true)===before);
}
function span(s,a,b){const i=s.indexOf(a);if(i<0)throw Error("Missing span "+a);const j=s.indexOf(b,i+a.length);if(j<0)throw Error("Missing span end "+b);return s.slice(i,j);}
for(const x of delta.protected_native_engine_and_helpers){const a=span(F["HOSTED_RUNNER.py"],x.start_anchor,x.end_anchor),b=span(F["reference/baseline228r1/HOSTED_RUNNER.py"],x.start_anchor,x.end_anchor);ck("protected:"+x.name,a===b&&match(x.pin,a));}
const q=delta.protected_bootstrap_fetch;ck("protected:bootstrap",span(F["HOSTED_WORKFLOW.yml.txt"],q.start_anchor,q.end_anchor)===span(F["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"],q.start_anchor,q.end_anchor)&&match(q.pin,span(F["HOSTED_WORKFLOW.yml.txt"],q.start_anchor,q.end_anchor)));
return {schema:"p196-independent231-custody-inverse-checks-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),native_execution:0,old_suite_runs:0};
}