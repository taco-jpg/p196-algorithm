function review238PhaseOne(input,H) {
const structuredClone=(v)=>v===undefined?undefined:JSON.parse(JSON.stringify(v));
const checks=[], note=(id,ok,evidence)=>{checks.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})});};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(p)=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1});
const samePin=(a,b)=>!!a&&!!b&&eq(pin(a),pin(b));
const {files,descriptor,index,readback,baselineIndex,sourceIndex,baseline}=input;
const ix=new Map(index.members.map(r=>[r.path,r])), rb=new Map(readback.members.map(r=>[r.path,r]));
note("unique_current437_members",index.members.length===437&&ix.size===437);
note("unique_readback437_members",readback.members.length===437&&rb.size===437);
for(const [p,t] of Object.entries(files))note("current_text_binding:"+p,samePin(H.fingerprint(t),ix.get(p)),H.fingerprint(t));
for(const r of index.members)note("readback_origin_join:"+r.path,samePin(r,rb.get(r.path))&&eq(r.origin,rb.get(r.path)?.origin));
for(const b of baselineIndex.members){const matches=index.members.filter(r=>r.retained_original_path===b.path);note("retained_baseline_origin:"+b.path,matches.length===1&&samePin(matches[0],b)&&eq(matches[0].origin,b.origin));}
for(const b of sourceIndex.members){const r=ix.get("reference/source238repair01/"+b.path);note("retained_source_origin:"+b.path,samePin(r,b)&&eq(r?.origin,b.origin));}
const d=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]);
note("six_runner_eight_workflow_groups",d.runner_groups.length===6&&d.workflow_groups.length===8);
for(const [name,groups,pins] of [["HOSTED_RUNNER.py",d.runner_groups,["runner"]],["HOSTED_WORKFLOW.yml.txt",d.workflow_groups,["workflow"]]]){
const b=baseline[name],c=files[name];note("baseline_executable_pin:"+name,samePin(H.fingerprint(b),d.baseline[pins[0]]));note("current_executable_pin:"+name,samePin(H.fingerprint(c),d.current[pins[0]]));
let forward=b;for(const [i,g] of groups.entries()){const count=forward.split(g.before).length-1;note("executable_forward_span:"+name+":"+i,count===(g.count??1),{label:g.label,count});forward=forward.split(g.before).join(g.after);}note("executable_whole_forward:"+name,forward===c);
let inverse=c;for(const [i,g] of [...groups].reverse().entries()){const count=inverse.split(g.after).length-1;note("executable_inverse_span:"+name+":"+i,count===(g.count??1),{label:g.label,count});inverse=inverse.split(g.after).join(g.before);}note("executable_whole_inverse:"+name,inverse===b);
}
const md=JSON.parse(files["EXACT_METADATA_DELTA.json"]);let opN=0,orderN=0;
const get=(o,p)=>p.reduce((x,k)=>x[k],o);
function apply(data,ops,orders,inverse){
let root=structuredClone(data),ok=true;
for(const op of inverse?[...ops].reverse():ops){const parent=get(root,op.path.slice(0,-1)),key=op.path[op.path.length-1];const kind=inverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op;const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
if(kind==="add"){ok=ok&&!Object.prototype.hasOwnProperty.call(parent,key);if(Array.isArray(parent))parent.splice(key,0,structuredClone(after));else parent[key]=structuredClone(after);}
else if(kind==="remove"){ok=ok&&Object.prototype.hasOwnProperty.call(parent,key)&&eq(parent[key],before);if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
else {ok=ok&&Object.prototype.hasOwnProperty.call(parent,key)&&eq(parent[key],before);parent[key]=structuredClone(after);}
}
for(const order of orders){const o=get(root,order.path),keys=inverse?order.before:order.after;ok=ok&&keys.length===Object.keys(o).length&&keys.every(k=>Object.prototype.hasOwnProperty.call(o,k));const sorted={};for(const k of keys)sorted[k]=o[k];if(order.path.length===0)root=sorted;else get(root,order.path.slice(0,-1))[order.path[order.path.length-1]]=sorted;}
return {text:JSON.stringify(root,null,2)+"\n",ok};
}
for(const g of md.groups){opN+=g.operations.length;orderN+=g.object_key_orders.length;const b=baseline[g.path],c=files[g.path];note("metadata_before_pin:"+g.path,samePin(H.fingerprint(b),g.before));note("metadata_after_pin:"+g.path,samePin(H.fingerprint(c),g.after));
const fw=apply(JSON.parse(b),g.operations,g.object_key_orders,false),inv=apply(JSON.parse(c),g.operations,g.object_key_orders,true);
note("metadata_all_forward_preimages:"+g.path,fw.ok,{operations:g.operations.length,orders:g.object_key_orders.length});note("metadata_exact_forward:"+g.path,fw.text===c);
note("metadata_all_inverse_preimages:"+g.path,inv.ok);note("metadata_exact_inverse:"+g.path,inv.text===b);}
note("metadata_counts_9_437_19",md.groups.length===9&&opN===437&&orderN===19,{documents:md.groups.length,operations:opN,orders:orderN});
const ib=JSON.parse(files["INPUT_BINDINGS.json"]);
for(const [k,p] of Object.entries(ib.pin_paths)){const expected=ib.pins[k],r=ix.get(p);note("input_path_pin:"+k,samePin(expected,r),{path:p});}
note("input_pin_key_bijection",eq(Object.keys(ib.pin_paths).sort(),Object.keys(ib.pins).sort()));
note("descriptor_current_targets",samePin(descriptor.runner,H.fingerprint(files["HOSTED_RUNNER.py"]))&&samePin(descriptor.workflow,H.fingerprint(files["HOSTED_WORKFLOW.yml.txt"]))&&samePin(descriptor.inputs,H.fingerprint(files["INPUT_BINDINGS.json"]))&&samePin(descriptor.activation_template,H.fingerprint(files["ACTIVATION.TEMPLATE.json"])));
return {schema:"p196-audit-independent238r1-phase-one-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),operations_reviewed:opN,orders_reviewed:orderN};
}