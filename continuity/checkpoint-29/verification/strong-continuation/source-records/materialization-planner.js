return function planStrongController(H,providers,baseCommitRaw,mapRaw,configRaw,dataRaw,bindingResultRaw,wholeCreateAck){
"use strict";
const checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error("CONTROL_PLAN:"+id);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const B=JSON.parse(baseCommitRaw),M=JSON.parse(mapRaw),C=JSON.parse(configRaw),D=JSON.parse(dataRaw),R=JSON.parse(bindingResultRaw),prefix="docs/audit/migrations/final-full-gate";
function treeId(entries){const order=entries.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});const chunks=order.map(e=>{const q=H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),u=new Uint8Array(q.length+20);u.set(q);for(let i=0;i<20;i++)u[q.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return u;});const size=chunks.reduce((n,b)=>n+b.length,0),head=H.utf8("tree "+size+"\0"),out=new Uint8Array(head.length+size);out.set(head);let off=head.length;for(const q of chunks){out.set(q,off);off+=q.length;}return H.sha1(out);}
const entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}),trees={};
ck("base-controller",B.sha==="0c82e3a9046ee9db59b612eefedf897d776b4308"&&B.tree.sha==="a1b5bc3145305b8d4f1ad7f62aa4f4d2190a717d"&&B.parents.length===1&&B.parents[0].sha==="b283d2db20630113f53ca5f8ceff7d8212218480");
for(const [p,v]of Object.entries(providers)){const body=JSON.parse(v.complete_utf8);ck("provider-pin/"+p,eq(H.pin(v.complete_utf8),v.identity));ck("provider-tree/"+p,body.sha===v.sha&&body.truncated===false&&treeId(body.tree)===v.sha);trees[p]={sha:v.sha,entries:body.tree.map(entry)};}
ck("root-joins-commit",trees[""].sha===B.tree.sha);
for(const p of Object.keys(trees).filter(p=>p!=="")){const i=p.lastIndexOf("/"),parent=i<0?"":p.slice(0,i),leaf=p.slice(i+1);ck("directory-chain/"+p,trees[parent].entries.some(e=>e.path===leaf&&e.type==="tree"&&e.sha===trees[p].sha));}
const inputs=trees[prefix+"/inputs"],control=trees[prefix];
ck("new-strong-input-root-absent",!inputs.entries.some(e=>e.path==="strong-compilation-progress"));
ck("runtime-authorization-not-tracked",!control.entries.some(e=>e.path==="compiler-policy-authorization.json"));
ck("whole-binding-created-with-exact-id",wholeCreateAck.isError===false&&wholeCreateAck.structuredContent?.sha===R.current_binding.git_blob&&R.current_binding.git_blob==="e350b1eb73bdc61234f9e8aa69421b25222eec37");
ck("genuine-DATA",H.pin(dataRaw).git_blob==="48c8710c5aac270302e3244381081c52da969647"&&C.original_DATA.git_blob===H.pin(dataRaw).git_blob&&D.native_acceptance===false);
const ops=[];
for(const n of Object.keys(M.current_controls).sort()){
 const at=n.lastIndexOf("/"),dir=at<0?prefix:prefix+"/"+n.slice(0,at),name=n.slice(at+1),prior=trees[dir].entries.find(e=>e.path===name),old=M.original_controls[n],cur=M.current_controls[n];
 ck("complete-control-before/"+n,prior?.mode==="100644"&&prior.type==="blob"&&prior.sha===old.git_blob&&prior.size===old.bytes);
 if(M.changed.includes(n))ops.push({path:prefix+"/"+n,status:"M",before:{mode:prior.mode,type:prior.type,sha:prior.sha,size:prior.size},after:{mode:"100644",type:"blob",sha:cur.git_blob,size:cur.bytes},whole_before:old,whole_after:cur});
 else ck("literal-control/"+n,eq(old,cur));
}
const oldBinding=control.entries.find(e=>e.path==="final-binding.json");
ck("whole-original-binding-before",oldBinding?.sha===C.binding.git_blob&&oldBinding.size===C.binding.bytes&&oldBinding.mode==="100644");
ops.push({path:prefix+"/final-binding.json",status:"M",before:{mode:"100644",type:"blob",sha:oldBinding.sha,size:oldBinding.size},after:{mode:"100644",type:"blob",sha:R.current_binding.git_blob,size:R.current_binding.bytes},whole_before:C.binding,whole_after:R.current_binding});
for(const [name,v]of [...Object.entries(C.files),["Root-DATA.json",{identity:H.pin(dataRaw)}]].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)){
 ck("safe-exact-donor-path/"+name,/^[A-Za-z0-9][A-Za-z0-9.-]*\.json$/.test(name)&&!name.includes(".."));
 const p=v.identity;ops.push({path:prefix+"/inputs/strong-compilation-progress/"+name,status:"A",before:null,after:{mode:"100644",type:"blob",sha:p.git_blob,size:p.bytes},whole_after:p});
}
ops.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
ck("exact20-operations",ops.length===20&&ops.filter(o=>o.status==="A").length===14&&ops.filter(o=>o.status==="M").length===6);
const work=Object.fromEntries(Object.entries(trees).map(([p,v])=>[p,{sha:v.sha,entries:v.entries.map(e=>({...e}))}])),created=prefix+"/inputs/strong-compilation-progress";work[created]={sha:null,entries:[]};
const changed=new Set();
for(const op of ops){const at=op.path.lastIndexOf("/"),dir=op.path.slice(0,at),leaf=op.path.slice(at+1),v=work[dir],idx=v.entries.findIndex(e=>e.path===leaf);if(op.status==="M"){ck("exact-op-before/"+op.path,idx>=0&&eq({mode:v.entries[idx].mode,type:v.entries[idx].type,sha:v.entries[idx].sha,size:v.entries[idx].size},op.before));v.entries[idx]={path:leaf,...op.after};}else{ck("exact-op-absence/"+op.path,idx<0);v.entries.push({path:leaf,...op.after});}let d=dir;while(true){changed.add(d);if(!d)break;const slash=d.lastIndexOf("/");d=slash<0?"":d.slice(0,slash);}}
const paths=[...changed].sort((a,b)=>b.split("/").filter(Boolean).length-a.split("/").filter(Boolean).length||(a<b?-1:a>b?1:0)),recipes=[];
for(const p of paths){const v=work[p],sha=treeId(v.entries);recipes.push({path:p,before:trees[p]?.sha??null,after:sha,entries:v.entries.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)});v.sha=sha;if(p){const i=p.lastIndexOf("/"),parent=i<0?"":p.slice(0,i),name=p.slice(i+1),idx=work[parent].entries.findIndex(e=>e.path===name),e={path:name,mode:"040000",type:"tree",sha};if(idx<0)work[parent].entries.push(e);else work[parent].entries[idx]=e;}}
ck("seven-typed-directories",recipes.length===7);
const boundaries=[];
for(const rec of recipes.filter(r=>r.before!==null)){for(const e of trees[rec.path].entries){const p=rec.path?rec.path+"/"+e.path:e.path;if(changed.has(p)||ops.some(o=>o.path===p))continue;const after=work[rec.path].entries.find(x=>x.path===e.path);ck("untouched-boundary/"+p,eq(e,after));boundaries.push({path:p,entry:e});}}
ck("eleven-untouched-boundaries",boundaries.length===11);
const reverse=Object.fromEntries(Object.entries(work).map(([p,v])=>[p,{sha:v.sha,entries:v.entries.map(e=>({...e}))}]));
for(const op of ops.slice().reverse()){const i=op.path.lastIndexOf("/"),p=op.path.slice(0,i),n=op.path.slice(i+1),idx=reverse[p].entries.findIndex(e=>e.path===n);if(op.status==="A")reverse[p].entries.splice(idx,1);else reverse[p].entries[idx]={path:n,...op.before};}
for(const p of paths){if(p===created){ck("new-directory-empty-on-inverse",reverse[p].entries.length===0);const i=p.lastIndexOf("/"),par=p.slice(0,i),n=p.slice(i+1);reverse[par].entries=reverse[par].entries.filter(e=>e.path!==n);continue;}const sha=treeId(reverse[p].entries);ck("inverse-tree/"+p,sha===trees[p].sha);if(p){const i=p.lastIndexOf("/"),par=i<0?"":p.slice(0,i),n=p.slice(i+1);reverse[par].entries.find(e=>e.path===n).sha=sha;}reverse[p].sha=sha;}
ck("whole-root-inverse",reverse[""].sha===B.tree.sha);
return{schema:"p196.strong-full-controller-materialization-plan.v1",status:"DETERMINISTIC_SOURCE_PLAN_NO_COMMIT_OR_REFERENCE_CREATED",conditions:checks.length,checks,base:{commit:B.sha,tree:B.tree.sha},ordered_parents:[B.sha],prospective_tree:work[""].sha,current_binding:R.current_binding,current_binding_parts_index:null,operations:ops,typed_directory_recipes:recipes,unchanged_boundaries:boundaries,whole_root_inverse:B.tree.sha,complete_before_providers:providers,complete_base_commit_provider:{identity:H.pin(baseCommitRaw),complete_utf8:baseCommitRaw},source_candidate:C.candidate,Root_DATA:H.pin(dataRaw),donor_configuration:H.pin(configRaw),complete_binding_derivation:H.pin(bindingResultRaw),counts:{added:14,modified:6,deleted:0,changed_directories:7,untouched_boundaries:11},native_source_candidate_changed:false,actual_control_commit:null,actual_control_tree:null,authority:null,rendered_active_workflow:null,ref_updates:[],qualification:"Only the detached immutable controller source is planned. The candidate b283 mathematical tree is unchanged. All old controller inputs, literal audits and vendor sources remain preserved. The new whole wire has exact blob-create acknowledgement; complete bounded parts are independently read back. Root must materialize and read back actual trees/commit, then issue fresh authority before rendering/activation."};
};