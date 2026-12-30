return function verifyActual(H,actualRaw,R){
"use strict";
const A=JSON.parse(actualRaw),checks=[];
const yes=(v,id)=>{checks.push({id,pass:!!v});if(!v)throw Error("ACTUAL condition failed: "+id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(raw,want,id)=>{const p=H.pin(raw);yes(p.git_blob===want.git_blob&&p.bytes===want.bytes&&p.sha256===want.sha256,id);return p;};
const safe=p=>typeof p==="string"&&!p.startsWith("/")&&!p.endsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>x==="."||x===".."||x==="");
const dirname=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"";
const basename=p=>p.includes("/")?p.slice(p.lastIndexOf("/")+1):p;
const join=(a,b)=>a?(b?a+"/"+b:a):b;
const entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
const norm=es=>es.map(entry).sort((a,b)=>a.path.localeCompare(b.path));
yes(A.schema==="p196.fixed-ae2f-detached-actual.v1","schema");
yes(A.refs===0&&A.original_actions_requests===0&&A.current_native===null&&A.current_python===null&&A.authority===null,"no-runtime-or-ref-credit");
yes(eq(Object.keys(R).sort(),A.required_inputs.map(x=>x.role).sort()),"exact-input-domain");
const I={};
for(let i=0;i<A.required_inputs.length;i++){const x=A.required_inputs[i];yes(typeof R[x.role]==="string","input-body-"+i);pin(R[x.role],x.identity,"input-pin-"+i);I[x.role]=JSON.parse(R[x.role]);}
const S=I.source,ops=I.operations,recipes=I.recipes,bounds=I.boundaries,bp=I["batch-plan"],sr=I["source-replay"],si=I["source-index"];
yes(eq(si.source,A.source)&&eq(si.required_records,S.required_records)&&eq(si.part_groups,S.part_groups),"complete-source-index-binding");
yes(S.expected_tree===A.candidate.tree,"source-tree");
yes(S.canonical_base.commit===A.canonical_base.commit&&S.canonical_base.tree===A.canonical_base.tree,"source-base");
yes(A.candidate.commit==="c7fad6277908f3430d9898dc4613b2b8ca2947e5"&&A.candidate.tree==="3ab7381c3e6c0883cb4134315395afe5d3a3710c","selected-actual");
yes(eq(A.candidate.parents,[A.canonical_base.commit,S.original_interval.after]),"ordered-parents");
yes(ops.length===2720&&recipes.length===1068&&bounds.length===644,"selected-physical-counts");
yes(ops.every(o=>!o.path.includes("/source-history/frozen-original/")),"no-new-frozen-original-destinations");
yes(eq(A.source_failure_preservation,S.history)&&S.history.old_failures_retained===true&&S.history.no_check_relaxation===true,"explicit-preserved-source-failure");
yes(A.typed_scope.existing_opaque_aliases===1556&&A.typed_scope.existing_before_aliases===27&&A.typed_scope.new_frozen_original_destinations===0&&A.typed_scope.workflow_rebinding===false,"exact-existing-alias-and-control-scope");
yes(S.counts.derived_files===73129&&S.counts.base_derived_files===70409&&S.counts.existing_opaque_aliases===1556,"source-derived-counts");
yes(A.counts.derived_files===70409+2720&&A.counts.fresh_census===null,"derived-not-census");
yes(A.counts.excess_over_existing_full_codec===7593&&A.final_full_fit===null,"unbound-final-fit");
for(const role of ["operations","recipes","boundaries","batch-plan"]){const x=S.required_records.find(x=>x.role===role),y=A.required_inputs.find(x=>x.role===role);yes(x&&eq(x.identity,y.identity),"source-selected-"+role);}
yes(sr.conditions===580&&sr.source_conditions===31080&&sr.expected_tree===A.candidate.tree,"source-reproduction-counts");
yes(sr.current_native===null&&sr.current_python===null&&sr.refs===0&&sr.reproduced_outputs===5&&sr.complete_external_reads===140&&eq(sr.source,A.source),"source-reproduction-scope");
const tr=S.records.find(x=>x.role==="tree-helper");pin(tr.complete_utf8,tr.identity,"tree-helper-pin");
const T=new Function(tr.complete_utf8)(),rm=new Map(recipes.map(r=>[r.path,r])),am=new Map(),om=new Map();
yes(rm.size===recipes.length&&rm.has(""),"recipe-domain");
for(let i=0;i<ops.length;i++){const o=ops[i];yes(safe(o.path)&&!om.has(o.path),"op-path-"+i);yes(o.status==="A"&&o.before===null&&o.after.type==="blob"&&["100644","100755","120000"].includes(o.after.mode),"op-add-"+i);yes(o.path.startsWith("research/")||o.path.startsWith("docs/"),"op-scope-"+i);om.set(o.path,o);}
const expectedProviders=recipes.filter(r=>r.before!==null||!rm.has(dirname(r.path))||rm.get(dirname(r.path)).before!==null).map(r=>r.path).sort();
yes(eq(A.complete_directory_providers.map(x=>x.path).sort(),expectedProviders),"minimal-provider-domain");
const put=(p,sha,es,id)=>{yes(!am.has(p),"unique-directory-"+id);yes(rm.has(p)&&rm.get(p).after.sha===sha,"provider-recipe-"+id);yes(T(H,es).sha===sha,"raw-tree-"+id);am.set(p,{sha,entries:es});};
for(let i=0;i<A.complete_directory_providers.length;i++){
 const x=A.complete_directory_providers[i];pin(x.complete_provider_utf8,x.provider_identity,"provider-pin-"+i);
 const p=JSON.parse(x.complete_provider_utf8);yes(p.sha===x.sha&&p.truncated===false&&Array.isArray(p.tree),"complete-provider-"+i);
 yes(x.recursive===(rm.get(x.path).before===null),"provider-mode-"+i);
 const dirs=new Map([["",{sha:p.sha,entries:[]}]]);
 if(x.recursive){for(let j=0;j<p.tree.length;j++){const e=p.tree[j];yes(safe(e.path),"recursive-path-"+i+"-"+j);if(e.type==="tree"){yes(!dirs.has(e.path),"recursive-unique-"+i+"-"+j);dirs.set(e.path,{sha:e.sha,entries:[]});}}}
 const seen=new Set();
 for(let j=0;j<p.tree.length;j++){const e=p.tree[j];yes(safe(e.path)&&!seen.has(e.path),"provider-entry-"+i+"-"+j);seen.add(e.path);const d=dirname(e.path);yes(dirs.has(d)&&(x.recursive||d===""),"provider-parent-"+i+"-"+j);dirs.get(d).entries.push({...e,path:basename(e.path)});}
 let n=0;for(const [d,v]of dirs){put(join(x.path,d),v.sha,v.entries,i+"-"+n++);}
}
yes(am.size===1068,"whole-directory-coverage");
for(let i=0;i<recipes.length;i++){
 const r=recipes[i],a=am.get(r.path);yes(r.path===""||safe(r.path),"recipe-path-"+i);
 yes(T(H,r.after.entries).sha===r.after.sha&&a.sha===r.after.sha&&eq(norm(a.entries),norm(r.after.entries)),"after-recipe-"+i);
 if(r.before!==null)yes(T(H,r.before.entries).sha===r.before.sha,"before-recipe-"+i);
 yes(r.inverse===(r.before===null?null:r.before.sha),"inverse-selector-"+i);
 for(let j=0;j<r.after.entries.length;j++){const e=r.after.entries[j],v=a.entries.find(x=>x.path===e.path);if(e.size!==undefined)yes(v.size===e.size,"actual-size-"+i+"-"+j);}
 if(r.path){const parent=rm.get(dirname(r.path));yes(parent&&parent.after.entries.some(e=>e.path===basename(r.path)&&e.type==="tree"&&e.sha===r.after.sha),"after-root-chain-"+i);if(r.before!==null)yes(parent.before&&parent.before.entries.some(e=>e.path===basename(r.path)&&e.type==="tree"&&e.sha===r.before.sha),"before-root-chain-"+i);}
}
const visited=new Set(),actualOps=[],actualBounds=[];
function walk(path){
 const r=rm.get(path);yes(r&&!visited.has(path),"walk-"+visited.size);visited.add(path);
 const bm=new Map((r.before?.entries||[]).map(e=>[e.path,e])),after=am.get(path),nm=new Map(after.entries.map(e=>[e.path,e]));
 const names=[...new Set([...bm.keys(),...nm.keys()])].sort(),changed=[];
 for(const name of names){const b=bm.get(name),a=nm.get(name),p=join(path,name);
  if(b&&a&&eq(entry(b),entry(a))){actualBounds.push({parent:path,...entry(a)});continue;}
  changed.push(name);
  yes(!!a,"no-deletion-"+p);
  if(a.type==="tree"){yes((!b||b.type==="tree")&&rm.has(p),"changed-tree-"+p);walk(p);}
  else{yes(!b,"no-modification-"+p);actualOps.push({path:p,status:"A",before:null,after:{mode:a.mode,type:a.type,sha:a.sha,size:a.size}});}
 }
 yes(eq(changed,r.changed_entries.slice().sort()),"changed-entries-"+path);
}
walk("");
yes(visited.size===1068,"all-recipes-connected");
const sortPath=a=>a.slice().sort((x,y)=>x.path.localeCompare(y.path));
const opNorm=o=>({path:o.path,status:o.status,before:o.before,after:o.after});
yes(eq(sortPath(actualOps),sortPath(ops.map(opNorm))),"complete-2720-leaf-delta");
const bkey=b=>join(b.parent,b.path),sortBounds=a=>a.slice().sort((x,y)=>bkey(x).localeCompare(bkey(y)));
const boundNorm=b=>({parent:b.parent,path:b.path,mode:b.mode,type:b.type,sha:b.sha});
yes(eq(sortBounds(actualBounds.map(boundNorm)),sortBounds(bounds.map(boundNorm))),"complete-644-boundaries");
yes(bounds.filter(b=>b.size!==undefined).length===4,"selected-supplied-boundary-size-domain");
for(let i=0;i<bounds.length;i++){const b=bounds[i];if(b.size!==undefined)yes(am.get(b.parent)?.entries.find(e=>e.path===b.path)?.size===b.size,"actual-unchanged-boundary-size-"+i);}
const inverse=new Map();
for(const r of recipes.slice().sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.localeCompare(a.path))){
 const es=am.get(r.path).entries.map(entry),out=[];
 for(const e of es){const p=join(r.path,e.path);if(e.type==="tree"&&rm.has(p)){yes(inverse.has(p),"inverse-child-"+p);const old=inverse.get(p);if(old!==null)out.push({...e,sha:old});}else if(om.has(p)){yes(e.type==="blob"&&om.get(p).before===null,"inverse-added-leaf-"+p);}else out.push(e);}
 if(r.before===null){yes(out.length===0,"inverse-new-directory-"+r.path);inverse.set(r.path,null);}
 else{const h=T(H,out);yes(h.sha===r.before.sha&&eq(norm(out),norm(r.before.entries)),"whole-inverse-"+r.path);inverse.set(r.path,h.sha);}
}
yes(inverse.get("")===A.canonical_base.tree,"whole-root-inverse");
const root=rm.get(""),protectedNames=root.before.entries.filter(e=>!["docs","research"].includes(e.path));
yes(protectedNames.every(e=>root.after.entries.some(a=>eq(entry(a),entry(e)))),"all-other-root-boundaries-literal");
yes(root.before.entries.find(e=>e.path==="lean").sha==="92fcf88beff78845bd7f0ae1b1024b0496922c49","literal-active-lean");
yes(bp.steps.length===11&&bp.max_operations_per_request===250&&bp.total_operations===2720,"bounded-batch-plan");
yes(A.materialization.next===11&&A.materialization.failures.length===0&&A.materialization.receipts.length===11,"all-creation-acks");
let prev=A.canonical_base.tree,at=0;
for(let i=0;i<bp.steps.length;i++){
 const b=bp.steps[i],r=A.materialization.receipts[i];yes(b.index===i+1&&b.start===at&&b.count===b.end-b.start&&b.count<=250&&b.before_tree===prev,"batch-chain-"+i);
 const request={repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:b.before_tree,tree_elements:ops.slice(b.start,b.end).map(o=>({path:o.path,mode:o.after.mode,type:o.after.type,sha:o.after.sha}))};
 yes(eq(r.request,request)&&r.step===b.index&&r.expected_tree===b.after_tree,"exact-batch-request-"+i);
 yes(r.response.isError===false&&r.response.structuredContent.sha===b.after_tree,"actual-batch-response-"+i);
 at=b.end;prev=b.after_tree;
}
yes(at===2720&&prev===A.candidate.tree,"final-batch-tree");
const commitBodies={};
for(let i=0;i<A.complete_commit_providers.length;i++){const x=A.complete_commit_providers[i];pin(x.complete_provider_utf8,x.provider_identity,"commit-provider-pin-"+i);const p=JSON.parse(x.complete_provider_utf8);yes(p.sha===x.requested_commit&&p.tree&&Array.isArray(p.parents),"complete-commit-provider-"+i);commitBodies[p.sha]=p;}
yes(Object.keys(commitBodies).length===3,"commit-provider-domain");
const cp=commitBodies[A.candidate.commit],base=commitBodies[A.canonical_base.commit],upstream=commitBodies[S.original_interval.after];
yes(cp.tree.sha===A.candidate.tree&&eq(cp.parents.map(x=>x.sha),A.candidate.parents),"actual-commit-tree-parents");
yes(base.tree.sha===A.canonical_base.tree&&upstream.tree.sha===S.original_interval.after_tree,"actual-parent-root-bindings");
yes(A.commit_creation.response.isError===false&&A.commit_creation.response.structuredContent.sha===A.candidate.commit,"actual-commit-ack");
yes(A.commit_creation.request.tree_sha===cp.tree.sha&&A.commit_creation.request.parent_sha===cp.parents[0].sha&&eq(A.commit_creation.request.additional_parent_shas,cp.parents.slice(1).map(x=>x.sha))&&A.commit_creation.request.message===cp.message,"exact-commit-request");
const m=A.manifest_creation,mi=JSON.parse(S.records.find(x=>x.role==="manifest-index").complete_utf8),mo=ops.find(o=>o.path===A.manifest_path);
yes(eq(m.input_identity,mi.whole)&&m.response.isError===false&&m.response.structuredContent.sha===mi.whole.git_blob,"manifest-object-created");
yes(mo.after.sha===mi.whole.git_blob&&mo.after.size===mi.whole.bytes,"manifest-current-leaf");
yes(m.whole_blob_get_performed===true&&m.whole_blob_get_complete===true&&eq(m.whole_readback_identity,mi.whole)&&mi.parts.length===15,"bounded-manifest-custody-qualified");
return {schema:"p196.fixed-ae2f-actual-checks.v1",pass:true,conditions:checks.length,checks,source:A.required_inputs.find(x=>x.role==="source").identity,actual_commit:A.candidate.commit,actual_tree:A.candidate.tree,ordered_parents:A.candidate.parents,counts:{physical_added:actualOps.length,physical_modified:0,physical_deleted:0,directories:am.size,literal_boundaries:actualBounds.length,complete_providers:A.complete_directory_providers.length,derived_files:73129,fresh_census:null},inverse_root:inverse.get(""),git_commit_raw_reconstruction_claimed:false,current_python:null,current_native:null,authority:null,refs:0};
};