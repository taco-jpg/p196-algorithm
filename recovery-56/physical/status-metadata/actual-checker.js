return function(H,T,ACTUALraw,PLANraw,RESULTraw,INPUTraw){
"use strict";
const A=JSON.parse(ACTUALraw),P=JSON.parse(PLANraw),R=JSON.parse(RESULTraw),I=JSON.parse(INPUTraw),checks=[];
const ck=(id,v)=>{if(!v)throw Error(id);checks.push(id);};
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const pinOK=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
const tuples=entries=>entries.map(x=>[x.path,x.mode,x.type,x.sha,x.size===undefined?null:x.size]).sort((a,b)=>a[0].localeCompare(b[0]));
ck("ACTUAL-schema",A.schema==="p196.fixed176.authoritative-metadata-ACTUAL.v1");
ck("PLAN-whole",pinOK(H.pin(PLANraw),A.plan));
ck("SOURCE-result-whole",pinOK(H.pin(RESULTraw),A.source_result));
ck("INPUT-whole",pinOK(H.pin(INPUTraw),A.INPUT));
ck("SOURCE-result-plan",pinOK(R.plan,A.plan));
ck("PLAN-input",pinOK(P.input,A.INPUT));
ck("RESULT-input",pinOK(R.input,A.INPUT));
ck("SOURCE-result-scope",R.status==="PASS_SOURCE_AND_PREDICTED_TREE_ONLY"&&R.conditions===1712);
ck("base",eq(A.base,I.base)&&eq(A.base,P.base));
ck("delta",P.operations.length===3&&P.operations.every(o=>o.operation==="M")&&eq(P.counts,{A:0,M:3,D:0,R:0,changed_directories:3,literal_boundaries:154,language_before:507,language_after:514,English_pairs:7,English_spans:171}));
ck("candidate-target",A.candidate.tree===P.predicted_target.tree&&A.candidate.files===124126&&P.predicted_target.files===124126);
ck("sole-source-history-parent",eq(A.candidate.parents,[I.base.commit]));
const parseProvider=(value,label)=>{
 ck("provider-whole:"+label,pinOK(H.pin(value.complete_provider_utf8),value.identity));
 const p=JSON.parse(value.complete_provider_utf8);
 if(Array.isArray(p.tree)){ck("provider-complete:"+label,p.truncated===false);ck("provider-native:"+label,T(H,p.tree).sha===p.sha);ck("provider-unique-paths:"+label,new Set(p.tree.map(x=>x.path)).size===p.tree.length);}
 return p;
};
const c=parseProvider(A.complete_commit_provider,"actual-commit"),bc=parseProvider(A.complete_before_providers.commit,"base-commit");
ck("actual-commit",c.sha===A.candidate.commit&&c.tree.sha===A.candidate.tree);
ck("actual-ordered-parents",eq(c.parents.map(x=>x.sha),A.candidate.parents));
ck("base-commit",bc.sha===I.base.commit&&bc.tree.sha===I.base.tree);
ck("base-provider-bundle",pinOK(H.pin(JSON.stringify(A.complete_before_providers,null,2)+"\n"),I.roles.providers));
const before=new Map(),after=new Map();
ck("three-before-providers",A.complete_before_providers.directories.length===3);
ck("three-after-providers",A.complete_after_directory_providers.length===3);
for(const d of A.complete_before_providers.directories){ck("unique-before-directory:"+d.path,!before.has(d.path));before.set(d.path,parseProvider(d,"before:"+d.path));}
for(const d of A.complete_after_directory_providers){ck("unique-after-directory:"+d.path,!after.has(d.path));after.set(d.path,parseProvider(d,"after:"+d.path));}
ck("exact-directory-domain",eq([...before.keys()].sort(),["","docs","docs/audit"])&&eq([...after.keys()].sort(),["","docs","docs/audit"]));
for(const [label,dirs,rootHash]of[["before",before,I.base.tree],["after",after,A.candidate.tree]]){
 ck("root-anchor:"+label,dirs.get("").sha===rootHash);
 ck("docs-anchor:"+label,dirs.get("").tree.find(x=>x.path==="docs").sha===dirs.get("docs").sha);
 ck("audit-anchor:"+label,dirs.get("docs").tree.find(x=>x.path==="audit").sha===dirs.get("docs/audit").sha);
}
const expected=new Map(P.directories.map(d=>[d.path,d]));
for(const [path,b]of before){const e=expected.get(path),a=after.get(path);ck("before-native-plan:"+path,b.sha===e.before_native);ck("after-native-plan:"+path,a.sha===e.after_native);ck("complete-before-map:"+path,eq(tuples(b.tree),tuples(e.before_entries)));ck("complete-after-map:"+path,eq(tuples(a.tree),tuples(e.after_entries)));ck("same-entry-domain:"+path,eq(b.tree.map(x=>x.path).sort(),a.tree.map(x=>x.path).sort()));}
const actualOps=[],changedTrees=[],unchanged=[];
for(const [path,b]of before){
 const ai=new Map(after.get(path).tree.map(x=>[x.path,x]));
 for(const x of b.tree){const y=ai.get(x.path),full=path?path+"/"+x.path:x.path;ck("entry-mode:"+full,x.mode===y.mode);ck("entry-type:"+full,x.type===y.type);
  if(x.sha===y.sha){ck("literal-size:"+full,x.size===y.size);unchanged.push(full);}
  else if(x.type==="tree")changedTrees.push(full);
  else actualOps.push({operation:"M",path:full,before:{mode:x.mode,type:x.type,git_blob:x.sha,bytes:x.size},after:{mode:y.mode,type:y.type,git_blob:y.sha,bytes:y.size}});
 }
}
const sortOps=o=>o.slice().sort((a,b)=>a.path.localeCompare(b.path));
ck("exact-three-leaf-modifications",eq(sortOps(actualOps),sortOps(P.operations)));
ck("exact-two-changed-ancestor-entries",eq(changedTrees.sort(),["docs","docs/audit"]));
ck("154-literal-boundaries",unchanged.length===154);
ck("all-prior-leaves-preserved",actualOps.length===3&&P.counts.A===0&&P.counts.D===0&&P.counts.R===0);
for(const body of P.complete_body_pairs){
 ck("whole-before-body:"+body.path,pinOK(H.pin(body.complete_before_utf8),body.before));
 ck("whole-after-body:"+body.path,pinOK(H.pin(body.complete_after_utf8),body.after));
 const s=body.span;
 ck("span-byte-offset:"+body.path,H.utf8(body.complete_before_utf8.slice(0,s.utf16_at)).length===s.byte_at);
 ck("span-preimage:"+body.path,body.complete_before_utf8.slice(s.utf16_at,s.utf16_at+s.before.length)===s.before);
 ck("full-forward:"+body.path,body.complete_before_utf8.slice(0,s.utf16_at)+s.after+body.complete_before_utf8.slice(s.utf16_at+s.before.length)===body.complete_after_utf8);
 ck("full-inverse:"+body.path,body.complete_after_utf8.slice(0,s.utf16_at)+s.before+body.complete_after_utf8.slice(s.utf16_at+s.after.length)===body.complete_before_utf8);
 const op=actualOps.find(x=>x.path===body.path);ck("body-actual-leaf:"+body.path,op.before.git_blob===body.before.git_blob&&op.before.bytes===body.before.bytes&&op.after.git_blob===body.after.git_blob&&op.after.bytes===body.after.bytes);
 if(body.path==="README.md"||body.path==="docs/OPEN_PROBLEMS.md")ck("entire-old-document-prefix:"+body.path,body.span.before===""&&body.span.utf16_at===body.complete_before_utf8.length&&body.complete_after_utf8.startsWith(body.complete_before_utf8));
}
const lang=P.complete_body_pairs.find(x=>x.path.endsWith("documentation_language_exceptions.json")),L0=JSON.parse(lang.complete_before_utf8),L1=JSON.parse(lang.complete_after_utf8);
ck("language-prior507",L0.exceptions.length===507&&L1.exceptions.length===514&&eq(L0.exceptions,L1.exceptions.slice(0,507)));
ck("language-seven-insertions",eq(L1.exceptions.slice(507),P.language_added_rows));
ck("language-embedded-evidence",eq(L0.embedded_evidence,L1.embedded_evidence));
const inv=new Map([...after].map(([path,p])=>[path,p.tree.map(e=>({...e}))]));
for(const op of actualOps){const dir=op.path.includes("/")?op.path.slice(0,op.path.lastIndexOf("/")):"",name=op.path.split("/").pop(),e=inv.get(dir).find(x=>x.path===name);e.sha=op.before.git_blob;e.size=op.before.bytes;}
for(const path of ["docs/audit","docs",""]){const h=T(H,inv.get(path)).sha;ck("native-inverse:"+path,h===before.get(path).sha);if(path){const parent=path.includes("/")?path.slice(0,path.lastIndexOf("/")):"",name=path.split("/").pop();inv.get(parent).find(x=>x.path===name).sha=h;}}
ck("full-inverse-root",T(H,inv.get("")).sha===I.base.tree&&P.inverse_root===I.base.tree);
for(const path of["lean","tools",".github","research","reproduction","calculation","reports","results"]){const b=before.get("").tree.find(x=>x.path===path),a=after.get("").tree.find(x=>x.path===path);ck("protected-root:"+path,b.sha===a.sha&&b.mode===a.mode&&b.type===a.type);}
ck("active-Lean",after.get("").tree.find(x=>x.path==="lean").sha===I.base.Lean);
ck("tree-create-ack",A.creation_observations.tree_result.structuredContent.sha===A.candidate.tree);
ck("commit-create-ack",A.creation_observations.commit_result.structuredContent.sha===A.candidate.commit);
ck("exact-tree-request",eq(A.creation_observations.tree_request.tree_elements,P.operations.map(o=>({path:o.path,mode:o.after.mode,type:o.after.type,sha:o.after.git_blob})))&&A.creation_observations.tree_request.base_tree_sha===I.base.tree);
ck("exact-commit-request",A.creation_observations.commit_request.parent_sha===I.base.commit&&A.creation_observations.commit_request.tree_sha===A.candidate.tree&&!A.creation_observations.commit_request.additional_parent_shas);
return {schema:"p196.fixed176.authoritative-metadata-ACTUAL-result.v1",status:"PASS_ACTUAL_THREE_M_AND_FULL_INVERSE",ACTUAL:H.pin(ACTUALraw),plan:H.pin(PLANraw),source_result:H.pin(RESULTraw),INPUT:H.pin(INPUTraw),candidate:A.candidate,base:I.base,conditions:checks.length,checks,delta:{A:0,M:3,D:0,R:0,before_files:124126,after_files:124126},actual_operations:sortOps(actualOps),actual_directories:[...after].map(([path,p])=>({path,native_tree:p.sha,entries:p.tree.length})),literal_boundaries:154,full_inverse_root:I.base.tree,source_conditions_reused:1712,source_replayed_here:false,prior_leaf_preservation:"Complete immediate before/after native maps, exact unchanged boundary hashes, unchanged path domains and the complete inverse preserve every prior leaf outside the three declared M paths.",source_history_ancestry_preserved:true,original_endpoint_requests:0,ref_updates:0,Python_or_native_execution:false,current_native_acceptance:null,Root_adoption_pending:true};
};
