return function independentlyReview(H, T, raw) {
"use strict";
const S=JSON.parse(raw.source), A=JSON.parse(raw.actual), K=JSON.parse(raw.aliases), M=JSON.parse(raw.manifest), O=JSON.parse(raw.operations), R=JSON.parse(raw.recipes), B=JSON.parse(raw.boundaries), F=JSON.parse(raw.frontier);
const checks=[], required=new Map(S.required_records.map(r=>[r.role,r])), pins={};
const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error("Independent review failed: "+name);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEqual=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"";
const name=p=>p.slice(p.lastIndexOf("/")+1);
const join=(p,q)=>p&&q?p+"/"+q:(p||q);
const safe=p=>typeof p==="string"&&p!==""&&!p.startsWith("/")&&!p.endsWith("/")&&!p.split("/").some(x=>x===""||x==="."||x==="..")&&!/[\0\r\n]/.test(p);
const tuple=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
const normalized=es=>es.map(tuple).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
const sameEntries=(a,b)=>eq(normalized(a),normalized(b));
const entriesMap=es=>new Map(es.map(e=>[e.path,e]));
const sameEntry=(a,b)=>!!a&&!!b&&eq(tuple(a),tuple(b));
const sourcePin={git_blob:"00225aa851a05388676233a9bcd1cecf6f649b39",bytes:288386,sha256:"e4ee5acfb1656e9f2c7a6f683f918bc406490a2e2e4557f75bcdb31d45756eb7"};
const actualPin={git_blob:"66dfc713fa8fc884585f93e51cd09e7fe8003382",bytes:1624249,sha256:"d66b89f1c99c7d901ff082453a08fa7f597ba64c540323e4a263ab40fdbd7fec"};
const manifestPin={git_blob:"e15c10050237ac6712126db0c2a9d4dcd8403f5c",bytes:4903730,sha256:"c1ae95c035983d1df14f004ceefa9220b5bd46906f20e16679ac9ebf925cea07"};
const base="fb358be77ead3224995701f4fcbcdf7648c70c56", baseTree="be3a1c5c393eb2f1612ef422d72fd0918a09da0a", original="3afaf02c5f44b1fb878553635e7f34fd6510b420", candidate="b283d2db20630113f53ca5f8ceff7d8212218480", candidateTree="4efae2793ddcbb93993fda3933a239dbdb728546";
for(const [role,id] of [["source",sourcePin],["actual",actualPin],["manifest",manifestPin]]) {pins[role]=H.pin(raw[role]);ok("input-identity/"+role,pinEqual(pins[role],id));}
for(const [key,role] of [["aliases","opaque-aliases"],["operations","operations"],["recipes","recipes"],["boundaries","boundaries"],["frontier","canonical-frontier"]]) {pins[key]=H.pin(raw[key]);ok("source-selected-identity/"+role,pinEqual(pins[key],required.get(role)?.identity));}
const inline=role=>{const r=S.records.find(x=>x.role===role);ok("inline-selection/"+role,!!r);ok("inline-identity/"+role,pinEqual(H.pin(r.complete_utf8),required.get(role)?.identity));return JSON.parse(r.complete_utf8);};
const BA=inline("before-aliases"), semantic=inline("semantic-disposition");
const lc=JSON.parse(raw.live_candidate_commit), lr=JSON.parse(raw.live_candidate_root), bc=JSON.parse(raw.live_base_commit), br=JSON.parse(raw.live_base_root);
for(const key of ["live_candidate_commit","live_candidate_root","live_base_commit","live_base_root"])pins[key]=H.pin(raw[key]);
ok("live-candidate-commit",lc.sha===candidate&&lc.tree.sha===candidateTree&&eq(lc.parents.map(p=>p.sha),[base,original]));
ok("live-base-commit",bc.sha===base&&bc.tree.sha===baseTree);
ok("live-candidate-root",lr.sha===candidateTree&&lr.truncated===false&&T(H,lr.tree).sha===candidateTree);
ok("live-base-root",br.sha===baseTree&&br.truncated===false&&T(H,br.tree).sha===baseTree);
ok("declared-candidate",A.candidate.commit===candidate&&A.candidate.tree===candidateTree&&eq(A.candidate.parents,[base,original]));
const actualDirs=new Map(), providerCoverage=[];
const install=(path,sha,es,tag)=>{
 ok(tag+"/raw-tree",T(H,es).sha===sha);
 const old=actualDirs.get(path); if(old)ok(tag+"/overlap",old.sha===sha&&sameEntries(old.entries,es));
 else actualDirs.set(path,{sha,entries:es});
};
ok("complete-provider-count",A.complete_directory_providers.length===210);
for(let i=0;i<A.complete_directory_providers.length;i++){
 const v=A.complete_directory_providers[i],tag="provider/"+i;
 ok(tag+"/identity",pinEqual(H.pin(v.complete_provider_utf8),v.provider_identity));
 const d=JSON.parse(v.complete_provider_utf8);
 ok(tag+"/complete",d.truncated===false&&d.sha===v.sha&&(v.path===""||safe(v.path)));
 const groups=new Map([["",[]]]), expected=new Map([["",v.sha]]);
 for(const e of d.tree){
  ok(tag+"/entry/"+e.path,safe(e.path)&&/^[0-9a-f]{40}$/.test(e.sha)&&((e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&["100644","100755","120000"].includes(e.mode)))&&(v.recursive||!e.path.includes("/")));
  const p=parent(e.path); if(!groups.has(p))groups.set(p,[]);
  groups.get(p).push({...e,path:name(e.path)});
  if(v.recursive&&e.type==="tree"){if(!groups.has(e.path))groups.set(e.path,[]);expected.set(e.path,e.sha);}
 }
 for(const [p,es] of groups){ok(tag+"/directory-declared/"+p,expected.has(p));install(join(v.path,p),expected.get(p),es,tag+"/directory/"+p);}
 providerCoverage.push({path:v.path,sha:v.sha,recursive:v.recursive,identity:v.provider_identity,directories:groups.size});
}
ok("live-and-retained-root",actualDirs.get("")?.sha===candidateTree&&sameEntries(actualDirs.get("").entries,lr.tree));
const recipes=new Map(R.map(r=>[r.path,r])), ops=new Map(O.map(o=>[o.path,o])), usedOps=new Set(), foundBoundaries=[], inverseRoots=new Map();
ok("recipe-domain",R.length===591&&recipes.size===591&&eq([...recipes.keys()].sort(),Object.keys(F).sort()));
ok("operation-domain",O.length===1755&&ops.size===1755&&O.every(o=>safe(o.path)&&o.status==="A"&&o.before===null&&o.after.type==="blob"));
for(let i=0;i<R.length;i++){
 const r=R[i],tag="directory/"+i,p=r.path,a=actualDirs.get(p),f=F[p];
 ok(tag+"/actual",!!a&&a.sha===r.after.sha&&sameEntries(a.entries,r.after.entries));
 ok(tag+"/before-provider",r.before===null?f===null:!!f&&f.sha===r.before.sha&&sameEntries(f.tree,r.before.entries)&&T(H,f.tree).sha===f.sha);
 const before=entriesMap(r.before?.entries||[]),after=entriesMap(a.entries),changed=[],inverse=[];
 for(const [n,e] of before)ok(tag+"/no-removal/"+n,after.has(n));
 for(const [n,e] of after){
  const old=before.get(n),q=join(p,n);
  if(sameEntry(old,e)){inverse.push(e);foundBoundaries.push({parent:p,...tuple(e)});continue;}
  changed.push(n);
  if(e.type==="tree"){
   const child=recipes.get(q);ok(tag+"/changed-child/"+n,!!child&&child.after.sha===e.sha&&(old?old.type==="tree"&&child.before?.sha===old.sha:child.before===null));
   if(old)inverse.push({...e,sha:child.before.sha});
  } else {
   const op=ops.get(q);ok(tag+"/added-leaf/"+n,!old&&!!op&&op.after.mode===e.mode&&op.after.type===e.type&&op.after.sha===e.sha&&op.after.size===e.size);
   usedOps.add(q);
  }
 }
 ok(tag+"/changed-entry-domain",eq(changed.sort(),r.changed_entries.slice().sort()));
 ok(tag+"/inverse-domain",r.before?sameEntries(inverse,r.before.entries):inverse.length===0);
 const inverseSha=r.before?T(H,inverse).sha:null;inverseRoots.set(p,inverseSha);
 ok(tag+"/inverse-hash",inverseSha===(r.before?.sha??null)&&r.inverse===inverseSha);
 if(p!==""){const pr=recipes.get(parent(p)),edge=pr?.after.entries.find(e=>e.path===name(p));ok(tag+"/reachable",edge?.type==="tree"&&edge.sha===r.after.sha);}
}
const boundaryKey=b=>JSON.stringify({parent:b.parent,...tuple(b)});
ok("complete-addition-domain",usedOps.size===1755&&eq([...usedOps].sort(),[...ops.keys()].sort()));
ok("complete-unchanged-boundaries",foundBoundaries.length===722&&B.length===722&&eq(foundBoundaries.map(boundaryKey).sort(),B.map(boundaryKey).sort()));
ok("complete-inverse-root",inverseRoots.get("")===baseTree);
ok("unchanged-live-root-entries",br.tree.every(e=>["docs","research"].includes(e.path)||sameEntry(e,lr.tree.find(x=>x.path===e.path))));
ok("root-changes-only-docs-and-research",eq(recipes.get("").changed_entries.slice().sort(),["docs","research"]));

function verifyBaseGraph(label,dirs){
 const paths=Object.keys(dirs);
 ok(label+"/base-root",dirs[""]?.sha===baseTree&&sameEntries(dirs[""].tree,br.tree));
 for(let i=0;i<paths.length;i++){
  const p=paths[i],d=dirs[p],tag=label+"/directory/"+i;
  ok(tag+"/raw-tree",T(H,d.tree).sha===d.sha);
  if(p!==""){const edge=dirs[parent(p)]?.tree.find(e=>e.path===name(p));ok(tag+"/base-reachability",safe(p)&&edge?.type==="tree"&&edge.sha===d.sha);}
 }
 return paths.length;
}
const aliasDirectoryCount=verifyBaseGraph("opaque-proof",K.directories);
const priorDirectoryCount=verifyBaseGraph("predecessor-proof",BA.directories);
ok("opaque-proof-completeness",aliasDirectoryCount===403&&K.complete===true&&K.canonical_base.commit===base&&K.canonical_base.tree===baseTree);
ok("predecessor-proof-completeness",BA.complete===true);
function resolveFinal(path,baseDirs={}){
 const components=path.split("/");let p="",expected=candidateTree;
 for(let i=0;i<components.length;i++){
  const d=actualDirs.get(p)||baseDirs[p];if(!d||d.sha!==expected)return null;
  const e=(d.entries||d.tree).find(x=>x.path===components[i]);if(!e)return null;
  if(i===components.length-1)return e;
  if(e.type!=="tree")return null;expected=e.sha;p=join(p,components[i]);
 }
 return null;
}
const moves=new Map(M.moves.map(m=>[m.old_path,m])), aliases=new Map(K.aliases.map(a=>[a.original_path,a])), manifestAliases=M.moves.filter(m=>m.existing_content_alias), claimedNew=new Set();
ok("manifest-original-domain",M.moves.length===3069&&moves.size===3069);
ok("manifest-alias-domain",K.aliases.length===1315&&aliases.size===1315&&manifestAliases.length===1315&&eq(manifestAliases.map(m=>m.old_path).sort(),[...aliases.keys()].sort()));
ok("manifest-base-and-interval",M.canonical_base.commit===base&&M.canonical_base.tree===baseTree&&M.original_interval.after===original&&M.original_interval.before==="ce125c60bd3deafa448391224b87d999ef5879d4");
ok("alias-proof-identity",pinEqual(M.opaque_alias_proof,pins.aliases));
let originalModified=0, workflowCount=0, blobAliasCount=0, binAliasCount=0;
for(let i=0;i<M.moves.length;i++){
 const m=M.moves[i],tag="original/"+i,policy=M.route_policies[m.route_policy];
 ok(tag+"/identity-preserved",m.original_commit===original&&safe(m.old_path)&&safe(m.new_path)&&safe(m.logical_subject_path)&&m.old_blob===m.new_blob&&m.old_mode===m.new_mode&&/^[0-9a-f]{40}$/.test(m.old_blob)&&Number.isSafeInteger(m.bytes)&&m.bytes>=0);
 ok(tag+"/status-preserved",!!policy&&policy.reference_policy==="historical-original-bytes"&&typeof policy.subject_scope==="string"&&typeof policy.original_status==="string"&&policy.original_status.length>0);
 if(m.original_change==="M"){originalModified++;ok(tag+"/previous-version-described",!!m.original_before&&m.original_before.type==="blob");}
 else ok(tag+"/original-addition-described",m.original_change==="A"&&m.original_before===null);
 if(m.old_path.startsWith(".github/workflows/")){
  workflowCount++;ok(tag+"/inert-workflow",m.new_path.startsWith("docs/history/infrastructure/verification/")&&m.new_path.includes("/workflow-history/")&&!m.new_path.startsWith(".github/"));
 }
 if(m.existing_content_alias){
  const a=aliases.get(m.old_path),proof=K.directories[a?.parent_path],e=proof?.tree.find(x=>x.path===name(a.canonical_path)),final=resolveFinal(m.new_path,K.directories);
  ok(tag+"/opaque-alias-qualification",/\.(blob|bin)$/.test(m.old_path)&&a?.source_snapshot===original&&a.scope==="Byte identity alias only. Original status, path and reconstruction remain separate; no proof/runtime acceptance.");
  if(m.old_path.endsWith(".blob"))blobAliasCount++;else binAliasCount++;
  ok(tag+"/exact-existing-alias",a.canonical_path===m.new_path&&a.logical_subject_path===m.logical_subject_path&&a.parent_path===parent(a.canonical_path)&&a.mode===m.new_mode&&a.git_blob===m.new_blob&&a.bytes===m.bytes&&e?.type==="blob"&&e.mode===a.mode&&e.sha===a.git_blob&&!ops.has(a.canonical_path)&&pinEqual(m.alias_proof,pins.aliases));
  ok(tag+"/alias-still-reachable",final?.type==="blob"&&final.mode===m.new_mode&&final.sha===m.new_blob);
 } else {
  const op=ops.get(m.new_path),final=resolveFinal(m.new_path);
  ok(tag+"/physical-addition",!!op&&op.original_path===m.old_path&&op.original_commit===original&&op.after.sha===m.new_blob&&op.after.mode===m.new_mode&&op.after.size===m.bytes&&!claimedNew.has(m.new_path));
  ok(tag+"/new-content-reachable",final?.type==="blob"&&final.mode===m.new_mode&&final.sha===m.new_blob&&final.size===m.bytes);
  claimedNew.add(m.new_path);
 }
}
ok("original-change-counts",originalModified===5&&M.moves.length-originalModified===3064&&workflowCount===11);
ok("physical-content-count",claimedNew.size===1754);
const manifestOp=O.filter(o=>!claimedNew.has(o.path));
ok("only-new-authored-manifest",manifestOp.length===1&&manifestOp[0].path===A.manifest_path&&manifestOp[0].original_path===null&&manifestOp[0].original_commit===null&&manifestOp[0].after.sha===manifestPin.git_blob&&manifestOp[0].after.size===manifestPin.bytes&&manifestOp[0].after.mode==="100644");
ok("five-predecessor-domain",M.existing_original_aliases.length===5&&BA.aliases.length===5&&eq(M.existing_original_aliases,BA.aliases));
for(let i=0;i<BA.aliases.length;i++){
 const a=BA.aliases[i],m=moves.get(a.original_path),d=BA.directories[a.parent_path],e=d?.tree.find(e=>e.path===name(a.canonical_path)),final=resolveFinal(a.canonical_path,BA.directories);
 ok("predecessor/"+i+"/complete",m?.original_change==="M"&&safe(a.canonical_path)&&a.parent_path===parent(a.canonical_path)&&m.original_before.mode===a.mode&&m.original_before.sha===a.identity.git_blob&&m.original_before.size===a.identity.bytes&&e?.type==="blob"&&e.mode===a.mode&&e.sha===a.identity.git_blob&&!ops.has(a.canonical_path));
 ok("predecessor/"+i+"/still-reachable",final?.type==="blob"&&final.mode===a.mode&&final.sha===a.identity.git_blob);
}
ok("author-status-unadvanced",M.current_actual===null&&M.root_adoption===null&&M.native_execution===null&&M.authority===null&&M.ref_updates===0&&A.current_native===null&&A.authority===null&&A.refs===0);
ok("inactive-history-scope",M.scope.additive_subject_history_only===true&&M.scope.active_workflow_installation===false&&M.scope.new_active_lean===false&&M.scope.execution===null&&M.scope.authority===null&&M.scope.refs===0);
ok("preservation-count-accounting",M.counts.original_paths===3069&&M.counts.existing_opaque_aliases===1315&&M.counts.existing_before_aliases===5&&M.counts.physical_added===1755&&M.counts.physical_modified===0&&M.counts.physical_deleted===0&&M.counts.derived_files===M.counts.base_derived_files+1755&&M.counts.fresh_census===null);
const changedTop=recipes.get("").changed_entries.slice().sort(),unchangedTop=br.tree.filter(e=>!changedTop.includes(e.path)).map(tuple);
return {
 schema:"p196-independent-actual-intake-review/v1",
 status:"PASS_INDEPENDENT_ACTUAL_TREE_AND_PRESERVATION",
 reviewer:{collaboration_identity:"/root/intake_actual_review",model:"GPT-6 Astra Pro",authorship:"Reviewer-authored checker; reviewer did not author the candidate intake.",serotine_registration:"Authenticated owner Bowen; stable reviewer registration rejected AGENT_LIMIT. No borrowed identity, session or authority."},
 source:pins.source,actual:pins.actual,manifest:pins.manifest,input_identities:pins,
 candidate:{commit:candidate,tree:candidateTree,parents:[base,original]},
 base:{commit:base,tree:baseTree},inverse_root:inverseRoots.get(""),
 counts:{conditions:checks.length,failed:checks.filter(c=>!c.pass).length,original_paths:M.moves.length,original_added:M.moves.length-originalModified,original_modified:originalModified,physical_added:usedOps.size,physical_modified:0,physical_deleted:0,existing_opaque_aliases:aliases.size,opaque_blob_aliases:blobAliasCount,opaque_bin_aliases:binAliasCount,predecessors:BA.aliases.length,recipes:R.length,unchanged_boundaries:B.length,actual_provider_records:providerCoverage.length,actual_complete_directories:actualDirs.size,opaque_base_directory_proofs:aliasDirectoryCount,predecessor_base_directory_proofs:priorDirectoryCount,inert_workflows:workflowCount,base_derived_files:M.counts.base_derived_files,derived_files:M.counts.derived_files,fresh_census:null},
 unchanged_top_entries:unchangedTop,changed_top_entries:changedTop,provider_coverage:providerCoverage,
 status_qualifications:M.qualifications,semantic_disposition_identity:required.get("semantic-disposition").identity,
 limits:["This independent review authenticates the selected immutable SOURCE and ACTUAL records, completely reconstructs actual Git directories, proves the exact additions and inverse, and proves all aliases remain reachable. It does not repeat Root's full original-source reconstruction.","The four live provider bodies were independently fetched by the reviewer. Retained directory-provider bodies were wholly inspected and reconstructed against the independently fetched candidate root.","Git tree IDs were recomputed from raw Git tree serialization. Commit identity and ordered parents were read from the live ordinary Git commit provider; no raw commit-object reserialization is claimed.","Opaque alias sizes join exact original manifest records; unread opaque payloads are not represented as SHA256-verified or decoded. Equal original/canonical Git blob and mode prove the byte-preserving alias under the repository's ordinary Git integrity model.","No active Lean module, registry entry, tool or workflow changes in this intake. Historical admissions, failed runs, unentered repairs and uncompiled drafts retain their original scope. No current Lean, kernel, axiom, mathematical or native admission is granted.","Derived file count is accepted base 66695 plus 1755 actual additions; it is not a fresh census. Full-codec fit remains a separate obligation. No publication or main-tree acceptance is claimed."],
 current_native:null,current_math_acceptance:null,ref_updates:0,original_actions_requests:0,
 checks
};
};