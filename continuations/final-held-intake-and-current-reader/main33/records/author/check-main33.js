return function(H,R,X){
 const observations=[],failures=[];
 function c(label,ok,detail){observations.push(label);if(!ok)failures.push({label,detail:detail??null});}
 const stable=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pinEq=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const tuple=x=>x?{mode:x.mode,type:x.type||"blob",sha:x.sha||x.git_blob,...((x.type||"blob")==="blob"?{size:x.size??x.bytes}:{})}:null;
 const dir=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",base=p=>p.slice(p.lastIndexOf("/")+1);
 function rawCheck(d,label){
  c(label+":raw-array",Array.isArray(d.raw_pairs));c(label+":ops-array",Array.isArray(d.operations));
  const nodes=new Map(d.raw_pairs.map(p=>[p.path,p]));c(label+":unique-raw-paths",nodes.size===d.raw_pairs.length);
  const ops=new Map(d.operations.map(o=>[o.path,o]));c(label+":unique-operation-paths",ops.size===d.operations.length);
  const derived=[],boundaries=[];
  for(let n=0;n<d.raw_pairs.length;n++){
   const p=d.raw_pairs[n],A=new Map(p.before_entries.map(e=>[e.path,e])),B=new Map(p.after_entries.map(e=>[e.path,e]));
   c(label+":raw:"+n+":before",p.before===null?p.before_entries.length===0:R.treeHash(p.before_entries)===p.before);
   c(label+":raw:"+n+":after",p.after===null?p.after_entries.length===0:R.treeHash(p.after_entries)===p.after);
   if(p.path!==""){const parent=nodes.get(dir(p.path));c(label+":raw:"+n+":parent",!!parent);if(parent)for(const side of ["before","after"]){const e=parent[side+"_entries"].find(e=>e.path===base(p.path));c(label+":raw:"+n+":"+side+"-link",p[side]===null?!e:e?.type==="tree"&&e.sha===p[side]);}}
   for(const name of [...new Set([...A.keys(),...B.keys()])].sort()){
    const a=A.get(name)||null,b=B.get(name)||null,path=p.path?p.path+"/"+name:name;
    if(eq(tuple(a),tuple(b))){if(a)boundaries.push({path,entry:a});continue;}
    if(a?.type==="tree"||b?.type==="tree")continue;
    const op=ops.get(path);c(label+":leaf:"+path+":listed",!!op);
    if(op){c(label+":leaf:"+path+":before",eq(tuple(a),tuple(op.before)));c(label+":leaf:"+path+":after",eq(tuple(b),tuple(op.after)));}
    derived.push(path);
   }
  }
  c(label+":complete-leaf-domain",eq(derived.sort(),[...ops.keys()].sort()));
  for(let i=0;i<d.operations.length;i++){const o=d.operations[i],p=nodes.get(dir(o.path));c(label+":op:"+i+":parent",!!p);
   if(p){c(label+":op:"+i+":before",eq(tuple(p.before_entries.find(e=>e.path===base(o.path))||null),tuple(o.before)));c(label+":op:"+i+":after",eq(tuple(p.after_entries.find(e=>e.path===base(o.path))||null),tuple(o.after)));}
   c(label+":op:"+i+":kind",o.kind===(!o.before?"ADD":!o.after?"DELETE":"MODIFY"));
  }
  if(d.unchanged_boundaries)c(label+":complete-boundaries",eq(boundaries.map(x=>({path:x.path,entry:tuple(x.entry)})).sort((a,b)=>a.path.localeCompare(b.path)),d.unchanged_boundaries.map(x=>({path:x.path,entry:tuple(x.entry)})).sort((a,b)=>a.path.localeCompare(b.path))));
 }
 c("graph:five-commits",X.graph.topological_order.length===5&&X.graph.complete_new_commit_records.length===5);
 const commits=new Map();for(let i=0;i<X.graph.complete_new_commit_records.length;i++){const r=X.graph.complete_new_commit_records[i],d=JSON.parse(r.complete_provider_utf8);c("graph:"+i+":provider",pinEq(H.pin(r.complete_provider_utf8),r.identity));c("graph:"+i+":parsed",eq(d,r.parsed));c("graph:"+i+":sha",d.sha===X.graph.topological_order[i]);c("graph:"+i+":linear-parent",d.parents.length===1&&d.parents[0].sha===(i?X.graph.topological_order[i-1]:X.graph.original_base));commits.set(d.sha,d);}
 c("graph:fixed-base",X.graph.original_base==="e768c5b48702faa91f19655cfb655d4b40c98bc8");c("graph:fixed-tip",X.graph.original_tip==="9b8209e865bf78c5108dc6fa548de3c27adde983");
 rawCheck(X.net,"original-net");c("original-net:294",X.net.operations.length===294);c("original-net:domains",eq(X.net.operations.reduce((a,r)=>(a[r.path.split("/")[0]]=(a[r.path.split("/")[0]]||0)+1,a),{}),{research:287,".github":2,docs:5}));
 const fold=new Map(),first=new Map();
 for(let i=0;i<X.history.transitions.length;i++){const t=X.history.transitions[i];rawCheck(t.delta,"history-"+i);c("history:"+i+":after-commit",t.after.commit===X.graph.topological_order[i]);c("history:"+i+":before-commit",t.before.commit===(i?X.graph.topological_order[i-1]:X.graph.original_base));c("history:"+i+":after-tree",t.after.tree===commits.get(t.after.commit).tree.sha);
  c("history:"+i+":root-before",t.delta.raw_pairs.find(r=>r.path==="")?.before===t.before.tree);c("history:"+i+":root-after",t.delta.raw_pairs.find(r=>r.path==="")?.after===t.after.tree);
  for(const o of t.delta.operations){if(fold.has(o.path))c("history:fold:"+i+":"+o.path,eq(tuple(fold.get(o.path)),tuple(o.before)));else first.set(o.path,o.before);fold.set(o.path,o.after);}
 }
 const netFold=[...fold].filter(([p,v])=>!eq(tuple(first.get(p)),tuple(v))).map(([p,v])=>({path:p,before:tuple(first.get(p)),after:tuple(v)})).sort((a,b)=>a.path.localeCompare(b.path));
 c("history:net-fold-exact",eq(netFold,X.net.operations.map(o=>({path:o.path,before:tuple(o.before),after:tuple(o.after)})).sort((a,b)=>a.path.localeCompare(b.path))));
 c("history:549-nongenerated-versions",X.history.typed_versions.filter(r=>!r.path.startsWith("docs/")).length===549);
 const allProof=X.bodyValidation.parts.flatMap(p=>p.records),bodyByGit=new Map(allProof.map(r=>[r.identity.git_blob,r]));
 c("bodies:296-distinct",allProof.length===296&&bodyByGit.size===296);c("bodies:32639554",allProof.reduce((a,r)=>a+r.identity.bytes,0)===32639554);c("bodies:22-carriers",X.bodyValidation.parts.length===22);
 const indexParts=[...X.bodyIndex.current_parts.map(p=>({kind:"current",index:p.index,identity:p.identity,records:p.records})),...X.bodyIndex.historical_parts.map((p,i)=>({kind:"historical",index:i,identity:p.identity,records:p.records}))];
 for(let i=0;i<indexParts.length;i++){const a=indexParts[i],b=X.bodyValidation.parts[i];c("body-part:"+i+":selector",a.kind===b.kind&&a.index===b.index&&pinEq(a.identity,b.carrier));c("body-part:"+i+":count",a.records.length===b.records.length);for(let j=0;j<a.records.length;j++){const p=a.records[j],q=b.records[j];c("body-part:"+i+":"+j+":identity",pinEq(p.identity,q.identity));c("body-part:"+i+":"+j+":path",(p.path||p.original_path)===q.path);c("body-part:"+i+":"+j+":mode",p.mode===q.mode);}}
 const context=new Map();for(let i=0;i<X.contexts.records.length;i++){const r=X.contexts.records[i];c("context:"+i+":whole",pinEq(H.pin(r.complete_utf8),r.identity));context.set(base(r.path),r);}
 const manifest=JSON.parse(context.get("MANIFEST.json").complete_utf8),logical=JSON.parse(context.get("logical-identities.json").complete_utf8),physical=JSON.parse(context.get("physical-artifacts.json").complete_utf8);
 c("manifest:286-files",Object.keys(manifest.files).length===286&&manifest.file_count===286);c("manifest:32163013",Object.values(manifest.files).reduce((a,r)=>a+r.bytes,0)===32163013);
 const originalPrefix="research/checkpoints/2fda-native-symbolic/checkpoint161_continuation/";
 const currentRows=new Map(X.bodyIndex.current_records.map(r=>[r.path,r]));
 for(const [p,v]of Object.entries(manifest.files)){const r=currentRows.get(originalPrefix+p);c("manifest:file:"+p,!!r&&r.identity.git_blob===v.blob&&r.identity.bytes===v.bytes&&r.identity.sha256===v.sha256);}
 c("manifest:historical-counts",manifest.source_object_pairs===8&&manifest.public_endpoints===49&&manifest.actual_orbit_public_endpoints===32&&manifest.generic_support_endpoints===17&&manifest.owned_canonical_registry===261);
 c("manifest:no-promotion",manifest.new_canonical_admissions===0&&manifest.actual196_resolved===false&&manifest.global_first_hit_k1_resolved===false);
 const initialArtifacts=X.history.transitions[0].delta.operations.filter(o=>o.path.includes("/artifacts/")).map(o=>o.after.sha).sort(),currentArtifacts=physical.artifacts.filter(r=>!r.reused_existing_path).map(r=>r.pin.blob).sort();
 c("history:275-unchanged-artifact-bodies",initialArtifacts.length===275&&eq(initialArtifacts,currentArtifacts));
 const routed=new Map(X.routing.rows.map(r=>[r.identity.git_blob,r])),destinations=new Set();
 for(let i=0;i<X.routing.rows.length;i++){const r=X.routing.rows[i],b=bodyByGit.get(r.identity.git_blob);
  c("route:"+i+":whole-body",!!b&&pinEq(r.identity,b.identity));c("route:"+i+":mode",r.mode===b?.mode);c("route:"+i+":unique-destination",!destinations.has(r.canonical_path));destinations.add(r.canonical_path);
  c("route:"+i+":subject",r.canonical_path.startsWith(X.routing.subject_root+"/")&&!/CP16[12]|intermediate349|author4|LIVE87|root-/.test(r.canonical_path));
  c("route:"+i+":cut",["9b8209e865bf78c5108dc6fa548de3c27adde983","54a827c2180ebecb8e590a7bcbd2303abd243d6d"].includes(r.selected_origin.commit));
  c("route:"+i+":source-tree",commits.get(r.selected_origin.commit)?.tree.sha===r.selected_origin.tree);
  const v=X.history.typed_versions.find(v=>v.path===r.selected_origin.path&&v.mode===r.mode&&v.identity.git_blob===r.identity.git_blob&&v.occurrences.some(o=>o.commit===r.selected_origin.commit));
  const current=X.net.operations.find(o=>o.path===r.selected_origin.path&&o.after?.sha===r.identity.git_blob&&o.after?.mode===r.mode&&o.after?.size===r.identity.bytes);
  c("route:"+i+":exact-original-path",r.selected_origin.commit===X.graph.original_tip?!!current:!!v&&v.identity.bytes===r.identity.bytes);
  const aliases=X.history.typed_versions.filter(v=>v.mode===r.mode&&v.identity.git_blob===r.identity.git_blob&&!v.path.startsWith("docs/"));c("route:"+i+":all-version-aliases",eq(r.original_versions,aliases));
  if(/\.(py|js)$/.test(r.original_path)||r.original_path.startsWith(".github/"))c("route:"+i+":inert-executable",r.canonical_path.endsWith(".original")&&!r.canonical_path.startsWith(".github/")&&!r.canonical_path.startsWith("tools/"));
  if(r.original_path.endsWith(".lean.txt"))c("route:"+i+":nonactive-lean",r.canonical_path.endsWith(".lean.txt"));
 }
 c("route:296-literal",X.routing.rows.length===296);c("route:549-version-memberships",X.routing.rows.reduce((a,r)=>a+r.original_versions.length,0)===549);
 for(let i=0;i<X.history.typed_versions.length;i++){const v=X.history.typed_versions[i];if(!v.path.startsWith("docs/"))c("history:version:"+i+":represented",routed.has(v.identity.git_blob));}
 const reuseByGit=new Map(X.reuses.rows.map(r=>[r.identity.git_blob,r]));
 c("reuse:11",reuseByGit.size===11&&X.reuses.rows.length===11);
 for(let i=0;i<X.reuses.complete_raw_records.length;i++){const r=X.reuses.complete_raw_records[i];c("reuse:raw:"+i,R.treeHash(r.parsed.tree)===r.parsed.sha);if(r.complete_provider_utf8&&r.identity)c("reuse:provider:"+i,pinEq(H.pin(r.complete_provider_utf8),r.identity));}
 for(let i=0;i<X.reuses.rows.length;i++){const r=X.reuses.rows[i],last=r.typed_path.at(-1);c("reuse:"+i+":typed",last.entry.sha===r.identity.git_blob&&last.entry.mode===r.mode&&last.entry.size===r.identity.bytes);c("reuse:"+i+":map",pinEq(r.complete_selected_map_row.identity,r.identity));c("reuse:"+i+":base",r.typed_path[0].tree===X.binding.accepted_base.tree);for(let k=0;k<r.typed_path.length-1;k++)c("reuse:"+i+":chain:"+k,r.typed_path[k].entry.type==="tree"&&r.typed_path[k].entry.sha===r.typed_path[k+1].tree);}
 c("aliases:386",logical.roles.length===386&&eq(logical.roles,X.routing.original_role_aliases));
 for(let i=0;i<logical.roles.length;i++){const r=logical.roles[i],x=routed.get(r.pin.blob)||reuseByGit.get(r.pin.blob);c("alias:"+i+":identity",!!x&&x.identity.bytes===r.pin.bytes&&x.identity.sha256===r.pin.sha256);c("alias:"+i+":name-preserved",!!x&&(x.roles||x.original_roles).includes(r.role));}
 c("logical:8-pairs",logical.raw_source_object_pairs.length===8&&X.routing.selected_modules.length===8);c("logical:49-32-17",logical.raw_source_object_pairs.reduce((a,r)=>a+r.exported_endpoints,0)===49&&logical.raw_source_object_pairs.reduce((a,r)=>a+r.actual_orbit_endpoints,0)===32&&logical.raw_source_object_pairs.reduce((a,r)=>a+r.generic_support_endpoints,0)===17);
 c("logical:two-missing-plans",logical.referenced_only.length===2&&logical.referenced_only.every(r=>r.status==="REFERENCED_ONLY_BODY_NOT_RECOVERED")&&eq(logical.referenced_only,X.routing.referenced_only));
 for(let i=0;i<X.routing.selected_modules.length;i++){const a=X.routing.selected_modules[i],b=logical.raw_source_object_pairs[i],{canonical_source,current_native_acceptance,...orig}=a;c("module:"+i+":literal-status",eq(orig,b)&&current_native_acceptance===null);c("module:"+i+":source",routed.get(b.source.blob)?.canonical_path===canonical_source);}
 c("lean:16-nonactive-snapshots",X.contexts.lean_snapshots.length===16);
 for(let i=0;i<X.contexts.lean_snapshots.length;i++){const r=X.contexts.lean_snapshots[i];c("lean:"+i+":whole",pinEq(H.pin(r.complete_utf8),r.identity));const im=[...r.complete_utf8.matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1]);const table=X.contexts.direct_imports.find(x=>x.source.git_blob===r.identity.git_blob);c("lean:"+i+":imports",!!table&&eq(table.imports.map(x=>x.module),im));}
 c("imports:four-prior-paths",X.importProof.rows.length===4);
 for(let i=0;i<X.importProof.complete_raw_records.length;i++){const r=X.importProof.complete_raw_records[i];c("imports:raw:"+i,R.treeHash(r.parsed.tree)===r.parsed.sha);}
 for(let i=0;i<X.importProof.rows.length;i++){const r=X.importProof.rows[i],e=r.chain.at(-1).entry;c("imports:leaf:"+i,e.sha===r.identity.git_blob&&e.size===r.identity.bytes&&e.mode===r.mode);}
 const unresolved=[...new Set(X.contexts.direct_imports.flatMap(r=>r.imports).filter(r=>!r.local_source&&!r.prior_candidates.length).map(r=>r.module))].sort();c("imports:explicit-unresolved",eq(unresolved,["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness"].sort()));
 for(let i=0;i<X.authored.length;i++)c("authored:"+i+":whole",pinEq(H.pin(X.authored[i].text),X.authored[i].identity));
 const origin=JSON.parse(X.authored.find(r=>r.path.endsWith("/ORIGIN_MAP.json")).text);
 c("origin-map:all-rows",eq(origin.rows,X.routing.rows));c("origin-map:all-aliases",eq(origin.logical_aliases,logical.roles));c("origin-map:all-reuses",eq(origin.exact_existing_reuses,X.routing.existing_reuses));c("origin-map:direct-imports",eq(origin.direct_import_reconstruction,X.contexts.direct_imports));c("origin-map:pending",origin.actual_candidate===null&&origin.current_native_acceptance===null&&origin.current_full_acceptance===null);
 c("origin-map:adopted-base",pinEq(origin.base_actual_adoption,X.baseRoot.identity)&&origin.canonical_base.commit===X.baseRoot.object.actual.commit&&origin.canonical_base.tree===X.baseRoot.object.actual.tree);
 function apply(text,spans,label){let bytes=H.utf8(text);for(let i=0;i<spans.length;i++){const s=spans[i],rem=H.utf8(s.remove_utf8),ins=H.utf8(s.insert_utf8);c(label+":"+i+":bounds",Number.isInteger(s.offset_bytes)&&s.offset_bytes>=0&&s.offset_bytes+rem.length<=bytes.length);c(label+":"+i+":preimage",eq(Array.from(bytes.slice(s.offset_bytes,s.offset_bytes+rem.length)),Array.from(rem)));const n=new Uint8Array(bytes.length-rem.length+ins.length);n.set(bytes.slice(0,s.offset_bytes));n.set(ins,s.offset_bytes);n.set(bytes.slice(s.offset_bytes+rem.length),s.offset_bytes+ins.length);bytes=n;}return H.identity(bytes);}
 c("text:one-navigation-pair",X.pairs.pairs.length===1);
 for(let i=0;i<X.pairs.pairs.length;i++){const p=X.pairs.pairs[i];c("text:"+i+":before",pinEq(H.pin(p.before.complete_utf8),p.before.identity));c("text:"+i+":after",pinEq(H.pin(p.after.complete_utf8),p.after.identity));c("text:"+i+":forward",pinEq(apply(p.before.complete_utf8,p.forward,"text-forward-"+i),p.after.identity));c("text:"+i+":inverse",pinEq(apply(p.after.complete_utf8,p.inverse,"text-inverse-"+i),p.before.identity));c("text:"+i+":single-insertion",p.forward.length===1&&p.forward[0].remove_utf8==="");}
 rawCheck(X.overlay,"canonical-overlay");rawCheck(X.overlay.inverse,"canonical-inverse");
 c("operations:299",X.operations.operations.length===299);c("operations:298A1M",X.operations.operations.filter(r=>r.kind==="ADD").length===298&&X.operations.operations.filter(r=>r.kind==="MODIFY").length===1);
 c("operations:overlay-literal",eq(X.operations.operations,X.overlay.operations));
 for(let i=0;i<X.operations.operations.length;i++){const o=X.operations.operations[i];c("operation:"+i+":research-only",o.path.startsWith("research/orbit196/nongrowth-windows/source-history/"));if(o.origin){const r=routed.get(o.after.git_blob);c("operation:"+i+":literal-origin",!!r&&r.canonical_path===o.path&&pinEq(o.origin.identity,o.after)&&pinEq(r.identity,o.after)&&o.origin.commit===r.selected_origin.commit&&o.origin.path===r.selected_origin.path&&o.source_to_current===null);}else{const a=X.authored.find(a=>a.path===o.path);c("operation:"+i+":authored",!!a&&pinEq(a.identity,o.after));}}
 c("overlay:58-dirs",X.overlay.raw_pairs.length===58);c("overlay:55-boundaries",X.overlay.unchanged_boundaries.length===55);c("overlay:inverse-base",X.overlay.inverse.restores_tree===X.binding.accepted_base.tree);c("overlay:expected",X.overlay.after_tree===X.binding.expected_tree);
 const rp=X.overlay.raw_pairs.find(p=>p.path===""),A=rp.before_entries.filter(e=>e.path!=="research"),B=rp.after_entries.filter(e=>e.path!=="research");c("roots:12-unchanged",A.length===12&&eq(A,B));
 c("roots:tools-frozen",A.find(e=>e.path==="tools")?.sha==="f07f3daabb365493a60c8b7515199dcd82c8056d");
 c("counts:derived40554",X.baseRoot.object.physical_scope.derived_files+298===40554&&X.operations.counts.candidate_files_derived===40554);
 c("counts:all-after",X.operations.operations.reduce((a,r)=>a+r.after.bytes,0)===X.operations.counts.after_bytes);c("counts:net-bytes",X.operations.operations.reduce((a,r)=>a+r.after.bytes-(r.before?.bytes||0),0)===X.operations.counts.net_added_bytes);
 c("base:genuine-adoption",X.baseRoot.object.canonical_candidate_adopted===true&&X.baseRoot.object.actual.commit===X.binding.accepted_base.commit&&X.baseRoot.object.actual.tree===X.binding.accepted_base.tree);
 c("base:corrected-source",X.baseRoot.object.SOURCE.git_blob==="acfed71492baae837134926f2a9ad104f0a44fd0"&&X.binding.accepted_predecessor_source.git_blob==="acfed71492baae837134926f2a9ad104f0a44fd0");
 c("parents:ordered",eq(X.binding.ordered_proposed_parents,["e56859eee2209522fd8dcc6ed04b20a9e551a210","9b8209e865bf78c5108dc6fa548de3c27adde983"]));
 c("current:no-actual-claim",X.binding.actual_candidate===null&&X.binding.actual_candidate_adoption===null&&X.operations.actual_candidate===null&&X.overlay.actual_commit===null);
 c("current:no-runtime",X.binding.native_execution===0&&X.operations.native_execution===0&&X.qualification.native_execution===0&&X.qualification.ref_mutations===0&&X.qualification.original_actions_requests===0);
 const guide=X.authored.find(r=>r.path===X.routing.subject_root+"/README.md").text;
 c("guide:sole-ledger",guide.includes("../../../../../docs/OPEN_PROBLEMS.md#authoritative-obligation-table"));
 c("guide:historical-qualifications",guide.includes("historical receipt scopes")&&guide.includes("complete recursive runnable environment")&&guide.includes("no current native acceptance claim"));
 const known=new Set(X.operations.operations.map(r=>r.path));for(const p of [...known]){let d=dir(p);while(d){known.add(d+"/");d=dir(d);}}
 function resolve(from,to){const q=(dir(from)+"/"+to).split("/"),out=[];for(const s of q){if(!s||s===".")continue;if(s==="..")out.pop();else out.push(s);}return out.join("/")+(to.endsWith("/")?"/":"");}
 const guidePath=X.routing.subject_root+"/README.md";let li=0;for(const m of guide.matchAll(/\]\(([^)]+)\)/g)){const t=m[1].split("#")[0];if(/^[a-z]+:/.test(t))continue;const p=resolve(guidePath,t);c("guide:link:"+li++,p==="docs/OPEN_PROBLEMS.md"||known.has(p));}
 return {schema:"main33-finite-static-check-result-v1",decision:failures.length?"FINDINGS":"PASS_SOURCE_ONLY",checks:observations.length,passed:observations.length-failures.length,failed:failures.length,observations,failures,separate_complete_body_validation:X.bodyValidation.complete_literal_identity_checks,scope:{original_commits:5,original_net:294,original_path_versions:549,distinct_literal_bodies:296,logical_aliases:386,reuses:11,operations:299,raw_directories:58,unchanged_boundaries:55,derived_files:40554,expected_tree:X.overlay.after_tree},native_execution:0,actual_candidate:null,qualification:"Finite deterministic JavaScript checks of complete original bytes, raw trees, preservation and source metadata. No Python, Lean, official replay, activation, final accounting fit or new mathematical acceptance is claimed."};
}