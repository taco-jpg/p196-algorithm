return function independentReview(H,T,SOURCE,externalByRole,providers,commits){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const samePin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
 const E=e=>e?{mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}:null;
 const same=(a,b)=>JSON.stringify(E(a))===JSON.stringify(E(b));
 const sameGit=(a,b)=>!a||!b?a===b:a.mode===b.mode&&a.type===b.type&&a.sha===b.sha;
 const observedMatches=(expected,observed)=>expected.length===observed.length&&expected.every(e=>{const v=observed.find(x=>x.path===e.path);return sameGit(e,v)&&(e.size===undefined||e.size===v.size);});
 const list=es=>es.map(e=>({path:e.path,...E(e)})).sort((a,b)=>a.path.localeCompare(b.path));
 const sameList=(a,b)=>JSON.stringify(list(a))===JSON.stringify(list(b));
 const split=p=>{const at=p.lastIndexOf("/");return [at<0?"":p.slice(0,at),p.slice(at+1)];};
 const eqRows=(a,b)=>JSON.stringify(a.slice().sort((x,y)=>x.path.localeCompare(y.path)))===JSON.stringify(b.slice().sort((x,y)=>x.path.localeCompare(y.path)));
 const S=JSON.parse(SOURCE),R={},required=new Set();
 ck("SOURCE/identity",samePin(H.pin(SOURCE),{bytes:298605,git_blob:"9035586d71e06facde4a8c11b26f805d3b3d0266",sha256:"0e5526564676041ecb67533bbdd739396d1f90eff882688cf405e16da50202f9"}));
 for(const row of S.required_records){
  ck("SOURCE/unique/"+row.role,!required.has(row.role));required.add(row.role);
  const raw=row.storage==="inline"?S.records.find(x=>x.role===row.role)?.complete_utf8:externalByRole[row.role];
  ck("SOURCE/whole/"+row.role,typeof raw==="string"&&samePin(H.pin(raw),row.identity));R[row.role]=raw;
 }
 ck("SOURCE/domain",required.size===173&&S.records.length===33);
 for(const group of S.part_groups){
  const ix=JSON.parse(R[group.index_role]);let raw="",offset=0;
  ck("SOURCE/multipart-selector/"+group.target_role,ix.whole_hosted===false&&ix.parts.length===group.part_roles.length);
  for(let i=0;i<ix.parts.length;i++){
   const p=ix.parts[i],part=R[group.part_roles[i]];
   ck("SOURCE/multipart-position/"+group.target_role+"/"+i,p.index===i&&p.offset===offset&&p.length===p.identity.bytes&&samePin(H.pin(part),p.identity));
   raw+=part;offset+=p.length;
  }
  ck("SOURCE/multipart-whole/"+group.target_role,offset===ix.whole.bytes&&samePin(H.pin(raw),ix.whole)&&samePin(ix.whole,group.whole));R[group.target_role]=raw;
 }
 const J=k=>JSON.parse(R[k]),D=J("original-delta"),F=J("canonical-frontier"),M=J("manifest"),A=J("before-aliases"),K=J("opaque-aliases"),P=J("original-pairs"),X=J("extra-bodies"),ops=J("operations"),recipes=J("recipes"),bounds=J("boundaries"),V=J("operative-holds");
 const pins={candidate:{commit:"c7fad6277908f3430d9898dc4613b2b8ca2947e5",tree:"3ab7381c3e6c0883cb4134315395afe5d3a3710c"},base:{commit:"a43c12f6116b9fa6dac591c49fd08f6891882add",tree:"6557f58f53e48c17626999eeee69b791094952f8"},before:{commit:"dfa6e8e62805aed946a674aa5802a8ceea09d71a",tree:"f691cdfa3c60e5143955185779ef7f7567b5709d"},after:{commit:"ae2f55c1961781490c2aff6dde3f47f5b698aa90",tree:"cb9f5dfc27f4fbd4ea8740527dd6ee7f160294e6"}};
 const fresh=new Map(),providerIDs=[],freshRows=[];
 for(const provider of providers){
  const raw=provider.complete_provider_utf8,q=JSON.parse(raw);
  ck("ACTUAL/provider/"+provider.root+"/"+provider.recursive,samePin(H.pin(raw),provider.identity)&&q.sha===provider.root&&q.truncated===false&&Array.isArray(q.tree));
  const direct=new Map([["",{sha:q.sha,entries:[]}]]);
  const paths=new Set();
  for(const e of q.tree){
   ck("ACTUAL/domain/"+q.sha+"/"+e.path,typeof e.path==="string"&&e.path&&!paths.has(e.path)&&!e.path.startsWith("/")&&e.path.split("/").every(s=>s&&s!=="."&&s!=="..")&&["blob","tree"].includes(e.type)&&/^[0-9a-f]{40}$/.test(e.sha));
   paths.add(e.path);
   if(provider.recursive&&e.type==="tree")direct.set(e.path,{sha:e.sha,entries:[]});
  }
  for(const e of q.tree){
   const [parent,name]=provider.recursive?split(e.path):["",e.path];
   ck("ACTUAL/parent/"+q.sha+"/"+e.path,direct.has(parent)&&(provider.recursive||!e.path.includes("/")));
   direct.get(parent).entries.push({path:name,...E(e)});
  }
  for(const [path,d] of direct){
   ck("ACTUAL/raw-tree/"+q.sha+"/"+path,T(H,d.entries).sha===d.sha);
   if(fresh.has(d.sha))ck("ACTUAL/repeated-tree/"+d.sha,sameList(fresh.get(d.sha).entries,d.entries));
   fresh.set(d.sha,d);
  }
  providerIDs.push({root:q.sha,recursive:provider.recursive,identity:provider.identity,directories:direct.size});
 }
 for(const [role,pin]of Object.entries(pins)){
  const r=commits[pin.commit],q=JSON.parse(r.raw);
  ck("ACTUAL/commit/"+role,samePin(H.pin(r.raw),r.identity)&&q.sha===pin.commit&&q.tree.sha===pin.tree&&fresh.has(pin.tree));
 }
 const cq=JSON.parse(commits[pins.candidate.commit].raw);
 ck("ACTUAL/ordered-parents",JSON.stringify(cq.parents.map(p=>p.sha))===JSON.stringify([pins.base.commit,pins.after.commit]));
 ck("ACTUAL/source-selection",S.expected_tree===pins.candidate.tree&&M.canonical_base.commit===pins.base.commit&&M.canonical_base.tree===pins.base.tree);
 const byOriginalDirectory=new Map(),originalTrees=new Map();
 for(const d of D.directories){
  ck("ORIGINAL/unique-directory/"+d.path,!byOriginalDirectory.has(d.path));byOriginalDirectory.set(d.path,d);
  for(const side of ["before","after"]){
   if(!d[side])continue;const v=d[side],q=JSON.parse(v.complete_provider_utf8);
   ck("ORIGINAL/complete-provider/"+side+"/"+d.path,samePin(H.pin(v.complete_provider_utf8),v.identity)&&q.truncated===false&&T(H,q.tree).sha===q.sha);
   if(originalTrees.has(q.sha))ck("ORIGINAL/repeated-tree/"+side+"/"+d.path,sameList(originalTrees.get(q.sha),q.tree));
   originalTrees.set(q.sha,q.tree);
  }
 }
 for(const side of ["before","after"])ck("ORIGINAL/fresh-root/"+side,D[side].commit===pins[side].commit&&D[side].tree===pins[side].tree&&sameList(originalTrees.get(pins[side].tree),fresh.get(pins[side].tree).entries));
 const originalRows=[],originalBounds=[],originalSeen=new Set();
 function originalWalk(a,b,path){
  const d=byOriginalDirectory.get(path),aa=a?originalTrees.get(a):[],bb=originalTrees.get(b);
  ck("ORIGINAL/full-domain/"+path,!!d&&!!aa&&!!bb&&!originalSeen.has(path)&&(!d.before?null:JSON.parse(d.before.complete_provider_utf8).sha)===a&&JSON.parse(d.after.complete_provider_utf8).sha===b);originalSeen.add(path);
  const am=new Map(aa.map(e=>[e.path,e])),bm=new Map(bb.map(e=>[e.path,e]));
  for(const n of new Set([...am.keys(),...bm.keys()])){
   const x=am.get(n),y=bm.get(n),p=path?path+"/"+n:n;
   if(same(x,y)){originalBounds.push({path:p,before:x.sha,after:y.sha,type:x.type});continue;}
   ck("ORIGINAL/nondeleted/"+p,!!y);
   if(y.type==="tree"){ck("ORIGINAL/tree-kind/"+p,!x||x.type==="tree");originalWalk(x?.sha||null,y.sha,p);}
   else originalRows.push({path:p,status:x?"M":"A",before:E(x),after:E(y)});
  }
 }
 originalWalk(pins.before.tree,pins.after.tree,"");
 ck("ORIGINAL/full-diff-domain",originalSeen.size===320&&originalRows.length===4275&&originalRows.filter(r=>r.status==="A").length===4248&&originalRows.filter(r=>r.status==="M").length===27);
 ck("ORIGINAL/exact-leaf-manifest",eqRows(originalRows,D.files.map(r=>({path:r.path,status:r.status,before:E(r.before),after:E(r.after)}))));
 ck("ORIGINAL/exact-boundaries",originalBounds.length===767&&eqRows(originalBounds,D.boundaries));
 function proveBaseDirectories(dirs,label){
  ck(label+"/root",dirs[""]?.sha===pins.base.tree);
  for(const [path,d]of Object.entries(dirs)){
   if(d)ck(label+"/raw-tree/"+path,T(H,d.tree).sha===d.sha);
   if(path){const [par,name]=split(path),e=dirs[par]?.tree.find(e=>e.path===name);ck(label+"/chain/"+path,d?e?.type==="tree"&&e.sha===d.sha:!e);}
  }
 }
 proveBaseDirectories(F,"BASE/frontier");proveBaseDirectories(A.directories,"BASE/predecessors");proveBaseDirectories(K.directories,"BASE/opaque-aliases");
 ck("BASE/fresh-root",sameList(F[""].tree,fresh.get(pins.base.tree).entries));
 const recipeByPath=new Map(recipes.map(r=>[r.path,r])),actualOps=[],actualBounds=[],actualSeen=new Set(),candidateByPath=new Map();
 function actualWalk(a,b,path){
  const r=recipeByPath.get(path),before=F[path],after=fresh.get(b);
  ck("DELTA/full-directory/"+path,!!r&&Object.hasOwn(F,path)&&!!after&&!actualSeen.has(path)&&(before?.sha||null)===a&&r.after.sha===b);
  actualSeen.add(path);candidateByPath.set(path,after);
  ck("DELTA/actual-recipe/"+path,observedMatches(r.after.entries,after.entries)&&T(H,after.entries).bytes===r.after.bytes);
  ck("DELTA/before-recipe/"+path,before?r.before?.sha===a&&sameList(before.tree,r.before.entries):r.before===null);
  const am=new Map((before?.tree||[]).map(e=>[e.path,e])),bm=new Map(after.entries.map(e=>[e.path,e])),changed=[];
  for(const n of new Set([...am.keys(),...bm.keys()])){
   const x=am.get(n),y=bm.get(n),p=path?path+"/"+n:n;
   if(sameGit(x,y)){ck("DELTA/supplied-unchanged-size/"+p,x.size===undefined||x.size===y.size);actualBounds.push({parent:path,path:n,...E(x)});continue;}
   changed.push(n);ck("DELTA/no-deletion/"+p,!!y);
   if(y.type==="tree"){ck("DELTA/tree-kind/"+p,!x||x.type==="tree");actualWalk(x?.sha||null,y.sha,p);}
   else {ck("DELTA/addition-only/"+p,!x);actualOps.push({path:p,status:"A",before:null,after:E(y)});}
  }
  ck("DELTA/changed-entry-domain/"+path,JSON.stringify(changed.sort())===JSON.stringify(r.changed_entries.slice().sort()));
  const inverse=after.entries.filter(e=>!changed.includes(e.path)).concat((before?.tree||[]).filter(e=>changed.includes(e.path)));
  ck("DELTA/complete-inverse/"+path,before?T(H,inverse).sha===a&&r.inverse===a:inverse.length===0&&r.inverse===null);
 }
 actualWalk(pins.base.tree,pins.candidate.tree,"");
 ck("DELTA/complete-domain",actualSeen.size===1068&&recipeByPath.size===1068&&actualOps.length===2720&&ops.length===2720);
 ck("DELTA/exact-operations",eqRows(actualOps,ops.map(r=>({path:r.path,status:r.status,before:r.before,after:E(r.after)}))));
 const canonBounds=bs=>bs.map(b=>({path:b.parent?b.parent+"/"+b.path:b.path,entry:E(b)})).sort((a,b)=>a.path.localeCompare(b.path));
 ck("DELTA/exact-boundaries",actualBounds.length===644&&JSON.stringify(canonBounds(actualBounds))===JSON.stringify(canonBounds(bounds)));
 const baseRoot=fresh.get(pins.base.tree).entries,candidateRoot=fresh.get(pins.candidate.tree).entries;
 ck("DELTA/root-scope",JSON.stringify(candidateRoot.filter(e=>!same(e,baseRoot.find(a=>a.path===e.path))).map(e=>e.path).sort())===JSON.stringify(["docs","research"]));
 for(const name of M.scope.active_roots)ck("DELTA/active-root-literal/"+name,same(baseRoot.find(e=>e.path===name),candidateRoot.find(e=>e.path===name)));
 const originals=new Map(originalRows.map(r=>[r.path,r])),moves=new Map(),opMap=new Map(ops.map(r=>[r.path,r])),aliases=new Map(K.aliases.map(a=>[a.original_path,a]));
 function lookupBase(dirs,path){const [par,name]=split(path);return dirs[par]?.tree.find(e=>e.path===name);}
 function lookupCandidate(path){const [par,name]=split(path);return candidateByPath.get(par)?.entries.find(e=>e.path===name);}
 for(const m of M.moves){
  const r=originals.get(m.old_path);ck("PRESERVE/unique-origin/"+m.old_path,!moves.has(m.old_path));moves.set(m.old_path,m);
  ck("PRESERVE/exact-current/"+m.old_path,!!r&&r.after.sha===m.old_blob&&m.new_blob===m.old_blob&&m.old_mode===r.after.mode&&m.new_mode===m.old_mode&&m.bytes===r.after.size&&m.original_change===r.status&&same(m.original_before,r.before)&&m.original_commit===pins.after.commit);
  ck("PRESERVE/canonical-path/"+m.old_path,(m.new_path.startsWith("research/")||m.new_path.startsWith("docs/history/"))&&!m.new_path.startsWith("research/checkpoints/")&&m.new_path.split("/").every(s=>s&&s!=="."&&s!==".."&&s!==".git"));
  if(m.existing_content_alias){
   const a=aliases.get(m.old_path),e=a&&lookupBase(K.directories,a.canonical_path);
   ck("PRESERVE/exact-existing-alias/"+m.old_path,!!a&&a.canonical_path===m.new_path&&a.git_blob===m.new_blob&&a.mode===m.new_mode&&a.bytes===m.bytes&&e?.sha===m.new_blob&&e.mode===m.new_mode&&m.old_path.split("/").at(-1)===m.old_blob&&/^research\/checkpoints\/494839-native58-input-custody\/pins\/[0-9a-f]{40}$/.test(m.old_path)&&!opMap.has(m.new_path));
  }else{
   const o=opMap.get(m.new_path),e=lookupCandidate(m.new_path);
   ck("PRESERVE/actual-new-path/"+m.old_path,!!o&&same(o.after,r.after)&&o.original_path===m.old_path&&o.original_commit===pins.after.commit&&same(e,r.after));
  }
 }
 const manifestID=H.pin(R.manifest),manifestOps=ops.filter(o=>o.original_path===null);
 ck("PRESERVE/manifest-self-addition",manifestOps.length===1&&manifestOps[0].after.sha===manifestID.git_blob&&manifestOps[0].after.size===manifestID.bytes&&lookupCandidate(manifestOps[0].path)?.sha===manifestID.git_blob);
 ck("PRESERVE/current-accounting",moves.size===4275&&M.moves.filter(m=>m.existing_content_alias).length===1556&&aliases.size===1556&&4275-1556+1===2720);
 const predecessorPaths=new Set();
 for(const a of A.aliases){
  const r=originals.get(a.original_path),e=lookupBase(A.directories,a.canonical_path);
  ck("PRESERVE/predecessor/"+a.original_path,!!r&&r.status==="M"&&same(e,r.before)&&a.identity.git_blob===r.before.sha&&a.identity.bytes===r.before.size&&!predecessorPaths.has(a.original_path)&&!opMap.has(a.canonical_path));
  predecessorPaths.add(a.original_path);
 }
 ck("PRESERVE/predecessor-domain",predecessorPaths.size===27&&M.existing_original_aliases.length===27&&M.removed_original_aliases.length===0);
 const bodies=new Map(),body=(identity,raw,label)=>{
  ck("BODY/identity/"+label,samePin(H.pin(raw),identity));
  if(bodies.has(identity.git_blob))ck("BODY/duplicate/"+label,bodies.get(identity.git_blob).raw===raw);
  bodies.set(identity.git_blob,{identity,raw});
 };
 for(const p of P.pairs){
  const r=originals.get(p.original_path);
  ck("PAIR/original-selection/"+p.original_path,r?.status==="M"&&r.before.sha===p.before.git_blob&&r.after.sha===p.after.git_blob);
  body(p.before,p.complete_before_utf8,p.original_path+"/before");body(p.after,p.complete_after_utf8,p.original_path+"/after");
  for(const [side,a,b]of [["forward",p.complete_before_utf8,p.complete_after_utf8],["inverse",p.complete_after_utf8,p.complete_before_utf8]]){
   const spans=p[side+"_spans"];ck("PAIR/enclosing-span/"+side+"/"+p.original_path,spans.length===1);
   const v=spans[0],removed=a.slice(v.offset_utf16,v.offset_utf16+v.remove_utf16_length),inserted=b.slice(v.offset_utf16,v.offset_utf16+v.insert_utf16_length);
   ck("PAIR/exact-transform/"+side+"/"+p.original_path,H.utf8(a.slice(0,v.offset_utf16)).length===v.offset_bytes&&samePin(H.pin(removed),v.remove)&&samePin(H.pin(inserted),v.insert)&&a.slice(0,v.offset_utf16)+inserted+a.slice(v.offset_utf16+v.remove_utf16_length)===b);
  }
 }
 for(const x of X.records)body(x.identity,x.complete_utf8,x.identity.git_blob);
 ck("BODY/complete-selected-domain",P.pairs.length===27&&bodies.size===458&&[...bodies.values()].reduce((n,b)=>n+b.identity.bytes,0)===29544969);
 for(const m of M.moves.filter(m=>/\.(?:lean(?:\.txt)?|py|js|sh|ya?ml)(?:\.txt)?$/i.test(m.old_path)))ck("BODY/source-preservation/"+m.old_path,bodies.has(m.old_blob)&&bodies.get(m.old_blob).identity.bytes===m.bytes&&bodies.get(m.old_blob).identity.sha256===m.sha256);
 const disp=JSON.parse(bodies.get("161a95d1798160a8673d9b7be37d05397446006d").raw),record=JSON.parse(bodies.get("f8334cbd405b58c46f26505c7b0e221353e8f1b9").raw),selection=JSON.parse(bodies.get("968c7a86f8d8bcc28690c9651ed32f9d71fe6311").raw);
 ck("STATUS/Original57",disp.dispositions.length===82&&disp.dispositions.filter(d=>d.raw_status==="PASS").length===19&&disp.dispositions.filter(d=>d.raw_status==="REJECTED").length===15&&disp.dispositions.filter(d=>d.classification==="EXPLICIT_UNINVOKED").length===48&&disp.consumed_unknown_source_ids.length===0&&record.run_conclusion==="failure"&&record.job_conclusion==="failure");
 ck("STATUS/Native58-unactivated",selection.status==="ROOT_APPROVED_EXACT_SOURCE_COHORT_UNACTIVATED"&&selection.subjects.length===73&&selection.source_invocations===0);
 for(const h of V.workflows){
  const m=moves.get(h.path),b=bodies.get(h.identity.git_blob);
  ck("WORKFLOW/inert-exact/"+h.path,!!m&&!!b&&samePin(b.identity,h.identity)&&h.archive_path===m.new_path&&m.new_path.startsWith("docs/history/")&&!m.new_path.startsWith(".github/"));
  const refs=[...new Set(b.raw.match(/(?:research\/checkpoints|\.github\/workflows)\/[A-Za-z0-9_.\/-]+/g)||[])].sort();
  ck("WORKFLOW/literal-bindings/"+h.path,JSON.stringify(refs)===JSON.stringify(h.original_referenced_paths));
 }
 ck("WORKFLOW/exact-domain",V.workflows.length===14&&V.active_canonical_installations===0&&V.new_executions===0);
 ck("LIMITS/no-native-transfer",M.native_execution===null&&M.python_execution===null&&M.authority===null&&M.ref_updates===0&&M.current_actual===null&&M.root_adoption===null);
 ck("LIMITS/count-qualification",M.counts.base_derived_files===70409&&M.counts.derived_files===73129&&M.counts.fresh_census===null&&M.counts.final_full_fit===null);
 return {schema:"p196.independent-fixed-ae2f-actual-preservation-check.v1",status:"PASS_ACTUAL_PRESERVATION_CHECKS_PENDING_FINAL_COMPANION_PACKET",pins,source:H.pin(SOURCE),manifest:manifestID,counts:{conditions:checks.length,required_source_records:173,selected_whole_bodies:458,selected_whole_bytes:29544969,original_paths:4275,original_added:4248,original_modified:27,original_deleted:0,original_directories:320,original_boundaries:767,existing_opaque_aliases:1556,existing_predecessor_versions:27,actual_added:2720,actual_modified:0,actual_deleted:0,actual_changed_directories:1068,actual_unchanged_boundaries:644,actual_provider_records:providers.length,actual_unique_immediate_trees:fresh.size,workflow_snapshots:14,derived_files:73129,fresh_census:null},provider_records:providerIDs,checks,current_python:null,current_native:null,original_actions_requests:0,refs:0,activation:false,main_acceptance:false};
};