return function verifyFixed99Actual(H,T,inputRaw,R){
 const I=JSON.parse(inputRaw),checks=[],pins=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function ck(label,ok){if(!ok)throw Error(label);checks.push(label);}
 ck("input-schema",I.schema==="p196.fixed99.actual-input.v1");
 ck("complete-role-domain",eq(Object.keys(R).sort(),Object.keys(I.inputs).sort()));
 for(const [role,p]of Object.entries(I.inputs)){ck("whole:"+role,typeof R[role]==="string"&&pinEq(H.pin(R[role]),p));pins.push({role,identity:p});}
 const helper={};for(const [role,r]of Object.entries(I.helpers)){ck("helper:"+role,pinEq(H.pin(r.complete_utf8),r.identity));helper[role]=new Function(r.complete_utf8)();}
 const verify=helper.directory,planFn=helper.planner,codec=helper.codec;
 const O=JSON.parse(R.operations),P=JSON.parse(R.plan),before=JSON.parse(R.before),A=JSON.parse(R.aliases),M=JSON.parse(R.matrix),anchors=JSON.parse(R.anchors),index=JSON.parse(R.actual_index);
 const bd={},ad={},opMap=new Map(),planDirs=new Map(P.directories.map(d=>[d.path,d]));
 ck("fixed-base",P.base.commit===I.base.commit&&P.base.tree===I.base.tree&&P.base.files===112010&&A.base.commit===I.base.commit&&A.base.tree===I.base.tree);
 ck("fixed-target",P.target_tree===I.target.tree&&I.target.files===116336&&I.target.parents[0]===I.base.commit&&I.target.parents[1]===I.original_endpoint);
 for(const r of before.records){ck("before-unique:"+r.path,!bd[r.path]);const v=verify(H,T,r);ck("before-immediate:"+r.path,v.directories.length===1);bd[r.path]=v.directories[0];checks.push(...Array(v.conditions).fill(null).map((_,n)=>"before-provider:"+r.path+":"+n));}
 ck("before-exact-domain",eq(Object.keys(bd).sort(),P.directories.filter(d=>d.source_tree!==null).map(d=>d.path).sort()));
 const rebuilt=planFn(H,T,P.base,bd,O);ck("whole-plan-reproduction",pinEq(H.pin(JSON.stringify(rebuilt,null,2)+"\n"),I.inputs.plan));
 const actualRows=[];
 for(const role of I.actual_pack_roles){const pack=JSON.parse(R[role]);ck("actual-pack-candidate:"+role,pack.candidate.commit===I.target.commit&&pack.candidate.tree===I.target.tree);
  for(const r of pack.records){ck("after-unique:"+r.path,!ad[r.path]);const v=verify(H,T,r);ck("after-immediate:"+r.path,v.directories.length===1);ad[r.path]=v.directories[0];actualRows.push({index:r.index,path:r.path,tree:r.tree,identity:r.identity});checks.push(...Array(v.conditions).fill(null).map((_,n)=>"after-provider:"+r.path+":"+n));}
 }
 ck("after-complete-domain",eq(Object.keys(ad).sort(),P.directories.map(d=>d.path).sort())&&Object.keys(ad).length===303);
 ck("actual-index-candidate",index.candidate.commit===I.target.commit&&index.candidate.tree===I.target.tree&&index.complete===true&&index.failures.length===0);
 ck("actual-index-domain",eq(actualRows.sort((a,b)=>a.index-b.index),index.records));
 const sort=a=>a.slice().sort((x,y)=>x.path.localeCompare(y.path));
 for(const d of P.directories){const actual=ad[d.path];ck("actual-complete-entries:"+d.path,actual.tree===d.target_tree&&eq(sort(actual.entries),sort(d.after_entries)));
  const inverse=actual.entries.filter(e=>!O.some(o=>o.path===(d.path?d.path+"/"+e.path:e.path))).map(e=>({...e}));
  for(let i=inverse.length-1;i>=0;i--){const e=inverse[i],child=planDirs.get(d.path?d.path+"/"+e.path:e.path);if(e.type==="tree"&&child){if(child.source_tree===null)inverse.splice(i,1);else e.sha=child.source_tree;}}
  ck("complete-inverse:"+d.path,d.source_tree===null?inverse.length===0:T(H,inverse).sha===d.source_tree&&eq(sort(inverse),sort(bd[d.path].entries)));
 }
 const anchorsBy=Object.fromEntries(anchors.records.map(r=>[r.role,r]));
 for(const [role,r]of Object.entries(anchorsBy))ck("anchor-whole:"+role,pinEq(H.pin(r.complete_provider_utf8),r.identity));
 const commit=JSON.parse(anchorsBy.candidate_commit.complete_provider_utf8),baseCommit=JSON.parse(anchorsBy.base_commit.complete_provider_utf8);
 ck("fresh-commit",commit.sha===I.target.commit&&commit.tree.sha===I.target.tree&&eq(commit.parents.map(p=>p.sha),I.target.parents));
 ck("fresh-base",baseCommit.sha===I.base.commit&&baseCommit.tree.sha===I.base.tree);
 for(const [role,tree,entries]of [["candidate_root",I.target.tree,ad[""].entries],["base_root",I.base.tree,bd[""].entries]]){const p=JSON.parse(anchorsBy[role].complete_provider_utf8);ck("fresh-root:"+role,p.sha===tree&&p.truncated===false&&T(H,p.tree).sha===tree&&T(H,entries).sha===tree);}
 const operationRows=[];
 for(const [i,o]of O.entries()){
  ck("A-domain:"+i,o.op==="A"&&!opMap.has(o.path)&&o.type==="blob"&&["100644","100755"].includes(o.mode));opMap.set(o.path,o);
  const j=o.path.lastIndexOf("/"),dir=j<0?"":o.path.slice(0,j),name=o.path.slice(j+1),d=ad[dir],b=bd[dir],e=d?.entries.find(e=>e.path===name);
  ck("A-absent-before:"+i,!b||!b.entries.some(e=>e.path===name));
  ck("A-actual-tuple:"+i,e&&e.mode===o.mode&&e.type===o.type&&e.sha===o.after.git_blob&&e.size===o.after.bytes);
  operationRows.push([i,o.path,o.mode,o.type,o.after.git_blob,o.after.bytes,o.origin.kind]);
 }
 ck("A-count",O.length===4326&&P.counts.A===4326&&P.counts.M===0&&P.counts.D===0&&P.counts.R===0&&P.counts.target_files===116336);
 const aliasTrees={};let aliasProviderCount=0;
 for(const role of I.alias_pack_roles){const pack=JSON.parse(R[role]);for(const r of pack.records){const v=verify(H,T,r);ck("alias-raw:"+r.tree,v.directories.length===1&&(!aliasTrees[r.tree]||eq(aliasTrees[r.tree].entries,v.directories[0].entries)));aliasTrees[r.tree]=v.directories[0];aliasProviderCount++;}}
 ck("alias-provider-domain",aliasProviderCount===353&&Object.keys(A.directories).length===353&&A.selected.length===362&&A.unresolved.length===0&&A.rejected_candidates.length===0);
 function walk(path,target){
  const parts=path.split("/");let prefix="",sha=target?I.target.tree:I.base.tree;
  for(let n=0;n<parts.length;n++){const d=target&&ad[prefix]?ad[prefix]:aliasTrees[sha];ck((target?"target":"base")+"-alias-directory:"+path+":"+n,d&&d.tree===sha);const e=d.entries.find(e=>e.path===parts[n]);ck((target?"target":"base")+"-alias-entry:"+path+":"+n,!!e);if(n===parts.length-1)return[e.mode,e.type,e.sha,e.size];ck("alias-tree-link:"+path+":"+n,e.type==="tree");sha=e.sha;prefix=prefix?prefix+"/"+parts[n]:parts[n];}
 }
 const aliasByQuery=new Map(),aliasRows=[];
 for(const a of A.selected){ck("alias-unique:"+a.query_index,!aliasByQuery.has(a.query_index));ck("alias-base-tuple:"+a.query_index,eq(walk(a.path,false),a.tuple));ck("alias-target-tuple:"+a.query_index,eq(walk(a.path,true),a.tuple));aliasByQuery.set(a.query_index,a);aliasRows.push({query_index:a.query_index,path:a.path,tuple:a.tuple});}
 const decoded=codec(H,M,"decode"),contents=decoded.contents,V=decoded.original_ledger,coverage=[];
 ck("complete-version-domain",contents.length===4660&&decoded.versions.length===6319&&V.counts.unique_paths===6295&&V.counts.beforeimage_versions===24&&V.counts.events.A===6289&&V.counts.events.M===24&&V.counts.events.D===0);
 let newCount=0,existingCount=0;const contentPaths=new Set(),versionSeen=new Set();
 for(const c of contents){
  ck("content-unique:"+c.query_index,!contentPaths.has(c.path));contentPaths.add(c.path);
  if(c.disposition==="existing-alias"){const a=aliasByQuery.get(c.query_index);ck("matrix-alias:"+c.query_index,a&&a.path===c.path&&eq(a.tuple,c.tuple));existingCount++;}
  else{const o=opMap.get(c.path);ck("matrix-new:"+c.query_index,c.disposition==="new-literal-content"&&o&&o.origin.kind==="exact_original_fixed99"&&o.origin.query_index===c.query_index&&eq([o.mode,o.type,o.after.git_blob,o.after.bytes],c.tuple));newCount++;}
 }
 for(const v of decoded.versions){const c=contents[v.query_index];ck("whole-version-route:"+v.index,c&&c.version_indexes.includes(v.index)&&v.current_path===c.path&&eq(v.tuple,c.tuple)&&!versionSeen.has(v.index));versionSeen.add(v.index);coverage.push([v.index,v.query_index,v.path,v.current_path,v.tuple]);}
 ck("content-partition",newCount===4298&&existingCount===362&&newCount+existingCount===4660);
 const authored=O.filter(o=>o.origin.kind!=="exact_original_fixed99");
 ck("authored-counts",authored.length===28&&authored.filter(o=>o.origin.kind==="complete_English_reading").length===20&&authored.filter(o=>o.origin.kind==="authored_preservation_support").length===8);
 for(const x of I.authored_files){const o=opMap.get(x.path);ck("authored-exact:"+x.path,o&&eq([o.mode,o.type,o.after.git_blob,o.after.bytes],[x.mode,x.type,x.identity.git_blob,x.identity.bytes]));}
 ck("authored-domain",eq(authored.map(o=>o.path).sort(),I.authored_files.map(x=>x.path).sort()));
 const rootBefore=bd[""].entries,rootAfter=ad[""].entries,protectedRoots=[];
 for(const e of rootBefore){if(["docs","research"].includes(e.path))continue;const a=rootAfter.find(x=>x.path===e.path);ck("protected-root:"+e.path,eq(e,a));protectedRoots.push({path:e.path,mode:e.mode,type:e.type,sha:e.sha});}
 ck("protected-root-domain",protectedRoots.length===11&&rootAfter.length===rootBefore.length&&protectedRoots.find(x=>x.path==="lean")?.sha==="029e3ef7c974ed364520afa92b00bc7d40877398");
 return{schema:"p196.fixed99.complete-actual-physical-proof.v1",status:"PASS",candidate:I.target,base:I.base,inputs:pins,counts:{A:4326,M:0,R:0,D:0,base_files_reused:112010,target_files_derived:116336,changed_directories:303,new_directories:132,complete_before_directories:171,current_alias_provider_records:353,selected_existing_aliases:362,distinct_original_contents:4660,original_versions:6319,retained_beforeimages:24,original_payload_additions:4298,English_copies:20,support_files:8,protected_root_entries:11,conditions:checks.length},complete_inverse_root:I.base.tree,operation_columns:["index","path","mode","type","git_blob","bytes","origin_kind"],operations:operationRows,existing_aliases:aliasRows,version_columns:["version_index","query_index","original_path","current_path","tuple"],version_coverage:coverage,protected_roots:protectedRoots,qualified_reuse:{base_file_count:"112010 is the supplied adopted-base count; this proof preserves every base subtree/leaf by complete raw-tree inverse, without claiming a new full baseline census.",original_history:I.original_history_reuse,unchanged_alias_directory_providers:"Whole same-base providers are explicitly replayed; unchanged target subtrees reuse their identical native hashes."},current_native_acceptance:false,ref_updates:[],checks};
};