async function(cfg) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const entries=cfg.entries.map(e=>({path:e.path,type:e.type||"blob",mode:e.mode||(e.type==="tree"?"040000":"100644"),sha:e.sha||e.git_blob,bytes:e.bytes,original_audit:e.original_audit}));
 const seen=new Map(),trie={children:new Map()},cache=new Map(),nodes=[],checks=[],additions=[],reused=[],replacements=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});if(!pass)throw Error(name);};
 for(const e of entries){
  check("valid path "+e.path,typeof e.path==="string"&&!e.path.startsWith("/")&&!e.path.split("/").some(p=>!p||p===".."||p==="."));
  check("valid object "+e.path,/^[a-f0-9]{40}$/.test(e.sha));
  if(seen.has(e.path)){check("duplicate identity "+e.path,eq(seen.get(e.path),e));continue;}
  seen.set(e.path,e);let n=trie;const parts=e.path.split("/");
  for(let i=0;i<parts.length;i++){check("no ancestor leaf "+e.path,!n.leaf);if(!n.children.has(parts[i]))n.children.set(parts[i],{children:new Map()});n=n.children.get(parts[i]);}
  check("no descendant overlap "+e.path,n.children.size===0&&!n.leaf);n.leaf=e;
 }
 async function tree(sha,path,commitAlias){
  if(!sha)return{sha:null,tree:[]};
  if(!cache.has(sha))cache.set(sha,(async()=>{
   let raw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha});
   if(raw.isError && raw.structuredContent?.error_code==="NOT_FOUND"){
    if(!/^[a-f0-9]{40}$/.test(commitAlias))throw Error("pinned metadata alias required");
    const revision=commitAlias+(path?":"+path:"");
    raw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+revision});
    const aliases=load(cfg.key+"RevisionAliases")||[];aliases.push({path,expected_sha:sha,revision});store(cfg.key+"RevisionAliases",aliases);
   }
   let v;
   if(raw.isError && raw.structuredContent?.error_code==="NOT_FOUND"){
    const url="https://api.github.com/repos/taco-jpg/p196-algorithm/contents"+(path?"/"+path:"")+"?ref="+commitAlias;
    const contentsRaw=await tools.mcp__codex_apps__github_fetch({url});
    const rows=H.unwrap(contentsRaw);
    check("bounded complete Contents representation "+path,Array.isArray(rows)&&rows.length<1000&&new Set(rows.map(x=>x.name)).size===rows.length);
    const entries=rows.map(x=>{check("Contents direct path/type "+path+"/"+x.name,["file","dir"].includes(x.type)&&x.path===(path?path+"/":"")+x.name);return{path:x.name,mode:x.type==="dir"?"040000":"100644",type:x.type==="dir"?"tree":"blob",sha:x.sha};});
    check("exact canonical hash determines Contents modes and completeness "+path,G.treeHash(entries)===sha);
    const reps=load(cfg.key+"ContentsRepresentations")||[];
    reps.push({path,revision:commitAlias,expected_sha:sha,url,raw_response:contentsRaw,canonical_entries:entries});
    store(cfg.key+"ContentsRepresentations",reps);
    v={sha,tree:entries,truncated:false};
   }else v=H.unwrap(raw);
   check("complete canonical tree "+sha,!v.truncated&&(v.sha===sha||(path===""&&v.sha===commitAlias))&&Array.isArray(v.tree)&&G.treeHash(v.tree)===sha);
   return{sha,tree:v.tree.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}))};
  })());
  return await cache.get(sha);
 }
 async function walk(n,path,oldSha,newSha){
  const [old,actual]=await Promise.all([tree(oldSha,path,cfg.parent),cfg.tree?tree(newSha,path,cfg.candidate):Promise.resolve(null)]);
  const es=new Map(old.tree.map(x=>[x.path,{...x}]));
  await Promise.all([...n.children].map(async([name,ch])=>{
   const p=path?path+"/"+name:name,prior=es.get(name);
   if(ch.leaf){
    const e=ch.leaf,d={path:name,mode:e.mode,type:e.type,sha:e.sha};
    if(prior){if(eq(prior,d)){reused.push(e);}else{const r=cfg.exact_replacements?.[p];check("exact authorized replacement "+p,!!r&&prior.sha===r.old_sha&&d.sha===r.new_sha&&prior.mode===d.mode&&prior.type===d.type&&d.type==="blob");replacements.push({path:p,old:prior,new:d});es.set(name,d);}}else{additions.push(e);es.set(name,d);}
    if(e.type==="tree")check("audited original subtree "+p,!!e.original_audit);
   }else{
    check("existing parent is tree "+p,!prior||prior.type==="tree");
    const curr=actual?.tree.find(x=>x.path===name);
    if(cfg.tree)check("candidate directory exists "+p,curr?.type==="tree");
    const child=await walk(ch,p,prior?.sha||null,curr?.sha||null);
    es.set(name,{path:name,mode:"040000",type:"tree",sha:child});
   }
  }));
  const expected=[...es.values()],computed=G.treeHash(expected);
  if(cfg.tree)check("complete unchanged-outside-declared-changes "+(path||"/"),actual.sha===computed&&eq([...actual.tree].sort((a,b)=>a.path.localeCompare(b.path)),[...expected].sort((a,b)=>a.path.localeCompare(b.path))));
  nodes.push({path,base_sha:old.sha,base_entries:old.tree,expected_sha:computed,expected_entries:expected,actual_sha:actual?.sha??null,actual_entries:actual?.tree??null});
  return computed;
 }
 const predicted=await walk(trie,"",cfg.base_tree,cfg.tree||null);
 let commit=null;
 if(cfg.candidate){
  commit=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+cfg.candidate}));
  check("candidate exact tree",commit.sha===cfg.candidate&&commit.tree.sha===cfg.tree&&predicted===cfg.tree);
  check("candidate exact sole parent",commit.parents.length===1&&commit.parents[0].sha===cfg.parent);
 }
 const out={schema:"p196.e8.complete-exact-change-tree-review.v3",status:cfg.tree?"PASS":"PREDICTED_NOT_PUBLISHED",base_tree:cfg.base_tree,parent:cfg.parent||null,candidate:cfg.candidate||null,tree:cfg.tree||null,predicted_tree:predicted,entries,additions,reused,replacements,complete_nodes:nodes,checks,check_count:checks.length,failures:checks.filter(x=>!x.pass),commit,opaque_reads:0,overwrites:replacements.length,deletions:0};
 if(cfg.key)store(cfg.key,out);
 return out;
}

