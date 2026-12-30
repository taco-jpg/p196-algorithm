async function compareStdTrees(input){
 const base="https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/";
 const cache=load("std2_raw_trees")??{},pending=new Map(),reads=[];
 const get=async sha=>{
  if(cache[sha])return cache[sha].value;
  if(pending.has(sha))return pending.get(sha);
  const call=(async()=>{
   const r=await tools.mcp__codex_apps__github_fetch({url:base+sha});
   if(r.isError||typeof r.structuredContent?.content!=="string")throw Error("tree GET failed "+sha);
   const raw=r.structuredContent.content,value=JSON.parse(raw);
   if(value.sha!==sha||value.truncated===true||!Array.isArray(value.tree))throw Error("tree identity or truncation "+sha);
   cache[sha]={url:base+sha,text:raw,value};store("std2_raw_trees",cache);reads.push(sha);return value;
  })();pending.set(sha,call);return call;
 };
 const allResults=[];
 for(const spec of input){
  const changes=[],equalities=[],treePairs=[];
  const enumerate=async(sha,prefix,kind)=>{
   const t=await get(sha);
   await Promise.all(t.tree.map(async e=>{
    const path=prefix?prefix+"/"+e.path:e.path;
    if(e.type==="tree")await enumerate(e.sha,path,kind);
    else changes.push({status:kind,path,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size});
   }));
  };
  const walk=async(a,b,prefix)=>{
   if(a===b){equalities.push({path:prefix,sha:a});return;}
   const [ta,tb]=await Promise.all([get(a),get(b)]);treePairs.push({path:prefix,before:a,after:b,before_entries:ta.tree.length,after_entries:tb.tree.length});
   const ma=new Map(ta.tree.map(e=>[e.path,e])),mb=new Map(tb.tree.map(e=>[e.path,e]));
   await Promise.all([...new Set([...ma.keys(),...mb.keys()])].map(async n=>{
    const x=ma.get(n),y=mb.get(n),path=prefix?prefix+"/"+n:n;
    if(x&&y&&x.sha===y.sha&&x.mode===y.mode&&x.type===y.type){equalities.push({path,sha:x.sha,mode:x.mode,type:x.type});return;}
    if(!x){if(y.type==="tree")await enumerate(y.sha,path,"added");else changes.push({status:"added",path,mode:y.mode,type:y.type,git_blob:y.sha,bytes:y.size});return;}
    if(!y){if(x.type==="tree")await enumerate(x.sha,path,"deleted");else changes.push({status:"deleted",path,mode:x.mode,type:x.type,git_blob:x.sha,bytes:x.size});return;}
    if(x.type==="tree"&&y.type==="tree"&&x.mode===y.mode)await walk(x.sha,y.sha,path);
    else changes.push({status:"modified",path,before:x,after:y});
   }));
  };
  await walk(spec.before,spec.after,"");
  allResults.push({name:spec.name,before:spec.before,after:spec.after,changes:changes.sort((a,b)=>a.path.localeCompare(b.path)),unchanged:equalities.sort((a,b)=>a.path.localeCompare(b.path)),changed_tree_pairs:treePairs.sort((a,b)=>a.path.localeCompare(b.path))});
 }
 store("std2_raw_trees",cache);return {comparisons:allResults,unique_tree_reads:Object.keys(cache).length,new_reads:reads};
}