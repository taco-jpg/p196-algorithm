return function makeMain24Merkle(H,tools,store,load){
 const T=new Function("H","tools","store","load",load("main24:cloudtree-helper").text)(H,{mcp__codex_apps__github_fetch:async args=>{
   const r=await tools.mcp__codex_apps__github_fetch(args);
   const m=args.url.match(/\/git\/trees\/([0-9a-f]{40})$/);
   if(m){store("main24:tree:"+m[1]+":provider",r);if(!r.isError&&typeof r.structuredContent?.content==="string"){const raw=r.structuredContent.content;store("main24:tree:"+m[1],{text:raw,value:JSON.parse(raw)});}}
   return r;
 }},store,load);
 const tuple=e=>e?Object.fromEntries(["mode","type","sha","size"].filter(k=>e[k]!==undefined).map(k=>[k,e[k]])):null;
 async function diff(before,after){
  const pairs=[],changes=[],boundaries=[];
  async function visit(a,b,path){
   if(a===b)return;
   const [old,next]=await Promise.all([a?T.loadTree(a):Promise.resolve({sha:null,entries:[]}),b?T.loadTree(b):Promise.resolve({sha:null,entries:[]})]);
   pairs.push({path,before_sha:a,after_sha:b,before_entries:old.entries,after_entries:next.entries});
   const om=new Map(old.entries.map(e=>[e.path,e])),nm=new Map(next.entries.map(e=>[e.path,e]));
   for(const name of Array.from(new Set([...om.keys(),...nm.keys()])).sort()){
    const x=om.get(name)||null,y=nm.get(name)||null,p=path?path+"/"+name:name;
    if(x&&y&&x.mode===y.mode&&x.type===y.type&&x.sha===y.sha){boundaries.push({path:p,entry:tuple(x)});continue;}
    if((!x||x.type==="tree")&&(!y||y.type==="tree")){await visit(x?.sha||null,y?.sha||null,p);continue;}
    if(x?.type==="tree"||y?.type==="tree")throw Error("Directory/blob kind replacement requires explicit handling: "+p);
    changes.push({path:p,operation:!x?"ADD":!y?"DELETE":"MODIFY",before:tuple(x),after:tuple(y)});
   }
  }
  await visit(before,after,"");
  changes.sort((a,b)=>a.path.localeCompare(b.path));
  if(new Set(changes.map(x=>x.path)).size!==changes.length)throw Error("Duplicate changed paths");
  return {before_tree:before,after_tree:after,pairs,changes,unchanged_boundaries:boundaries};
 }
 return {T,diff};
};