(async function collectOverlay(base,after,grafts){
 const nodes=[],changes=[],failures=[];
 async function walk(path,b,a){
  if(b===a)return;
  const rr=await Promise.allSettled([b?eval(load("n2_GetTree"))(b):Promise.resolve(null),eval(load("n2_GetTree"))(a,true)]);
  for(const r of rr)if(r.status!=="fulfilled")throw r.reason;
  const bt=rr[0].value,at=rr[1].value;nodes.push({path,before:bt,after:at});
  const bm=new Map((bt?.tree||[]).map(x=>[x.path,x])),am=new Map(at.tree.map(x=>[x.path,x]));
  for(const [name,e]of bm)if(!am.has(name))failures.push({kind:"delete",path:path?path+"/"+name:name,before:e});
  const jobs=[];
  for(const [name,e]of am){const p=path?path+"/"+name:name,old=bm.get(name);if(old&&old.sha===e.sha&&old.type===e.type&&old.mode===e.mode)continue;
   if(grafts[p]){changes.push({path:p,before:old||null,after:e,atomic_graft:true});continue;}
   if(e.type==="tree"){if(old&&old.type!=="tree")failures.push({kind:"type_change",path:p});jobs.push(()=>walk(p,old?.sha||null,e.sha));}
   else changes.push({path:p,before:old||null,after:e,atomic_graft:false});
  }
  for(let i=0;i<jobs.length;i+=4){const out=await Promise.allSettled(jobs.slice(i,i+4).map(f=>f()));for(const r of out)if(r.status!=="fulfilled")throw r.reason;}
 }
 await walk("",base,after);nodes.sort((a,b)=>a.path.localeCompare(b.path));changes.sort((a,b)=>a.path.localeCompare(b.path));
 return{schema:"p196.complete-canonical-overlay-collection.v1",base_tree:base,after_tree:after,grafts,nodes,changes,failures};
})