return async function(U,store,load,maxRounds){
 const stageMap=new Map(load("m26:original_stages").map(x=>[x.id,x]));
 let pending=load("m26:diff_pending");
 for(let round=0;round<maxRounds&&pending.length;round++){
  const missing=[...new Set(pending.flatMap(p=>[p.before,p.after]).filter(s=>s&&!load("m26:rest:trees:"+s)))].slice(0,16);
  if(missing.length){
   const rs=await Promise.allSettled(missing.map(s=>U.rest("trees",s)));
   const fail=rs.map((r,i)=>r.status==="rejected"?{sha:missing[i],error:String(r.reason)}:null).filter(Boolean);
   if(fail.length){store("m26:diff_failures",fail);throw Error(JSON.stringify(fail));}
  }
  const next=[];
  for(const p of pending){
   if(p.before&&!load("m26:rest:trees:"+p.before)||p.after&&!load("m26:rest:trees:"+p.after)){next.push(p);continue;}
   const b=p.before?load("m26:rest:trees:"+p.before).doc.tree:[],a=p.after?load("m26:rest:trees:"+p.after).doc.tree:[];
   const S=stageMap.get(p.stage);S.complete_node_pairs.push({path:p.path,before_sha:p.before,after_sha:p.after,before_entries:b,after_entries:a});
   const bm=new Map(b.map(e=>[e.path,e])),am=new Map(a.map(e=>[e.path,e]));
   for(const n of new Set([...bm.keys(),...am.keys()])){
    const be=bm.get(n),ae=am.get(n),path=p.path?p.path+"/"+n:n;
    if(U.eq(U.norm(be),U.norm(ae))){S.unchanged_boundaries.push({path,entry:U.norm(be)});continue;}
    if(be?.type==="tree"||ae?.type==="tree"){
     if(be&&be.type!=="tree"||ae&&ae.type!=="tree")throw Error("type-changing path "+path);
     next.push({stage:p.stage,path,before:be?.sha??null,after:ae?.sha??null});
    }else{
     if(be&&be.type!=="blob"||ae&&ae.type!=="blob")throw Error("nonblob "+path);
     S.operations.push({path,operation:!be?"ADD":!ae?"DELETE":"MODIFY",before:U.norm(be),after:U.norm(ae)});
    }
   }
  }
  pending=next;
  store("m26:original_stages",[...stageMap.values()]);store("m26:diff_pending",pending);
 }
 return {pending:pending.length,stages:[...stageMap.values()].map(s=>({id:s.id,nodes:s.complete_node_pairs.length,operations:s.operations.length,boundaries:s.unchanged_boundaries.length}))};
};