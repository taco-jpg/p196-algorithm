function locate(originalProgram) {
 const pred=new Function(originalProgram)(),key=h=>h.join(",");
 const start=[10,4,5,9],seen=new Map([[key(start),{head:start,parent:null,via:null,depth:0}]]),queue=[start],hits=[];
 let processed=0,limitHit=false;
 for(let at=0;at<queue.length;at++){
  const h=queue[at],entry=seen.get(key(h));if(entry.depth>=10)continue;
  for(const p of pred(h)){
   const k=key(p.head);if(seen.has(k))continue;
   seen.set(k,{head:p.head,parent:key(h),via:p,depth:entry.depth+1});queue.push(p.head);
   if(p.head.slice(0,3).join(",")==="5,6,5"){
    const path=[];let e=seen.get(k);while(e){path.push(e);e=e.parent?seen.get(e.parent):null;}hits.push(path.reverse());
   }
   if(seen.size>=5000){limitHit=true;break;}
  }
  processed++;if(limitHit)break;
 }
 return {schema:"p196.owned10459-bounded-caller-locator.v1",status:"LOCAL_SCALAR_PATHS_ONLY_NOT_ACTUAL_OCCURRENCE",depth_limit:10,node_limit:5000,limit_hit:limitHit,visited:seen.size,processed,paths:hits,source_program:originalProgram,known_claim:"No actual canonical witness or new exhaustive graph certificate is asserted."};
}
return locate;