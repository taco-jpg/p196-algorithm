function joinLaterSurvivor(M,prior){
 let states=prior.stages[prior.stages.length-1].states.filter(q=>q[4]===15&&q[6]===0);
 const stages=[{phase:36,states}],counts=[];
 for(let t=36;t<53;t++){
  const map=new Map(),edges=[];let profileReject=0;
  for(const q of states)for(let c=0;c<2;c++){
   const dst=M.next(t,q,c);if(!dst||!M.headDomain(t+1).includes(dst[0]))continue;
   if(t+1===37&&dst.slice(0,6).join(",")!=="12,11,4,7,12,6"){profileReject++;continue;}
   if(t+1===45&&dst.slice(0,4).join(",")!=="4,5,12,14"){profileReject++;continue;}
   if(t+1===49&&!["10,8,8","10,8,9"].includes(dst.slice(0,3).join(","))){profileReject++;continue;}
   if(t+1===53&&dst[2]===6){profileReject++;continue;}
   map.set(dst.join(","),dst);edges.push({src:q,c,dst});
  }
  states=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
  counts.push({phase:t+1,states:states.length,edges:edges.length,profileReject});
  stages.push({phase:t+1,states,edges});
 }
 return{z:prior.z,depth:prior.depth,counts,stages,final53:states};
}
