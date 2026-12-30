function z7SmallCut(M,kind){
 const core=[9,5,13,6,8,7,9,13,12,5,17];
 let states=kind==="twelfth"?[7,9,10,11,12,13,14,15,16,17].map(w=>[...core,w]):Array.from({length:12},(_,r)=>[...core,8,r]);
 const stages=[{phase:21,states}],counts=[];
 for(let t=21;t<45;t++){
  const map=new Map(),edges=[];let rejected=0;
  for(const q of states)for(let c=0;c<2;c++){
   const d=M.next(t,q,c);if(!d||!M.headDomain(t+1).includes(d[0]))continue;
   if(t+1===27&&d[6]===10){rejected++;continue;}
   if(t+1===36&&(d[4]!==15||d[6]!==0)){rejected++;continue;}
   if(t+1===37&&d.slice(0,6).join(",")!=="12,11,4,7,12,6"){rejected++;continue;}
   if(t+1===45&&d.slice(0,4).join(",")!=="4,5,12,14"){rejected++;continue;}
   map.set(d.join(","),d);edges.push({src:q,c,dst:d});
  }
  states=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
  counts.push({phase:t+1,states:states.length,edges:edges.length,rejected});stages.push({phase:t+1,states,edges});
 }
 return{kind,stages,counts,final:states};
}
