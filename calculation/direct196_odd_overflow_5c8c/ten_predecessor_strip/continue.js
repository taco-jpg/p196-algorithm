function extendFiniteAHistory(record,maxDepth=16) {
  const r=JSON.parse(JSON.stringify(record)),{m,b,growth,fixed,stateLimit,edgeLimit}=r;
  let current=r.stages.at(-1).states,edgeCount=r.edgeCount,limited=false;
  for(let i=r.stages.length;i<maxDepth;i++){
    const next=new Map(),edges=[];
    for(const n of current)for(let x=0;x<=18;x++){
      const rec=(j,input,ss,cs,route)=>{
        if(limited)return;
        if(i<fixed[j].length && input!==fixed[j][i])return;
        if(j===5 && i>=2 && i<m+3){
          if(input===9 && (route===1||route===3)){}
          else if(input===(route===1||route===2?14:4))route=(route+1)%4;
          else return;
        }
        if(j===10){
          if(input!==0&&input!==11)return;
          const node={states:ss,route},k=JSON.stringify(node);
          if(!next.has(k)){if(next.size>=stateLimit){limited=true;return;}next.set(k,node);}
          if(edgeCount>=edgeLimit){limited=true;return;}
          edgeCount++;edges.push({from:JSON.stringify(n),to:k,coefficients:cs});return;
        }
        const [lo,hi,delay]=n.states[j];
        for(let h=0;h<=1;h++){
          if(Math.floor((input+h)/10)!==hi)continue;
          const output=(input+lo)%10+(growth[j]?delay:(input+h)%10);
          rec(j+1,output,ss.concat([[Math.floor((input+lo)/10),h,growth[j]?(input+h)%10:0]]),cs.concat(output),route);
        }
      };rec(0,x,[],[x],n.route);
      if(limited)break;
    }
    current=[...next.values()];r.stages.push({width:i+1,states:current,edges,complete:!limited});
    if(limited||!current.length)break;
  }
  r.maxDepth=maxDepth;r.edgeCount=edgeCount;r.limited=limited;
  r.exhausted=!limited&&current.length===0;
  r.continuation={original_frozen_commit:"55ef5993d1cd4e759473e74a7af70b6b4082ac0e",original_depth:record.stages.length,original_prefix_recomputed:false};
  return r;
}