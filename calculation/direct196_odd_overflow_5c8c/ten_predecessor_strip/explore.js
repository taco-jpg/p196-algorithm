function examineFiniteAHistory(m,b,maxDepth=12,stateLimit=1000,edgeLimit=20000) {
  const growth=[1,1,0,0,0,0,1,0,1,0];
  const fixed=[[9,9,11],[10,9,1],[1,0,11,3],[2,1,2,7],[4,2,4,14],[8,4,9,9],
    [16,...Array(m+2).fill(9),b===0?16:11],
    [7,7,...Array(m+1).fill(0),...(b===0?[7,7]:[2,9])],
    [14,14,...Array(m+1).fill(0),...(b===0?[14,14]:[5,9])],
    [5,10,5,...Array(m).fill(0),5,b===0?10:15],
    [11,0,11,...Array(m).fill(0),11,b]];
  let current=[{states:growth.map(g=>[0,g,g]),route:1}];const stages=[];
  let edgeCount=0,limited=false;
  for(let i=0;i<maxDepth;i++){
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
    current=[...next.values()];stages.push({width:i+1,states:current,edges,complete:!limited});
    if(limited||!current.length)break;
  }
  return {status:"COMPUTATIONAL_ONLY_PENDING_LEAN",m,b,maxDepth,stateLimit,edgeLimit,growth,fixed,stages,edgeCount,limited,
    exhausted:!limited && current.length===0,
    scope:"Bounded recovery of interrupted new ten-layer exploration; no result from the interrupted attempt is assumed. Original coupled R/P/L/K/J/I/H/G/F/E to binary D; prefix paths only."};
}