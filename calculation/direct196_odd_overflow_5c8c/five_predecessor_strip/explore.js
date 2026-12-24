function exploreEarlierFiveStrip(depthLimit=14,stateLimit=20000) {
  const growth=[1,1,0,0,0], fixed=[[9,9,11],[10,9,1],[1,0,11,3],[2,1,2,7],[4,2,4,14],[8,4,9,9,14,14]];
  const initial={states:[[0,1,1],[0,1,1],[0,0,0],[0,0,0],[0,0,0]],route:1,rows:[[],[],[],[],[],[]]};
  let current=[initial]; const stages=[], witnesses=[];
  const key=n=>JSON.stringify([n.states,n.route]);
  for(let i=0;i<depthLimit;i++) {
    const next=new Map(), emitWords=new Map();
    for(const n of current)for(let x=0;x<=18;x++) {
      if(i<fixed[0].length && x!==fixed[0][i])continue;
      const rec=(j,input,ss,coeffs)=>{
        if(i<fixed[j].length && input!==fixed[j][i])return;
        if(j===5) {
          let route=n.route;
          if(i>=2) {
            if(input===9 && (route===1||route===3)){}
            else if(input===(route===1||route===2?14:4))route=(route+1)%4;
            else return;
          }
          const node={states:ss,route,rows:n.rows.map((r,jj)=>r.concat(coeffs[jj]))};
          const k=key(node);
          if(!next.has(k)) {if(next.size>=stateLimit)throw Error("state budget"); next.set(k,node);}
          const w=node.rows[5].join(",");
          if(!emitWords.has(w))emitWords.set(w,node);
          return;
        }
        const [l,h,d]=n.states[j];
        for(let hi=0;hi<=1;hi++) {
          if(Math.floor((input+hi)/10)!==h)continue;
          const output=(input+l)%10+(growth[j]?d:(input+hi)%10);
          const s=[Math.floor((input+l)/10),hi,growth[j]?(input+hi)%10:0];
          rec(j+1,output,ss.concat([s]),coeffs.concat(output));
        }
      };
      rec(0,x,[],[x]);
    }
    const ws=[...emitWords.values()];
    stages.push({width:i+1,states:next.size,distinct_observed_I_prefixes:ws.length,
      sample_I:ws.slice(0,20).map(w=>w.rows[5])});
    witnesses.push(ws.slice(0,30));
    current=[...next.values()];
    if(!current.length)break;
  }
  return {status:"COMPUTATIONAL_STRIP_ONLY_PENDING_LEAN",growth,fixed,depthLimit,stateLimit,stages,witnesses,
    scope:"Five original literal inward transitions R→P→L→K→J→I with exact initial prefixes, terminal growths11000, and the existing neutral Route for I. Finite-prefix paths only; no centre closure or actual196 reachability asserted."};
}