// Benign decimal reverse-and-add structural experiment. DATA ONLY; no orbit or formal completeness claim.
function explore(F) {
  const r=F-5, seeds=[];
  for(let p=0;p<=1;p++) for(let t=0;t<=1;t++) for(let D=0;D<=1;D++) {
    const A=F+9*p, B=F===7?9*(D+t):7+9*t;
    if(F===8&&D!==1)continue;
    if(Math.floor((B+p)/10)!==t)continue;
    for(let h=0;h<=1;h++) {
      if(Math.floor((B+h)/10)!==t)continue;
      const g=(B+p-10*t)+(A+t-10*p);
      if(g!==(9-r)+9*D||Math.floor((g+1)/10)!==D)continue;
      seeds.push({state:[t,h,B+h-10*t,D,r],seed:{F,A,B,p,t,D,h,g}});
    }
  }
  const key=s=>s.join(","), nodes=new Map(),queue=[],edges=[],terminals=[];
  for(const row of seeds)if(!nodes.has(key(row.state))){const n={state:row.state,distance:0,seed:row.seed,parent:null};nodes.set(key(row.state),n);queue.push(n);}
  for(let pos=0;pos<queue.length;pos++){
    const node=queue[pos],[p,h,z,k,a]=node.state,last=9-a;
    const possible=F===7?(last===2?z===4:[4,6,7,8].includes(z)):(last===3?[8,9].includes(z):[2,3].includes(z));
    if(p===h&&possible)terminals.push(node);
    for(let x=0;x<=18;x++)for(let hn=0;hn<=1;hn++){
      if(Math.floor((x+hn)/10)!==h)continue;
      const pn=Math.floor((x+p)/10),lo=x+p-10*pn,hi=x+hn-10*h,g=lo+z,kn=Math.floor((g+k)/10);
      if(g!==a+9*kn)continue;
      const ns=[pn,hn,hi,kn,9-a],nk=key(ns);
      edges.push({from:key(node.state),to:nk,x,hn,g});
      if(!nodes.has(nk)){const nn={state:ns,distance:node.distance+1,parent:key(node.state),edge:{x,hn,g},seed:node.seed};nodes.set(nk,nn);queue.push(nn);}
    }
  }
  return {F,r,seeds,states:[...nodes.values()],edges,terminals};
}

function realize(results) {
  const next=q=>{let c=0;const d=[];for(const x of q){const y=x+c;d.push(y%10);c=Math.floor(y/10);}if(c)d.push(c);return{carry:c,word:d.map((x,i)=>x+d[d.length-1-i])};};
  const out=[];
  for(const R of results){const nodes=new Map(R.states.map(n=>[n.state.join(","),n]));
    for(const terminal of R.terminals){const xs=[];let node=terminal;while(node.parent!==null){xs.push(node.edge.x);node=nodes.get(node.parent);}xs.reverse();
      const j=6,v=j+3+xs.length,left=[9,9,10,9,9,9,4,node.seed.A,node.seed.B,...xs],q=left.concat([...left].reverse());
      if(left.length!==v)throw Error("Length mismatch");
      const qg=next(q),ge=next(qg.word),eh=next(ge.word),hk=next(eh.word),km=next(hk.word),E=ge.word;
      const physical=qg.carry===1&&ge.carry===1&&eh.carry===0&&hk.carry===0&&km.carry===0&&km.word.every(x=>x<=9)&&E[j+1]===R.F&&E[j+2]===9&&E[v]!==9&&E.slice(j+2,v).every(x=>x===9);
      let value=0n;for(let i=q.length-1;i>=0;i--)value=value*10n+BigInt(q[i]);
      out.push({F:R.F,j,v,L:q.length,terminal:terminal.state,seed:node.seed,xs,q,g:qg.word,E,H:eh.word,K:hk.word,M:km.word,carries:[qg.carry,ge.carry,eh.carry,hk.carry,km.carry],maxM:Math.max(...km.word),all_physical_hypotheses:physical,source_value_mod9:Number(value%9n),source_value:value.toString()});
    }
  }return out;
}

const results=[explore(7),explore(8)];
console.log(JSON.stringify({status:"DATA_ONLY_LEAN_WITNESSES_PENDING",results,realizations:realize(results)},null,2));
