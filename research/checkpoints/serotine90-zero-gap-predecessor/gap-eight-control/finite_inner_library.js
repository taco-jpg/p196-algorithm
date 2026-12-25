/* Computational compatibility experiment; not a Lean proof.
Repository taco-jpg/p196-algorithm.
Accepted input: NineStripStates 6dd36335a866408eabfbc65241ce4fa68bd6d0cb.
Task p196-r179-2777-variable-gap-coupled-central-compatibility, fence1.
No modular-divisibility assumption or coefficient-nine carry reset.

Offset t means i=j+t; gap d means v=j+d.
Earlier source widths are L=2*v-1, W=V=2*v.
T=nextColumns p V; G=nextColumns T V, with G width2*v+1.
All target low/high cuts and G-low cuts are actual symbolic carries.
The initial graph is a necessary-condition superset: it starts from the
accepted live-state inlet and includes both possible G low carries at j+1.
It does not assert that every inlet/path has an outer-prefix realization.
*/
const LIVE_STATES = [[9,1,0,0,1,1,0],[4,0,0,1,1,1,0],[4,0,1,1,1,1,0],[7,0,0,1,1,0,0],[7,0,1,1,1,0,0],[9,0,1,1,0,1,0],[16,1,0,1,1,0,0],[16,1,1,1,1,0,0],[4,0,1,1,1,0,1],[11,1,1,0,1,0,0],[14,1,0,0,0,1,0],[9,0,1,1,0,0,1],[14,1,0,0,0,0,1],[14,1,1,0,0,0,1],[16,1,0,0,1,1,1],[16,1,1,0,1,1,1],[2,0,0,0,0,1,1],[2,0,1,0,0,1,1],[9,1,0,0,1,0,1],[11,1,0,0,0,1,1],[11,1,1,0,0,1,1]];
const FLOOR10 = n => Math.floor(n/10);
const MOD10 = n => n%10;
function stateKey(s) { return s.join(","); }
function coupledKey(n) {
  return n.s.join(",")+"|"+[n.prevT,n.tLow,n.tHigh,n.gLow].join(",");
}
function earlierCells(s) {
  const [prev,ql,qh,rl,rh,pl,ph]=s, out=[];
  for(let x=0;x<=18;x++) for(let a=0;a<=1;a++) {
    if(FLOOR10(x+a)!==qh) continue;
    const R=MOD10(x+ql)+MOD10(prev+qh);
    for(let b=0;b<=1;b++) {
      if(FLOOR10(R+b)!==rh) continue;
      const P=MOD10(R+rl)+MOD10(R+b);
      for(let c=0;c<=1;c++) {
        if(FLOOR10(P+c)!==ph) continue;
        const T=MOD10(P+pl)+MOD10(P+c);
        out.push({
          x,a,b,c,R,P,T,
          next:[x,FLOOR10(x+ql),a,FLOOR10(R+rl),b,FLOOR10(P+pl),c]
        });
      }
    }
  }
  return out;
}
function terminalTests(parent,edge,node,gap) {
  const evenGap=gap%2===0;
  const expectedG=evenGap?16:4;
  const halfCentre=expectedG/2;
  const Gcentre=2*MOD10(node.prevT+node.tLow);
  const Ghigh=FLOOR10(Gcentre+node.gLow);
  const Ecentre=MOD10(Gcentre+node.gLow)+MOD10(edge.G+Ghigh);
  const c={
    qCentreEven:edge.x%2===0,
    qActualCutAlias:edge.a===parent.s[1],
    qOtherCutAlias:node.s[1]===parent.s[2],
    rCentralCuts:node.s[3]===node.s[4],
    pCentralCuts:node.s[5]===node.s[6],
    targetCentralCuts:node.tLow===node.tHigh,
    targetCentreFibre:node.prevT===halfCentre+9*node.tLow,
    growthCentre:Gcentre===expectedG,
    growthCentreHigh:Ghigh===FLOOR10(expectedG),
    growthLastBackward:FLOOR10(edge.G+Ghigh)===node.gLow,
    exitTen:Ecentre===10
  };
  return {checks:c,all:Object.values(c).every(Boolean),Gcentre,Ghigh,Ecentre};
}
function runCoupled(gap=8,initialGCarry=[0,1]) {
  if(!Number.isInteger(gap)||gap<3) throw new Error("Invalid gap");
  const cache=new Map();
  const cells=s=>{
    const k=stateKey(s);
    if(!cache.has(k))cache.set(k,earlierCells(s));
    return cache.get(k);
  };
  const nodes=[],edges=[],layers=[],counts=new Map(),witnessParent=new Map();
  const initial=[];
  for(let inlet=0;inlet<LIVE_STATES.length;inlet++){
    const s=LIVE_STATES[inlet];
    const id=nodes.length;
    nodes.push({id,offset:0,inlet,s:s.slice(),kind:"live_inlet"});
    counts.set(id,1n);initial.push(id);
  }
  layers.push(initial);
  let current=initial;
  for(let offset=0;offset<gap;offset++){
    const next=[],dedup=new Map();
    const put=(parent,e,n,extras)=>{
      const key=coupledKey(n);
      let id=dedup.get(key);
      if(id===undefined){
        id=nodes.length;dedup.set(key,id);next.push(id);
        nodes.push({id,offset:offset+1,...n});
        counts.set(id,0n);
      }
      const eid=edges.length;
      const edge={id:eid,from:parent.id,to:id,offset,...e,...extras};
      edges.push(edge);
      counts.set(id,counts.get(id)+counts.get(parent.id));
      if(!witnessParent.has(id))witnessParent.set(id,eid);
    };
    for(const pid of current){
      const p=nodes[pid];
      for(const e of cells(p.s)){
        if(offset===0){
          if(e.T!==4)continue;
          // With target coefficient4, its current reflected carry is0
          // and its next low carry is0 for either incoming target low bit.
          for(let h=0;h<=1;h++)for(const g of initialGCarry){
            put(p,e,{s:e.next,prevT:4,tLow:0,tHigh:h,gLow:g},{
              targetHighBefore:0,targetHighAfter:h,targetLowAfter:0,
              initialization:"necessary_superset_after_actual_four"
            });
          }
          continue;
        }
        if(offset===1 && e.T!==8 && e.T!==17)continue;
        if(offset===2 && e.T!==7+9*p.tHigh)continue;
        for(let z=0;z<=1;z++){
          if(FLOOR10(e.T+z)!==p.tHigh)continue;
          const lowNext=FLOOR10(e.T+p.tLow);
          if(offset===2 && lowNext!==p.tHigh)continue;
          const G=MOD10(e.T+p.tLow)+MOD10(p.prevT+p.tHigh);
          const gNext=FLOOR10(G+p.gLow);
          const rho=(offset-1)%2===0?3:6;
          if(G!==rho+9*gNext)continue;
          if(offset===1 && G!==12)continue;
          if(offset===2 && G!==15)continue;
          const previousHigh=FLOOR10(p.prevT+p.tHigh);
          const balanceLeft=G+10*(lowNext+previousHigh);
          const balanceRight=e.T+p.prevT+p.tLow+p.tHigh;
          if(balanceLeft!==balanceRight)throw new Error("Delayed-cut balance mismatch");
          put(p,e,{s:e.next,prevT:e.T,tLow:lowNext,tHigh:z,gLow:gNext},{
            G,rho,targetLowBefore:p.tLow,targetHighBefore:p.tHigh,
            targetLowAfter:lowNext,targetHighAfter:z,
            targetPreviousHigh:previousHigh,
            growthLowBefore:p.gLow,growthLowAfter:gNext,
            balanceLeft,balanceRight
          });
        }
      }
    }
    current=next;layers.push(current);
  }
  const terminal=[],rejectionCounts={};
  for(const edge of edges){
    if(edge.offset!==gap-1)continue;
    const parent=nodes[edge.from],node=nodes[edge.to];
    const t=terminalTests(parent,edge,node,gap);
    for(const [k,ok] of Object.entries(t.checks)){
      if(!ok)rejectionCounts[k]=(rejectionCounts[k]||0)+1;
    }
    if(t.all)terminal.push({edge:edge.id,node:node.id,count:counts.get(parent.id).toString(),...t});
  }
  function pathTo(id){
    const path=[];
    while(witnessParent.has(id)){
      const eid=witnessParent.get(id),e=edges[eid];
      path.push(e);id=e.from;
    }
    path.reverse();return {inlet:nodes[id],edges:path};
  }
  const witnesses=terminal.map(t=>{
    const last=edges[t.edge],prefix=pathTo(last.from);
    return {terminal:t,inlet:prefix.inlet,edges:prefix.edges.concat([last])};
  });
  const raw={
    schema:"p196-gap-coupled-inner-graph-v1",status:"COMPUTATIONAL_ONLY",
    gap,initialGCarry,liveSource:"6dd36335a866408eabfbc65241ce4fa68bd6d0cb",
    nodes:nodes.map(n=>({...n,pathCount:counts.get(n.id).toString()})),
    edges,layers,terminal,witnesses,rejectionCounts,
    summary:{
      layers:layers.map((ids,i)=>({offset:i,states:ids.length,pathCount:ids.reduce((a,id)=>a+counts.get(id),0n).toString()})),
      nodes:nodes.length,edges:edges.length,terminalEdges:terminal.length,
      terminalPaths:terminal.reduce((a,t)=>a+BigInt(t.count),0n).toString(),
      earlierCellStates:cache.size
    }
  };
  return raw;
}
({LIVE_STATES,earlierCells,runCoupled,terminalTests});
