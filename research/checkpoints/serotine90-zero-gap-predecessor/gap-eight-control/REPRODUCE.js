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
const api={earlierCells};
function prefixPaths(j){
 const nodes=[{id:0,offset:0,s:[0,0,1,0,0,0,0],pathCount:"1"}],edges=[],layers=[[0]];
 const counts=new Map([[0,1n]]), parents=new Map(),cache=new Map();
 let current=[0];
 for(let i=0;i<j;i++){
  const target=i===2?10:9,next=[],dedup=new Map();
  for(const pid of current){
   const p=nodes[pid],key=p.s.join(",");
   if(!cache.has(key))cache.set(key,api.earlierCells(p.s));
   for(const e of cache.get(key)){
    if(e.T!==target)continue;
    const k=e.next.join(",");let id=dedup.get(k);
    if(id===undefined){id=nodes.length;dedup.set(k,id);next.push(id);nodes.push({id,offset:i+1,s:e.next});counts.set(id,0n);}
    const eid=edges.length;edges.push({id:eid,from:pid,to:id,index:i,...e});
    counts.set(id,counts.get(id)+counts.get(pid));if(!parents.has(id))parents.set(id,eid);
   }
  }
  current=next;layers.push(current);
 }
 for(const n of nodes)n.pathCount=counts.get(n.id).toString();
 function pathTo(id){const p=[];while(parents.has(id)){const e=edges[parents.get(id)];p.push(e);id=e.from;}return p.reverse();}
 return {j,nodes,edges,layers,terminal:current.map(id=>({id,s:nodes[id].s,count:counts.get(id).toString(),path:pathTo(id)})),summary:{j,nodes:nodes.length,edges:edges.length,layers:layers.map((v,i)=>({i,states:v.length,paths:v.reduce((a,id)=>a+counts.get(id),0n).toString()}))}};
}

function carryRow(row){
 const carry=[0],digits=[];
 for(let i=0;i<row.length;i++){
  const n=row[i]+carry[i];digits.push(n%10);carry.push(Math.floor(n/10));
 }
 const terminal=carry[row.length];
 if(terminal)digits.push(terminal);
 const next=digits.map((x,i)=>x+digits[digits.length-1-i]);
 return {row:row.slice(),width:row.length,carry,digits,terminal,nextWidth:digits.length,next};
}

function admissible(row){
 return row.length>0 && row[0]>0 && row.every(x=>Number.isInteger(x)&&0<=x&&x<=18)
 && row.every((x,i)=>x===row[row.length-1-i])
 && (row.length%2===0||row[(row.length-1)/2]%2===0);
}

function value(row){return row.reduceRight((n,x)=>n*10n+BigInt(x),0n);}

function digitsForColumns(row){
 const d=new Array(row.length).fill(0);
 for(let i=0;i<Math.floor(row.length/2);i++){d[row.length-1-i]=Math.min(9,row[i]);d[i]=row[i]-d[row.length-1-i];}
 if(row.length%2)d[(row.length-1)/2]=row[(row.length-1)/2]/2;
 return d;
}

function reverseBig(n){return BigInt(n.toString().split("").reverse().join(""));}

function realize(item,j=16,gap=8) {
  const v=j+gap, path=item.prefix.path.concat(item.inner.edges);
  const half=path.map(e=>e.x), source=half.concat(half.slice(0,-1).reverse());
  const rows=[]; let a=source;
  for(const name of ["q","r","p","T","G","E","H","K","M"]) {const x=carryRow(a);rows.push({name,...x});a=x.next;}
  const [q,r,p,T,G,E,H,K,M]=rows, digits=digitsForColumns(source), nums=[value(digits)];
  for(let i=0;i<9;i++)nums.push(nums.at(-1)+reverseBig(nums.at(-1)));
  const cut=(R,i)=>[R.carry[i],R.carry[R.width-i]];
  const inlet=[q.row[j-1],...cut(q,j),...cut(r,j),...cut(p,j)];
  const checks={
    admissible:rows.every(x=>admissible(x.row)),
    canonical:digits.at(-1)>0&&digits.every(x=>Number.isInteger(x)&&0<=x&&x<=9),
    pairAlias:digits.every((x,i)=>x+digits[digits.length-1-i]===q.row[i]),
    numeric:rows.every((x,i)=>value(x.row)===nums[i+1]&&value(x.digits)===nums[i+1]),
    graphRows:path.every((e,i)=>e.x===q.row[i]&&e.R===r.row[i]&&e.P===p.row[i]&&e.T===T.row[i]),
    graphCuts:path.every((e,i)=>[q.row[i],...cut(q,i+1),...cut(r,i+1),...cut(p,i+1)].join(",")===e.next.join(",")),
    inlet:inlet.join(",")===item.inlet.join(","),
    clocks:rows.slice(0,8).map(x=>x.terminal).join(",")==="1,0,0,1,1,0,0,0",
    widths:rows.map(x=>x.width).join(",")===[2*v-1,2*v,2*v,2*v,2*v+1,2*v+2,2*v+2,2*v+2,2*v+2].join(","),
    finalLow:M.row.every(x=>x<=9),
    targetPrefix:T.row.slice(0,3).join(",")==="9,9,10"&&T.row.slice(3,j).every(x=>x===9)&&T.row[j]===4,
    eight:E.row[j+1]===8,
    nineStrip:E.row.slice(j+2,v).every(x=>x===9),
    exit10:E.row[v]===10,
    centre:T.row[v-1]===8+9*T.carry[v]&&T.row[v]===T.row[v-1]&&T.carry[v+1]===T.carry[v]&&G.row[v]===16,
    centreProfile:[E.row[v],H.row[v],K.row[v],M.row[v],H.carry[E.width-v]].join(",")==="10,1,3,7,0",
    entrance:T.row[j+1]===8+9*T.carry[j+2]&&T.row[j+2]===7+9*T.carry[j+3]&&T.carry[j+3]===T.carry[T.width-(j+2)]&&G.row[j+1]===12&&G.row[j+2]===15&&G.carry[j+3]===1&&G.carry[G.width-(j+2)]===1,
    mass:value(T.row)%9n===8n&&value(G.row)%9n===7n,
    targetCuts:item.inner.edges.every((e,k)=>T.carry[j+k+1]===e.targetLowAfter&&T.carry[T.width-(j+k+1)]===e.targetHighAfter),
    growthCuts:item.inner.edges.slice(1).every((e,k)=>G.row[j+k+1]===e.G&&G.carry[j+k+1]===e.growthLowBefore&&G.carry[j+k+2]===e.growthLowAfter),
    delayedBalance:item.inner.edges.slice(1).every((e,k)=>{const i=j+k+1;return T.carry[T.width-i+1]===e.targetPreviousHigh&&G.row[i]+10*(T.carry[i+1]+T.carry[T.width-i+1])===T.row[i]+T.row[i-1]+T.carry[i]+T.carry[T.width-i];}),
    r2777:r.row.slice(0,4).join(",")==="2,7,7,7"&&[1,2,3,4].every(i=>r.carry[i]===0&&r.carry[r.width-i]===0),
    pFourth:p.carry[4]===1&&p.carry[p.width-4]===0,
    fifth:[q.row[3],q.row[4],r.row[4],p.row[4],q.carry[4],q.carry[5],q.carry[q.width-3],q.carry[q.width-4],q.carry[q.width-5],r.carry[5],r.carry[r.width-5],p.carry[5],p.carry[p.width-5]].join(",")==="14,9,4,9,1,1,1,0,0,0,1,1,0"
  };
  return {j,v,inlet,innerWitness:item.wi,rows,canonicalDigits:digits,numbers:nums.map(String),
    canonicalResidues:nums.map(n=>({mod3:Number(n%3n),mod9:Number(n%9n),mod11:Number(n%11n)})),
    pairedResidues:rows.map(x=>({row:x.name,value:value(x.row).toString(),mod3:Number(value(x.row)%3n),mod9:Number(value(x.row)%9n),mod11:Number(value(x.row)%11n)})),
    targetHalf:T.row.slice(j,v),checks,allChecks:Object.values(checks).every(Boolean)};
}
function runExperiment() {
  const necessarySuperset=runCoupled(8,[0,1]), fullPrefixGCarrySubset=runCoupled(8,[1]), exactTargetPrefixAtJ16=prefixPaths(16), matches=[];
  for(let wi=0;wi<fullPrefixGCarrySubset.witnesses.length;wi++){
    const w=fullPrefixGCarrySubset.witnesses[wi],p=exactTargetPrefixAtJ16.terminal.find(p=>p.s.join(",")===w.inlet.s.join(","));
    if(p)matches.push({wi,inlet:w.inlet.s,prefix:p,inner:w});
  }
  const witnesses=matches.map(m=>realize(m));
  const selected=witnesses.findIndex(w=>w.allChecks&&w.canonicalResidues.every(x=>x.mod11===0)&&w.pairedResidues.every(x=>x.mod11===0));
  return {schema:"p196-gap8-complete-reproduction-v1",status:"COMPUTATIONAL_ONLY",graphs:{necessarySuperset,fullPrefixGCarrySubset,exactTargetPrefixAtJ16},witnesses,selected};
}
({runExperiment,realize,runCoupled,prefixPaths,earlierCells});
