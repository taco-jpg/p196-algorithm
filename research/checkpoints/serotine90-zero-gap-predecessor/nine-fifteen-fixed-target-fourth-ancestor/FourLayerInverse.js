// Preserved inverse scalar construction used for the fixed four-layer certificate.
// Source-only checkpoint. No native/Lean execution is performed by storing this file.
// Every used step sets central=false; this is the fixed prefix through column22.
function inverseFourLayerCertificate() {
  const encode=s=>s[0]*256+s.slice(1).reduce((z,x,i)=>z+x*2**i,0);
  const decode=z=>[Math.floor(z/256),...Array.from({length:8},(_,i)=>Math.floor(z/2**i)%2)];
  const ng=function ngOptions(lo,hi,y){const out=[];for(let x=0;x<=18;x++)for(let nh=0;nh<=1;nh++)if(Math.floor((x+nh)/10)===hi&&(x+lo)%10+(x+nh)%10===y)out.push({x,lo:Math.floor((x+lo)/10),hi:nh});return out;};
  const gg=function gOptions(prev,lo,hi,y){const out=[];for(let x=0;x<=18;x++)for(let nh=0;nh<=1;nh++)if(Math.floor((x+nh)/10)===hi&&(x+lo)%10+(prev+hi)%10===y)out.push({x,lo:Math.floor((x+lo)/10),hi:nh});return out;};
  const next=function next(state,y,pNine=false,central=false){const [prev,ql,qh,al,ah,bl,bh,pl,ph]=decode(state),out=[];
 for(const p of ng(pl,ph,y)){if(pNine&&p.x!==9)continue;
 for(const b of ng(bl,bh,p.x))for(const a of ng(al,ah,b.x))for(const q of gg(prev,ql,qh,a.x)){
  if(central&&(q.x%2!==0||q.lo!==qh||q.hi!==ql||a.lo!==a.hi||b.lo!==b.hi||p.lo!==p.hi))continue;
  out.push({state:encode([q.x,q.lo,q.hi,a.lo,a.hi,b.lo,b.hi,p.lo,p.hi]),coefficients:[q.x,a.x,b.x,p.x]});
 }}
 return out;
};
  const target=[9,9,10,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,8,7,5,9,13,11,11,13,9,5,7,8,4,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,9,9];
  let current=[2689,2691];
  const stages=[{cut:1,states:current}],checks=[];
  for(let i=1;i<=22;i++) {
    const out=new Set();let edges=0;
    for(const s of current)for(const e of next(s,target[i],i===1,false)) { out.add(e.state); edges++; }
    const nextStates=[...out].sort((a,b)=>a-b);
    checks.push({column:i,sourceCount:current.length,targetCount:nextStates.length,validEdges:edges});
    stages.push({cut:i+1,column:i,target:target[i],states:nextStates});current=nextStates;
  }
  return {stages,checks,finalStates:current.map(decode),finalPCutsEqual:current.every(z=>decode(z)[7]===decode(z)[8]),native:false};
}
