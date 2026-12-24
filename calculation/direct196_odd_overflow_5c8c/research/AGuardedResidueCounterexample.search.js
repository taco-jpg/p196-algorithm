function searchAGuardedParity99(){
 const E=[[[4,1]],[[9,1],[14,2]],[[14,3]],[[4,0],[9,3]]];
 function target(stage,a,label,len){
  if(stage<2) return label===7?[[stage+1,0,0]]:[];
  return E[a].filter(e=>e[0]===label).map(e=>[2,e[1],Math.min(3,len+1)]);
 }
 const start={low:0,high:1,delay:1,started:false,stage:0,a:0,len:0,odd:false,residue:0,parity:0,index:0};
 function key(s){return [s.low,s.high,s.delay,+s.started,s.stage,s.a,s.len,+s.odd,s.residue,s.parity,s.index].join(",");}
 const queue=[start],seen=new Set([key(start)]),parent=new Map(),vertices=[];
 let found=null;
 for(let i=0;i<queue.length;i++){
  const s=queue[i],sk=key(s);vertices.push(sk);
  for(let z=0;z<=18;z+=2){
   if(!s.started&&z===0)continue;
   if(Math.floor((z+s.low)/10)!==s.high)continue;
   const out=(z+s.low)%10+s.delay;
   for(const [stage,a,len] of target(s.stage,s.a,out,s.len))
    if(stage===2&&len>=3&&(a===0||a===2)&&s.odd&&((2*s.residue+(s.parity?10:1)*z)%99===77)&&found===null){found={terminal:sk,z,out};}
  }
  if(found)break;
  for(let q=0;q<=18;q++){
   if(!s.started&&q===0)continue;
   if(s.index<3&&q!==[16,9,13][s.index])continue;
   for(let b=0;b<=1;b++){
    if(Math.floor((q+b)/10)!==s.high)continue;
    const out=(q+s.low)%10+s.delay;
    for(const [stage,a,len] of target(s.stage,s.a,out,s.len)){
     const t={low:Math.floor((q+s.low)/10),high:b,delay:(q+b)%10,started:true,stage,a,len,odd:s.odd||q%2===1,residue:(s.residue+(s.parity?10:1)*q)%99,parity:1-s.parity,index:Math.min(3,s.index+1)},tk=key(t);
     if(!seen.has(tk)){seen.add(tk);parent.set(tk,{prev:sk,q,out});queue.push(t);}
    }
   }
  }
 }
 if(found){const steps=[];let k=found.terminal;while(parent.has(k)){const p=parent.get(k);steps.push({...p,state:k});k=p.prev;}steps.reverse();found.steps=steps;found.half=steps.map(s=>s.q);found.word=[...found.half,found.z,...[...found.half].reverse()];found.targetHalf=[...steps.map(s=>s.out),found.out];found.target=[...found.targetHalf,...[...found.targetHalf].reverse()];}
 return {states:queue.length,found,vertices};
}

if(typeof require !== 'undefined' && require.main===module) console.log(JSON.stringify(searchAGuardedParity99(),null,2));
