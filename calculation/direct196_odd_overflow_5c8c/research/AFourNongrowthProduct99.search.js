function searchFourNongrowthA99(maxStates=120000){
 const E=[[[4,1]],[[9,1],[14,2]],[[14,3]],[[4,0],[9,3]]];
 const advance=(stage,a,len,out)=>stage<2?(out===7?[[stage+1,0,0]]:[]):E[a].filter(e=>e[0]===out).map(e=>[2,e[1],Math.min(3,len+1)]);
 const start={pairs:Array.from({length:4},()=>[0,0]),low:0,high:1,delay:1,stage:0,a:0,len:0,index:0,residue:0,parity:0};
 const key=s=>[...s.pairs.flat(),s.low,s.high,s.delay,s.stage,s.a,s.len,s.index,s.residue,s.parity].join(",");
 const queue=[start],parents=new Map(),seen=new Set([key(start)]);let found=null,examined=0;
 for(let i=0;i<queue.length;i++){const s=queue[i],sk=key(s);examined++;
  for(let z=0;z<=18;z+=2){let x=z,ok=true;const centres=[x];for(const [lo,hi] of s.pairs){if(Math.floor((x+lo)/10)!==hi){ok=false;break;}x=2*((x+lo)%10);centres.push(x);}if(!ok||Math.floor((x+s.low)/10)!==s.high)continue;const out=(x+s.low)%10+s.delay;for(const[stage,a,len]of advance(s.stage,s.a,s.len,out))if(stage===2&&len>=3&&(a===0||a===2)&&(s.residue+(s.parity?10:1)*(x/2))%99===88){found={terminal:sk,z,centres,out};break;}if(found)break;}
  if(found)break;
  for(let q=0;q<=18;q++){if(s.index===0&&q===0)continue;let partial=[{x:q,pairs:[],values:[q]}];for(let j=0;j<4;j++){const next=[];for(const p of partial)for(let b=0;b<=1;b++){const[lo,hi]=s.pairs[j];if(Math.floor((p.x+b)/10)!==hi)continue;const l=Math.floor((p.x+lo)/10),y=2*p.x+lo+b-10*(l+hi);if(y<0||y>18)throw Error("range");next.push({x:y,pairs:[...p.pairs,[l,b]],values:[...p.values,y]});}partial=next;}
   for(const p of partial){if(s.index<3&&p.x!==[16,9,13][s.index])continue;for(let b=0;b<=1;b++){if(Math.floor((p.x+b)/10)!==s.high)continue;const out=(p.x+s.low)%10+s.delay;for(const[stage,a,len]of advance(s.stage,s.a,s.len,out)){const t={pairs:p.pairs,low:Math.floor((p.x+s.low)/10),high:b,delay:(p.x+b)%10,stage,a,len,index:Math.min(3,s.index+1),residue:(s.residue+(s.parity?10:1)*p.x)%99,parity:1-s.parity},tk=key(t);if(!seen.has(tk)){seen.add(tk);parents.set(tk,{prev:sk,q,values:p.values,out});queue.push(t);if(queue.length>maxStates)return{status:"BOUND_REACHED",states:queue.length,examined};}}}}
  }
 }
 if(found){const steps=[];let k=found.terminal;while(parents.has(k)){const p=parents.get(k);steps.push({...p,state:k});k=p.prev;}steps.reverse();found.steps=steps;found.words=Array.from({length:5},(_,j)=>{const half=steps.map(p=>p.values[j]);return[...half,found.centres[j],...[...half].reverse()];});const th=[...steps.map(p=>p.out),found.out];found.target=[...th,...[...th].reverse()];}
 return{status:found?"WITNESS":"EXHAUSTED",states:queue.length,examined,found,vertices:queue.map(key)};
}

if(typeof require!=='undefined'&&require.main===module) console.log(JSON.stringify(searchFourNongrowthA99(),null,2));
