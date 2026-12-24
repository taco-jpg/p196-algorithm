function searchFiveStepA(maxStates=120000,minWidth=0){
 const E=[[[4,1]],[[9,1],[14,2]],[[14,3]],[[4,0],[9,3]]];
 const advance=(stage,a,len,out)=>stage<2?(out===7?[[stage+1,0,0]]:[]):E[a].filter(e=>e[0]===out).map(e=>[2,e[1],Math.min(3,len+1)]);
 const start={pre:[0,1,1],pairs:Array.from({length:4},()=>[0,0]),low:0,high:1,delay:1,stage:0,a:0,len:0,index:0,residue:0,parity:0,depth:0};
 const depthCap=Math.ceil(minWidth/2);const key=s=>[...s.pre,...s.pairs.flat(),s.low,s.high,s.delay,s.stage,s.a,s.len,s.index,s.residue,s.parity,s.depth].join(",");
 const queue=[start],seen=new Set([key(start)]),parents=new Map();let found=null,examined=0;
 for(let i=0;i<queue.length;i++){
  const s=queue[i],sk=key(s);examined++;
  if(s.pre[0]===s.pre[1]&&s.depth>=depthCap){
   let x=2*s.pre[2],ok=true;const centres=[x];
   for(const[lo,hi]of s.pairs){if(Math.floor((x+lo)/10)!==hi){ok=false;break;}x=2*((x+lo)%10);centres.push(x);}
   if(ok&&Math.floor((x+s.low)/10)===s.high&&(s.residue+(s.parity?10:1)*(x/2))%99===88){
    const out=(x+s.low)%10+s.delay;for(const[stage,a,len]of advance(s.stage,s.a,s.len,out))if(stage===2&&len>=3&&(a===0||a===2)){found={terminal:sk,centres,out};break;}
   }
  }
  if(found)break;
  for(let q=0;q<=18;q++){if(s.index===0&&q===0)continue;
   for(let preH=0;preH<=1;preH++){const[preL,preHigh,preDelay]=s.pre;if(Math.floor((q+preH)/10)!==preHigh)continue;const p0=(q+preL)%10+preDelay;if(s.index<3&&p0!==[1,0,12][s.index])continue;
    const nextPre=[Math.floor((q+preL)/10),preH,(q+preH)%10];let partial=[{x:p0,pairs:[],values:[q,p0]}];
    for(let j=0;j<4;j++){const next=[];for(const p of partial)for(let b=0;b<=1;b++){const[lo,hi]=s.pairs[j];if(Math.floor((p.x+b)/10)!==hi)continue;const l=Math.floor((p.x+lo)/10),y=2*p.x+lo+b-10*(l+hi);if(y<0||y>18)throw Error("range");next.push({x:y,pairs:[...p.pairs,[l,b]],values:[...p.values,y]});}partial=next;}
    for(const p of partial){if(s.index<3&&p.x!==[16,9,13][s.index])continue;for(let b=0;b<=1;b++){if(Math.floor((p.x+b)/10)!==s.high)continue;const out=(p.x+s.low)%10+s.delay;for(const[stage,a,len]of advance(s.stage,s.a,s.len,out)){const t={pre:nextPre,pairs:p.pairs,low:Math.floor((p.x+s.low)/10),high:b,delay:(p.x+b)%10,stage,a,len,index:Math.min(3,s.index+1),residue:(s.residue+(s.parity?10:1)*p.x)%99,parity:1-s.parity,depth:Math.min(depthCap,s.depth+1)},tk=key(t);if(!seen.has(tk)){seen.add(tk);parents.set(tk,{prev:sk,q,values:p.values,out});queue.push(t);if(queue.length>maxStates)return{status:"BOUND_REACHED",states:queue.length,examined};}}}}
   }
  }
 }
 if(found){const steps=[];let k=found.terminal;while(parents.has(k)){const p=parents.get(k);steps.push({...p,state:k});k=p.prev;}steps.reverse();found.steps=steps;
 const half0=steps.map(s=>s.values[0]);found.words=[[...half0,...[...half0].reverse()],...Array.from({length:5},(_,j)=>{const half=steps.map(p=>p.values[j+1]);return[...half,found.centres[j],...[...half].reverse()];})];const th=[...steps.map(s=>s.out),found.out];found.target=[...th,...[...th].reverse()];}
 return{status:found?"WITNESS":"EXHAUSTED",states:queue.length,examined,found,vertices:queue.map(key)};
}

if(typeof require!=='undefined'&&require.main===module) console.log(JSON.stringify(searchFiveStepA(),null,2));
