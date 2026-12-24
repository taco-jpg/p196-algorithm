function searchFullBTwoOverflow(maxStates=100000,minMiddleHalf=2){
 const E=[[[4,1]],[[9,1],[14,2]],[[14,3]],[[4,0],[9,3]]];
 const adv=(stage,a,len,y)=>stage<2?(y===[2,17][stage]?[[stage+1,2,0]]:[]):E[a].filter(e=>e[0]===y).map(e=>[2,e[1],Math.min(minMiddleHalf,len+1)]);
 const st={pl:0,ph:1,pd:1,ol:0,oh:1,delay:1,nl:0,nh:0,stage:0,a:2,len:0,index:0};
 const key=s=>[s.pl,s.ph,s.pd,s.ol,s.oh,s.delay,s.nl,s.nh,s.stage,s.a,s.len,s.index].join(",");
 const queue=[st],seen=new Set([key(st)]),parent=new Map();let found=null,examined=0;
 for(let i=0;i<queue.length;i++){const s=queue[i],sk=key(s);examined++;
  if(s.pl===s.ph){const z=2*s.pd;if(Math.floor((z+s.ol)/10)===s.oh){const x=(z+s.ol)%10+s.delay,c=Math.floor((x+s.nl)/10);if(c<=1&&Math.floor((x+c)/10)===s.nh){const y=(x+s.nl)%10+(x+c)%10;for(const[stage,a,len]of adv(s.stage,s.a,s.len,y))if(stage===2&&len>=minMiddleHalf&&(a===0||a===2)){found={terminal:sk,z,x,y,closingCarry:c};break;}}}}
  if(found)break;
  for(let q=0;q<=18;q++){if(s.index===0&&q===0)continue;for(let pb=0;pb<=1;pb++){if(Math.floor((q+pb)/10)!==s.ph)continue;const v=(q+s.pl)%10+s.pd;if(s.index<3&&v!==[10,7,9][s.index])continue;
   for(let b=0;b<=1;b++){if(Math.floor((v+b)/10)!==s.oh)continue;const x=(v+s.ol)%10+s.delay;if(s.index<3&&x!==[1,8,17][s.index])continue;
    for(let c=0;c<=1;c++){if(Math.floor((x+c)/10)!==s.nh)continue;const nl=Math.floor((x+s.nl)/10),y=(x+s.nl)%10+(x+c)%10;
     for(const[stage,a,len]of adv(s.stage,s.a,s.len,y)){const t={pl:Math.floor((q+s.pl)/10),ph:pb,pd:(q+pb)%10,ol:Math.floor((v+s.ol)/10),oh:b,delay:(v+b)%10,nl,nh:c,stage,a,len,index:Math.min(3,s.index+1)},tk=key(t);if(!seen.has(tk)){seen.add(tk);queue.push(t);parent.set(tk,{prev:sk,q,v,x,y,pb,b,c});if(queue.length>maxStates)return{status:"BOUND_REACHED",states:queue.length,examined};}}
    }
   }
  }}
 }
 if(found){const steps=[];let k=found.terminal;while(parent.has(k)){const p=parent.get(k);steps.push({...p,state:k});k=p.prev;}steps.reverse();found.steps=steps;const h0=steps.map(p=>p.q),h1=steps.map(p=>p.v),h2=[...steps.map(p=>p.x),found.x],h3=[...steps.map(p=>p.y),found.y];found.source=[...h0,...[...h0].reverse()];found.odd=[...h1,found.z,...[...h1].reverse()];found.intermediate=[...h2,...[...h2].reverse()];found.target=[...h3,...[...h3].reverse()];found.m=found.target.length-4;}
 return{status:found?"WITNESS":"EXHAUSTED",states:queue.length,examined,found,vertices:queue.map(key)};
}

if(typeof require!=='undefined'&&require.main===module) console.log(JSON.stringify(searchFullBTwoOverflow(),null,2));
