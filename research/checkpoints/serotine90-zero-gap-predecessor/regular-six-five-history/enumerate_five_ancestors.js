function nextPair(a) {
  let c=0; const digits=[];
  for(const x of a){digits.push((x+c)%10);c=Math.floor((x+c)/10);}
  if(c)digits.push(c);
  return {carry:c,word:digits.map((x,i)=>x+digits[digits.length-1-i])};
}
function family(j,mask){
  const bits=Array.from({length:5},(_,i)=>(mask>>i)&1);
  const left=[18,0,...Array(j-2).fill(9),14,3+9*bits[0],4+9*bits[1],1+9*bits[2],8+9*bits[3],5+9*bits[4],6];
  return [...left,...left.slice(0,-1).reverse()];
}
function nongrowthPreimages(target,cap=100000){
  const L=target.length,k=(L-1)/2;
  if(L%2!==1||target.some((x,i)=>x!==target[L-1-i]))throw Error("odd symmetric target required");
  let paths=[{l:0,h:0,half:[]}];
  for(let i=0;i<=k;i++){
    const next=[];
    for(const p of paths)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
      const u=Math.floor((x+p.l)/10);
      if(i===0&&x===0)continue;
      if(Math.floor((x+z)/10)!==p.h||(x+p.l)%10+(x+z)%10!==target[i])continue;
      if(i===k&&(x%2!==0||z!==p.l||u!==p.h))continue;
      next.push({l:u,h:z,half:[...p.half,x]});
      if(next.length>cap)throw Error("explicit enumeration cap");
    }
    paths=next;
  }
  return paths.map(p=>{const a=[...p.half,...p.half.slice(0,-1).reverse()],r=nextPair(a);
    if(r.carry!==0||JSON.stringify(r.word)!==JSON.stringify(target))throw Error("direct forward mismatch");
    return a;});
}
function fourAncestors(j,mask,cap=100000){
  const p=family(j,mask);let layer=[{word:p,chain:[p]}];const counts=[];
  for(let depth=1;depth<=4;depth++){
    const next=[];
    for(const node of layer)for(const a of nongrowthPreimages(node.word,cap)){next.push({word:a,chain:[a,...node.chain]});if(next.length>cap)throw Error("total path cap");}
    layer=next;counts.push(layer.length);if(layer.length===0)break;
  }
  return{j,mask,target:p,counts,chains:layer.map(x=>x.chain)};
}
function growthPreimagesOfOdd(target,cap=100000){
const W=target.length,L=W-1,k=L/2;
if(W%2!==1||target.some((x,i)=>x!==target[W-1-i]))throw Error("odd target");
let paths=[];
for(let x=1;x<=18;x++)for(let z=0;z<=1;z++)if(Math.floor((x+z)/10)===1&&x%10+1===target[0])paths.push({l:Math.floor(x/10),h:z,delay:(x+z)%10,half:[x]});
for(let i=1;i<k;i++){const out=[];for(const p of paths)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){const u=Math.floor((x+p.l)/10);if(Math.floor((x+z)/10)!==p.h||(x+p.l)%10+p.delay!==target[i])continue;out.push({l:u,h:z,delay:(x+z)%10,half:[...p.half,x]});if(out.length>cap)throw Error("growth cap");}paths=out;}
return paths.filter(p=>p.l===p.h&&2*p.delay===target[k]).map(p=>{const a=[...p.half,...p.half.slice().reverse()],q=nextPair(a);if(q.carry!==1||JSON.stringify(q.word)!==JSON.stringify(target))throw Error("growth forward mismatch");return a;});
}
const cases=[];let firstWitness=null;for(let j=3;j<=10;j++)for(let mask=0;mask<32;mask++){const a=fourAncestors(j,mask);let count=0;for(let k=0;k<a.chains.length;k++){const incoming=growthPreimagesOfOdd(a.chains[k][0]);count+=incoming.length;if(incoming.length&&!firstWitness)firstWitness={j,mask,chain:[incoming[0],...a.chains[k]]};}cases.push({j,mask,depth_counts:a.counts,growth_before_four_ng:count});}console.log(JSON.stringify({status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",bit_order:["A","B","D","E","F"],cases,firstWitness},null,2));
