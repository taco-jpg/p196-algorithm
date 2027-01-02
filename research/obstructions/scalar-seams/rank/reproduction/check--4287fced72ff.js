/* Exact minimal scalar seam rank graph, and conditional all-b cycle.
   No whole-row mask/head realization is claimed by the scalar cycle. */
function assert(x,msg){if(!x)throw Error(msg||"assert")}
const rev=(n,d)=>+String(n).padStart(d,"0").split("").reverse().join("");
const phi=(A,d)=>Math.abs(A+rev(A-1,d)-10**d);
function heads(h,g){
  if(g===0)return h<9?[2*h,2*h+1]:h===9?[18]:[];
  return h<9?[]:h===9?[10]:[h-9];
}
for(let h=1;h<=18;h++)for(let g of [0,1]){
  let actual=[];
  for(let b of [0,1])if(Math.floor((h+b)/10)===g){
    let q=h%10+(g===0?(h+b)%10:1);if(!actual.includes(q))actual.push(q);
  }
  assert(JSON.stringify(actual)===JSON.stringify(heads(h,g)),"original outer carry");
}
const roots=[];
for(let A of [11,33,55,77,99])for(let d of [2,3])for(let h=1;h<=18;h++)roots.push([A,d,h]);
const key=x=>x.join(",");
function next(s){
  let [A,d,h]=s,V=phi(A,d);if(!V)return[];
  let e=0;while(V%10===0){V/=10;e++}
  assert(V%11===0,"11 divisibility");
  let out=[];
  for(let g of [0,1]){
    let dd=d+g-2*e;
    if(dd<2||dd>4||V>10**dd)continue;
    for(let hh of heads(h,g))out.push({to:[V,dd,hh],g,e});
  }
  return out;
}
const states=new Map(),edges=new Map(),todo=[];
for(let s of roots){states.set(key(s),s);todo.push(key(s))}
for(let i=0;i<todo.length;i++){
  let a=todo[i],es=next(states.get(a));
  edges.set(a,es.map(e=>({...e,to:key(e.to)})));
  for(let e of es){let k=key(e.to);if(!states.has(k)){states.set(k,e.to);todo.push(k)}}
}
let rank=new Map(),active=new Set();
function r(a){
  if(rank.has(a))return rank.get(a);
  assert(!active.has(a),"cycle");active.add(a);
  let n=Math.max(0,...edges.get(a).map(e=>1+r(e.to)));
  active.delete(a);rank.set(a,n);return n;
}
let max=Math.max(...todo.map(r)),E=[...edges.values()].reduce((n,e)=>n+e.length,0);
let gains=[...edges].flatMap(([a,es])=>es.filter(e=>e.e>0).map(e=>[a,e.to,e.g,e.e]));
let front=roots,counts=[front.length];
for(let i=0;i<13;i++){front=front.flatMap(s=>next(s).map(e=>e.to));counts.push(front.length)}
assert(JSON.stringify(counts)===JSON.stringify([180,243,386,533,684,821,881,811,665,423,224,82,21,0]));
assert(states.size===904&&E===1025&&gains.length===3&&max===12);
assert(todo.filter(x=>edges.get(x).length===0).length===276);
const cycle=[[5885,4,1,1],[77,3,0,0],[253,3,0,0],[495,3,0,0],[11,3,1,0],[979,4,0,0],[231,4,0,0],[9449,4,0,0],[7898,4,0,0]];
let literal=0;
for(let b0=0;b0<=40;b0++){
  let b=b0,k=2*b+4;
  for(let i=0;i<cycle.length;i++){
    let [A,d,g,e]=cycle[i],[AA,dd]=cycle[(i+1)%cycle.length];
    assert(k===2*b+d&&phi(A,d)===AA*10**e&&dd===d+g-2*e);
    let W=BigInt(A)*10n**BigInt(b),Q=10n**BigInt(k),X=(W-1n).toString().padStart(k,"0");
    assert(W>0n&&W<Q&&W%11n===0n);
    assert([...X].every((c,j)=>j+5>=k||+c<=+X[j+5]),"profile monotonicity");
    let R=BigInt([...X].reverse().join("")),Z=W+R-Q;if(Z<0n)Z=-Z;
    assert(Z===BigInt(AA)*10n**BigInt(b+e),"literal padded scalar");
    b+=e;k+=g;literal++;
  }
  assert(b===b0+1&&k===2*b0+6);
}
console.log(JSON.stringify({V:states.size,E,sinks:276,max,gains,counts,literal,conditionalCycle:cycle}));
