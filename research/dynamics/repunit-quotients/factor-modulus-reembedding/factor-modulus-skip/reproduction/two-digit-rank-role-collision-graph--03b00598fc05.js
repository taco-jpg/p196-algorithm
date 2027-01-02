(()=>{
const p10=n=>10n**BigInt(n),rev=n=>BigInt(String(n).split('').reverse().join('')),abs=n=>n<0n?-n:n,ds=n=>String(n).length,assert=(x,m)=>{if(!x)throw Error(m)};
const frac=(n,d=1n)=>({n,d}),add=(a,b)=>frac(a.n*b.d+b.n*a.d,a.d*b.d),mul=(a,b)=>frac(a.n*b,a.d),sub=(a,b)=>add(a,mul(b,-1n));
function padReverse(z) { // represents padded block z if nonnegative, X+z if negative
 if(z>=0n)return [frac(rev(z),p10(ds(z))),0n];
 let c=-z-1n;return [sub(frac(1n),frac(rev(c),p10(ds(c)))),-1n]
}
let maxCoeff=0n, maxPalBound=0n,stops=[];
function normalize(P){
 let [A,B,C]=P;let low=C;if(low<0n)B--;let mid=B;if(mid<0n)A--;
 assert(A>0n,'nonpositive high');for(const v of P.concat([A,mid,low]))if(abs(v)>maxCoeff)maxCoeff=abs(v);
 return {E:A,mid,low,e:ds(A)}
}
function reverse(P){
 let {E,mid,low,e}=normalize(P),[al,bl]=padReverse(low),[am,bm]=padReverse(mid),L=p10(e);
 return [mul(al,L),mul(add(am,frac(bl)),L),frac(bm*L+rev(E))]
}
function nonpal(P){
 let d=reverse(P).map((x,i)=>sub(frac(P[i]),x)),idx=d.findIndex(x=>x.n!==0n);if(idx<0)return false;
 let h=d[idx];for(let i=idx+1;i<3;i++){let c=d[i];let bound=1n+(abs(c.n*h.d)+abs(h.n*c.d)-1n)/abs(h.n*c.d);if(bound>maxPalBound)maxPalBound=bound}
 return true
}
function next(P){
 let R=reverse(P),Q=R.map((x,i)=>{let z=add(frac(P[i]),x);assert(z.n%z.d===0n,'nonintegral coefficient');return z.n/z.d});return Q
}
function lit(P,X){return P[0]*X*X+P[1]*X+P[2]}
const roles=[],pcheck=24,Xcheck=p10(pcheck);
for(let a=10;a<=99;a++){
 let P=[100n*BigInt(a),-BigInt(a),0n],arr=[];
 for(let t=0;t<=3;t++){
  if(!nonpal(P)){stops.push({a,t,P:P.join(',')});break;}
  const n=lit(P,Xcheck);assert(n===n&&rev(n)!==n,'literal pal');
  arr.push({a,t,P,w:normalize(P).e});
  if(t<3){let Q=next(P);assert(lit(Q,Xcheck)===n+rev(n),'literal reverse fail');P=Q}
 }
 roles.push(...arr)
}
assert(maxCoeff< p10(12)&&maxPalBound<p10(24),'uniform p bound');
const key=P=>P.join(','),by=new Map();for(const x of roles){let k=key(x.P);if(!by.has(k))by.set(k,[]);by.get(k).push(x)}
const edges=new Map();function put(a,b,d,w){if(a===b&&d===0)return;let k=[a,b,d].join(',');if(!edges.has(k))edges.set(k,{a,b,d,w})}
for(const a of roles)for(const scale of [0,1]){
 let P=scale?[a.P[0]*100n,a.P[1]*10n,a.P[2]]:a.P;
 for(const b of by.get(key(P))||[]){ // a at rank r+scale, b at rank r
  if(a.w+2*scale!==b.w)throw Error('width equality');
  put(b.a,a.a,scale,{t:b.t,u:a.t,P:key(P)});put(a.a,b.a,-scale,{t:a.t,u:b.t,P:key(P)});
 }
}
// The independently verified exact 75 special age4 rank+1 step.
put(75,11,1,{special:'N75 F,G,F,G (known proof)'});put(11,75,-1,{special:'inverse N75 F,G,F,G'});
const E=[...edges.values()],adj=Array.from({length:100},()=>[]);for(let e of E)adj[e.a].push(e);
let seen=new Map([[11,0]]),pred=new Map(),queue=[11],cycle=null;
for(let i=0;i<queue.length;i++){let a=queue[i];for(let e of adj[a]){let z=seen.get(a)+e.d;if(!seen.has(e.b)){seen.set(e.b,z);pred.set(e.b,e);queue.push(e.b)}else if(seen.get(e.b)!==z&&!cycle)cycle={edge:e,from:seen.get(a),to:seen.get(e.b),proposed:z}}}
return{stops,roles:roles.length,edges:E.length,maxCoeff:String(maxCoeff),maxPalBound:String(maxPalBound),component:[...seen.entries()],cycle,componentEdges:E.filter(e=>seen.has(e.a)),allEdges:E.map(({w,...e})=>e)};
})()