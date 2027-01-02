// Exact local and terminal graph for StrictGFInduced autonomous padded S.
const assert=(b,m)=>{if(!b)throw Error(m)};
const id=(c,h,H,u,v)=>((((c*2+h)*10+H)*2+u)*2+v);
const unpack=s=>{let v=s%2;s>>=1;let u=s%2;s>>=1;let H=s%10;s=Math.floor(s/10);return [s>>1,s%2,H,u,v]};
const digit=x=>0<=x&&x<=9;
const rows=Array.from({length:160},()=>Array.from({length:19},()=>[]));
for(let s=0;s<160;s++){let [c,h,H,u,v]=unpack(s);
 for(let q=0;q<=18;q++)for(let hn=0;hn<2;hn++)for(let vn=0;vn<2;vn++){
 let cn=Math.floor((q+c)/10),l=q+c-10*cn,hh=q+hn-10*h;
 if(!digit(hh))continue;
 let w=l+H,un=Math.floor((w+u)/10),dl=w+u-10*un,dh=w+vn-10*v;
 if(!digit(dh))continue;
 rows[s][q].push({out:dl+dh,s:id(cn,hn,hh,un,vn)});
}}
const head=[];
for(let q=0;q<=18;q++)for(let t=0;t<2;t++)for(let hn=0;hn<2;hn++)for(let vn=0;vn<2;vn++){
 let cn=Math.floor((q+1)/10),l=q+1-10*cn,h=q+hn-10*t;
 if(!digit(h))continue;
 let w=l+7+t,u=Math.floor(w/10),dl=w-10*u,dh=l+t-3+vn;
 if(digit(dh))head.push({q,out:dl+dh,s:id(cn,hn,h,u,vn)});
}
const prefix=new Map();let nPrefix=0;
for(let a of head)for(let q=0;q<=18;q++)for(let b of rows[a.s][q]){
 let x=19*a.q+q,y=19*a.out+b.out;
 if(!prefix.has(x))prefix.set(x,[]);
 prefix.get(x).push({s:b.s,y});nPrefix++;
}
function trim(g,both=false){
 let live=new Set(g.keys()),changed=true;
 while(changed){changed=false;let incoming=new Set();
  if(both)for(let x of live)for(let y of g.get(x))if(live.has(y))incoming.add(y);
  for(let x of live)if(!g.get(x).some(y=>live.has(y))||(both&&!incoming.has(x))){live.delete(x);changed=true;}
 }return live;
}
let g=new Map([...prefix].map(([x,e])=>[x,[...new Set(e.map(z=>z.y))]]));
let recur=trim(g,true),cyc=[[5,0],[6,11],[8,17],[13,14]].map(([a,b])=>19*a+b);
assert(recur.size===4&&cyc.every(x=>recur.has(x)),"head recurrence");
let caps=cyc.map((x,i)=>[...new Set(prefix.get(x).filter(e=>e.y===cyc[(i+1)%4]).map(e=>e.s))]);
const pack=a=>a.reduce((x,y)=>160*x+y,0);
const un4=k=>{let a=[];for(let i=0;i<4;i++){a.unshift(k%160);k=Math.floor(k/160)}return a};
let seeds=[];for(let a of caps[0])for(let b of caps[1])for(let c of caps[2])for(let d of caps[3])seeds.push(pack([a,b,c,d]));
function walk(s,visit){let [a,b,c,d]=s;
 for(let q=0;q<=18;q++)for(let e0 of rows[a][q])for(let e1 of rows[b][e0.out])for(let e2 of rows[c][e1.out])for(let e3 of rows[d][e2.out])if(e3.out===q)visit(pack([e0.s,e1.s,e2.s,e3.s]));
}
let seen=new Set(seeds),todo=[...seen],edge=0,loops2=0;
for(let i=0;i<todo.length;i++){let k=todo[i],s=un4(k);
 walk(s,j=>{edge++;if(!seen.has(j)){seen.add(j);todo.push(j)}});
}
for(let k of todo){
 let s=un4(k),outs=new Set();
 walk(s,j=>outs.add(j));
 for(let j of outs)walk(un4(j),l=>{if(l===k)loops2++});
}
const even=s=>{let[c,h,H,u,v]=unpack(s),d=2*H+u-10*v;return c===h&&digit(d)?2*d:-1};
const odd=(s,q)=>{let[c,h,H,u,v]=unpack(s),o=[];if(q<0||q>18||q%2)return o;
 let d=q+c-10*h;if(!digit(d))return o;
 let w=d+H;
 for(let k=0;k<2;k++){let a=w+u-10*k,b=w+k-10*v;if(digit(a)&&digit(b))o.push(a+b)}
 return o;
};
function good2(s){let [a,b,c,d]=s,o=new Set(),a1=even(a);if(a1<0)return o;
 for(let a2 of odd(b,a1))for(let e1 of rows[b][a1])if(e1.out===a2)
 for(let e2 of rows[c][a2]){
 let b3=even(e2.s);if(b3<0)continue;
 for(let e3 of rows[d][e2.out])for(let b0 of odd(e3.s,b3))
 for(let e0 of rows[a][e3.out])if(e0.out===a1)
 for(let z0 of rows[e0.s][b0])for(let z1 of rows[e1.s][z0.out])
 for(let z2 of rows[e2.s][z1.out])if(z2.out===b3)
 for(let z3 of rows[e3.s][b3])if(z3.out===b0)
 o.add(pack([z0.s,z1.s,z2.s,z3.s]));
 }return o;
}
let res=[];
for(let rot=0;rot<2;rot++){
 let map=new Map();
 const rotate=k=>{let a=un4(k);return pack(a.slice(rot).concat(a.slice(0,rot)))};
 for(let k of todo){let j=rotate(k),o=[...good2(un4(j))];if(o.length)map.set(j,o)}
 res.push({rotation:rot,sources:map.size,edges:[...map.values()].reduce((n,a)=>n+a.length,0),live:trim(map).size});
}
let uniform=[id(0,0,6,1,1),id(1,1,3,0,0),id(1,1,9,1,1)].map(s=>seen.has(pack([s,s,s,s])));
let result={headEdges:nPrefix,headSources:g.size,headVertices:new Set([...g.keys(),...[...g.values()].flat()]).size,headLive:trim(g).size,headRecur:[...recur],caps:caps.map(a=>a.map(unpack)),sync:seen.size,edge,loops2,uniform,good2:res};
assert(nPrefix===1160&&seen.size===234300&&loops2===0&&uniform.every(x=>!x)&&res.every(x=>x.live===0),"graph counts");
console.log(JSON.stringify(result));
const ten=n=>10n**BigInt(n);
const rev=(x,L)=>BigInt(x.toString().padStart(L,"0").split("").reverse().join(""));
const f=x=>x+rev(x,x.toString().length);
const pal=x=>x===rev(x,x.toString().length);
const folded=(x,L)=>{let d=x.toString().padStart(L,"0").split("").map(Number);return d.slice(0,Math.ceil(L/2)).map((a,i)=>a+d[L-1-i])};
let rng=7102961,valid=0,checked=0;
for(let L=2;L<=26;L++)for(let j=0;j<250;j++){
 let S=0n;for(let i=0;i<L;i++){rng=(Math.imul(rng,1664525)+1013904223)>>>0;S=10n*S+BigInt(rng%10);}
 let X=ten(L),w=S+rev(S,L)+1n,t=w>=X?1n:0n,V=w-t*X;
 let T=(t-3n)*X+V+10n*rev(V,L)+7n+t;
 if(T<0n)continue;
 assert(T<10n*X,"S bound");
 let K=7n*X+w,n=8n*100n*X+10n*K;
 let N=9n*100n*X+10n*T+8n;
 assert(f(n)===N,"actual shell F from induced seed");
 assert(!pal(n)&&!pal(N),"safe source");
 let q=folded(S,L),p=folded(T,L+1);
 let reach=new Set(head.filter(e=>e.q===q[0]&&e.out===p[0]).map(e=>e.s));
 for(let i=1;i<Math.floor(L/2);i++){reach=new Set([...reach].flatMap(s=>rows[s][q[i]].filter(e=>e.out===p[i]).map(e=>e.s)));checked++;}
 assert([...reach].some(s=>L%2===0?even(s)===p.at(-1):odd(s,q.at(-1)).includes(p.at(-1))),"actual carry terminal");
 valid++;
}
console.log(JSON.stringify({literalValid:valid,ordinaryColumns:checked}));