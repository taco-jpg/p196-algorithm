// Exact folded-reader for palindromic multipliers of a palindromic payload.
// All finite words and true terminal centers. No claim about all decimal seeds.
// Physical ports 20*l+10*h+delay; actual G consumes the true terminal extra.
// Source multiplier P=b (single), or 11*b (double), b=3,9 or1.
// NFA raw carry-bound C=b or2b; multiplier overflow tracked by pending high digit.

function pm(p,w){let v=p>>2,l=p>>1&1,h=p&1,z=v+w,out=[];for(let k=0;k<2;k++){let y=z+k;if((y>=10)!==!!h)continue;let x=z+l;out.push([4*w+2*(x>=10)+k,x%10+y%10])}return out}
function pc(p){let v=p>>2,l=p>>1&1,h=p&1,z=2*v+l;return (z>=10)===!!h?2*(z%10):-1}
function pe(p){return (p>>1&1)===(p&1)}
function op(p,q,g){let l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10,out=[];for(let k=0;k<2;k++){let y=q+k;if((y>=10)!==!!h)continue;let x=q+l;out.push([20*(x>=10)+10*k+(g?y%10:0),x%10+(g?d:y%10)])}return out}
function enc(a,b,p){return (a*40+b)*40+p}
function dec(k){return [Math.floor(k/1600),Math.floor(k/40)%40,k%40]}
function edges(k,g,head=false){let [a,b,p]=dec(k),out=[];for(let x=head?1:0;x<=9;x++)for(let [a2,qa]of pm(a,x)){if(head&&qa===0)continue;for(let [p2,qb]of op(p,qa,g))for(let y=head?1:0;y<=9;y++)for(let [b2,r]of pm(b,y))if(r===qb)out.push([enc(a2,b2,p2),x,y,qa,qb]);}return out}
function terminal(k,g,odd){let [a,b,p]=dec(k),l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10;if(odd){let c=pc(a);if(c<0||Math.floor((c+l)/10)!==h)return false;let v=(c+l)%10;if(!g)return pc(b)===2*v;for(let y=0;y<10;y++)for(let [b2,r]of pm(b,y))if(r===d+v&&pe(b2))return true;return false;}if(!pe(a)||l!==h)return false;return g?pc(b)===2*d:pe(b)}
function graph(g){let root=enc(0,0,g?11:0),first=edges(root,g,true);let V=new Set(first.map(z=>z[0])),Q=[...V],E=new Map(),rev=new Map();for(let i=0;i<Q.length;i++){let k=Q[i],es=edges(k,g);E.set(k,es);for(let [j]of es){if(!V.has(j)){V.add(j);Q.push(j)}if(!rev.has(j))rev.set(j,[]);rev.get(j).push(k)}}let live=new Set(Q.filter(k=>terminal(k,g,false)||terminal(k,g,true))),P=[...live];for(let i=0;i<P.length;i++)for(let j of rev.get(P[i])||[])if(!live.has(j)){live.add(j);P.push(j)}return{g,first:first.filter(z=>live.has(z[0])),E,Q,live}}

function buildRep(Ps,cap=100000){
let types=[];for(let [double,b]of Ps)for(let e of [0,1])types.push({double,b,e,C:double?2*b:b});
let N=[],ids=new Map(),Q=[],E=[],mask=[];
function id(t,v,l,h,d,head=false,end=false){let key=[t,v,l,h,d,+head,+end].join(",");if(!ids.has(key)){ids.set(key,N.length);N.push({t,v,l,h,d,head,end});Q.push(ids.get(key))}return ids.get(key)}
let roots=[];for(let t=0;t<types.length;t++){let P=types[t];if(P.e){for(let h=1;h<P.C&&h<=9;h++)roots.push(id(t,0,0,h,h,true))}else roots.push(id(t,0,0,0,0,true))}
for(let i=0;i<Q.length;i++){
let k=Q[i],s=N[k],P=types[s.t],es=Array.from({length:19},()=>[]),m=0;let v=s.v,l=s.l,h=s.h,d=s.d;
if(s.end){mask[k]=1<<10;E[k]=es;continue}
if(!s.head){if(P.e){if(l===h)m|=1<<d;
 if(P.double){let a=2*P.b*v+l;if(Math.floor(a/10)===h)es[a%10+d].push(id(s.t,0,0,0,0,false,true))}
 else for(let x=0;x<=9;x++){let a=P.b*x+l;if(Math.floor(a/10)===h)es[a%10+d].push(id(s.t,0,0,0,0,false,true))}
}else{
 if(l===h)m|=1<<10;
 if(P.double){let a=2*P.b*v+l;if(Math.floor(a/10)===h)m|=1<<(a%10)}
 else for(let x=0;x<=9;x++){let a=P.b*x+l;if(Math.floor(a/10)===h)m|=1<<(a%10)}
}}
for(let x=s.head?1:0;x<=9;x++){let z=P.b*(x+(P.double?v:0));for(let h2=0;h2<P.C;h2++){let y=z+h2;if(Math.floor(y/10)!==h)continue;let a=z+l,lo=a%10,hi=y%10,q=lo+(P.e?d:hi);if(s.head&&q===0)continue;let k2=id(s.t,P.double?x:0,Math.floor(a/10),h2,P.e?hi:0);es[q].push(k2)}}
E[k]=es;mask[k]=m;
}
let S=[],keys=new Map(),DT=[],DM=[];function sub(a){let z=[...new Set(a)].sort((a,b)=>a-b),k=z.join(",");if(!keys.has(k)){keys.set(k,S.length);S.push(z)}return keys.get(k)}
sub(roots);for(let i=0;i<S.length;i++){if(S.length>cap)return{cap:S.length,N:N.length};let A=S[i],m=0;for(let k of A)m|=mask[k];DM.push(m);DT.push(Array.from({length:19},(_,x)=>sub(A.flatMap(k=>E[k][x]))))}
return {D:minMask({s:0,tr:DT,a:DM}),raw:S.length,N:N.length,roots,types,E,mask,Ndata:N}
}
function minMask(D){let n=D.a.length,M=new Map(),cl=D.a.map(a=>{if(!M.has(a))M.set(a,M.size);return M.get(a)}),nc=M.size;for(;;){let m=new Map(),z=Array(n);for(let i=0;i<n;i++){let k=cl[i]+","+D.tr[i].map(j=>cl[j]).join(",");if(!m.has(k))m.set(k,m.size);z[i]=m.get(k)}cl=z;if(m.size===nc)break;nc=m.size}let rep=[];for(let i=0;i<n;i++)rep[cl[i]]=i;let A=[cl[D.s]],ids=new Map([[A[0],0]]),tr=[],a=[];for(let i=0;i<A.length;i++){let v=rep[A[i]];a.push(D.a[v]);tr.push(D.tr[v].map(j=>{let k=cl[j];if(!ids.has(k)){ids.set(k,A.length);A.push(k)}return ids.get(k)}))}return{s:0,tr,a}}

function liveD(D){let n=D.a.length,R=Array.from({length:n},()=>[]),L=new Set,Q=[];for(let i=0;i<n;i++){if(D.a[i]){L.add(i);Q.push(i)}for(let j of D.tr[i])R[j].push(i)}for(let i=0;i<Q.length;i++)for(let j of R[Q[i]])if(!L.has(j)){L.add(j);Q.push(j)}return L}
function preRep(S,D,cap=100000){
let L=liveD(D),A=liveD(S),Q=[],ids=new Map(),tr=[],ma=[],N=D.a.length;
function pk(g,p,f,d){return (((g*40+p)*2+f)*N+d)}
function un(k){let d=k%N,z=Math.floor(k/N),f=z%2;z=Math.floor(z/2);return[Math.floor(z/40),z%40,f,d]}
function add(s,p,head=false){let x=[...new Set(p)].sort((a,b)=>a-b),k=s+":"+(head?"H":x.join(","));if(!ids.has(k)){ids.set(k,Q.length);Q.push({s,x,head})}return ids.get(k)}
add(S.s,[],true);let dead=add(-1,[]);
for(let i=0;i<Q.length;i++){
if(Q.length>cap)return{cap:Q.length};let z=Q[i],m=0,row=[];
if(z.s<0){ma.push(0);tr.push(Array(19).fill(dead));continue}
if(!z.head)for(let k of z.x){let[g,p,f,d]=un(k),l=Math.floor(p/20),h=Math.floor(p/10)%2,delay=p%10;for(let c=0;c<=10;c++)if((S.a[z.s]>>c)&1){if(c===10){if(l!==h||!f)continue;let c2=g?delay:10;if((D.a[d]>>c2)&1)m|=1<<c}else{let v=2*c+l;if(Math.floor(v/10)!==h)continue;let f2=f||(g?c!==0:c>=5);if(!f2)continue;if(g){let j=D.tr[d][delay+v%10];if((D.a[j]>>10)&1)m|=1<<c}else if((D.a[d]>>(v%10))&1)m|=1<<c}}}
ma.push(m);
for(let q=0;q<=18;q++){let s2=S.tr[z.s][q];if(!A.has(s2)||z.head&&q===0){row.push(dead);continue}let P=[];if(z.head){for(let g of [0,1])for(let[p2,y]of op(g?11:0,q,g)){let d=D.tr[D.s][y];if(L.has(d))P.push(pk(g,p2,g?q!==11:q>9,d))}}
else for(let k of z.x){let[g,p,f,d]=un(k);for(let[p2,y]of op(p,q,g)){let j=D.tr[d][y];if(L.has(j))P.push(pk(g,p2,f||(g?q!==0&&q!==11:q>9),j))}}
row.push(P.length?add(s2,P):dead)}tr.push(row)
}
return{D:minMask({s:0,tr,a:ma}),raw:Q.length,max:Math.max(...Q.map(z=>z.x.length))}
}
function witness(D){let Q=[D.s],P=new Map([[D.s,[]]]);for(let i=0;i<Q.length;i++){let k=Q[i];if(D.a[k])return{q:P.get(k),c:Array.from({length:11},(_,c)=>c).filter(c=>D.a[k]>>c&1)};for(let x=0;x<19;x++){let j=D.tr[k][x];if(!P.has(j)){P.set(j,P.get(k).concat(x));Q.push(j)}}}return null}

const S=buildRep([[0,3],[0,9],[1,9]],100000).D;
if(S.a.length!==30999)throw Error("initial reader");
let D=S,expected=[14688,59665,86,1],raw=[20352,69403,163,134];
for(let i=0;i<4;i++){
  const z=preRep(S,D,100000);if(!z.D||z.D.a.length!==expected[i]||z.raw!==raw[i])throw Error("layer "+i);
  D=z.D;console.log(i+1,z.raw,D.a.length,witness(D));
}
if(witness(D)!==null)throw Error("nonempty horizon-four");
console.log("PASS: no all-time folded orbit within union of 3,9,99 pal-payload representatives");
