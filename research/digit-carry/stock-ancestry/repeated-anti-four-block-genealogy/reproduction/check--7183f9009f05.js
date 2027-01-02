function op(p,q,g){let l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10,out=[];for(let k=0;k<2;k++){let y=q+k;if((y>=10)!==!!h)continue;let x=q+l;out.push([20*(x>=10)+10*k+(g?y%10:0),x%10+(g?d:y%10)])}return out}
function minMask(D){let n=D.a.length,M=new Map(),cl=D.a.map(a=>{if(!M.has(a))M.set(a,M.size);return M.get(a)}),nc=M.size;for(;;){let m=new Map(),z=Array(n);for(let i=0;i<n;i++){let k=cl[i]+","+D.tr[i].map(j=>cl[j]).join(",");if(!m.has(k))m.set(k,m.size);z[i]=m.get(k)}cl=z;if(m.size===nc)break;nc=m.size}let rep=[];for(let i=0;i<n;i++)rep[cl[i]]=i;let A=[cl[D.s]],ids=new Map([[A[0],0]]),tr=[],a=[];for(let i=0;i<A.length;i++){let v=rep[A[i]];a.push(D.a[v]);tr.push(D.tr[v].map(j=>{let k=cl[j];if(!ids.has(k)){ids.set(k,A.length);A.push(k)}return ids.get(k)}))}return{s:0,tr,a}}

function liveMaskD(D){let R=Array.from({length:D.a.length},()=>[]),L=new Set,Q=[];for(let i=0;i<D.a.length;i++){if(D.a[i]){L.add(i);Q.push(i)}for(let j of D.tr[i])R[j].push(i)}for(let i=0;i<Q.length;i++)for(let j of R[Q[i]])if(!L.has(j)){L.add(j);Q.push(j)}return L}
function terminalInv(S,c,G,D,d,m){let extra=null,center=c,full=(1<<G.length)-1;let Z=[{extra,center,m,d}];for(let t=0;t<G.length;t++){let N=[],p=S[t],g=G[t],l=Math.floor(p/20),h=Math.floor(p/10)%2,delay=p%10;for(let z of Z){let{center:c,extra, m,d}=z;if(extra===null){if(c===null){if(!g||l!==h)continue;N.push({center:2*delay,extra:null,m,d})}else{let x=c+l;if(Math.floor(x/10)!==h)continue;let m2=m|(g?c!==0?1<<t:0:c>9?1<<t:0);if(g)N.push({center:null,extra:delay+x%10,m:m2,d});else N.push({center:2*(x%10),extra:null,m:m2,d})}}
else{if(g)throw Error("multiple growth");let m2=m|(extra>9?1<<t:0),h2=Math.floor((extra+l)/10);for(let[p2,y]of op(p,extra,0))if(Math.floor(p2/10)%2===h2)N.push({center:null,extra:y,m:m2,d})}}
Z=N}return Z.some(z=>z.m===full&&(z.extra===null?((D.a[z.d]>>(z.center===null?10:z.center/2))&1):((D.a[D.tr[z.d][z.extra]]>>10)&1)))
}
function growthPre(D,rs=[0,1,2,3,4],cap=100000,sourceParity=null){
let L=liveMaskD(D),B=[],ids=new Map,E=[],A=[],roots=[],memo=new Map;
function v(r,S,d,m,head=false){let k=r+";"+S.join(",")+";"+[d,m,+head].join(",");if(!ids.has(k)){ids.set(k,B.length);B.push({r,S,d,m,head})}return ids.get(k)}
for(let r of rs)roots.push(v(r,[11,...Array(r).fill(0)],D.s,0,true));
function macro(S,x,r){let k=r+";"+S.join(",")+";"+x;if(!memo.has(k)){let A=[[x,[],0]];for(let t=0;t<=r;t++){let N=[],g=t===0;for(let[q,T,m]of A){let m2=m|(g?q!==0&&q!==11?1<<t:0:q>9?1<<t:0);for(let[p,y]of op(S[t],q,g))N.push([y,T.concat(p),m2])}A=N}memo.set(k,A)}return memo.get(k)}
for(let i=0;i<B.length;i++){if(B.length>cap)return{nfaCap:B.length,processed:i};let z=B[i],G=[1,...Array(z.r).fill(0)],m=0;
if(!z.head)for(let c=0;c<=10;c++)if((sourceParity===null||sourceParity===(c===10?0:1))&&terminalInv(z.S,c===10?null:2*c,G,D,z.d,z.m))m|=1<<c;
A.push(m);let es=Array.from({length:19},()=>[]);
for(let x=z.head?1:0;x<=18;x++)for(let[y,S,flag]of macro(z.S,x,z.r)){let d=D.tr[z.d][y];if(!L.has(d))continue;es[x].push(v(z.r,S,d,z.m|flag))}
E.push(es.map(a=>[...new Set(a)]))}
let R=Array.from({length:B.length},()=>[]),live=new Set,Q=[];for(let i=0;i<B.length;i++){if(A[i]){live.add(i);Q.push(i)}for(let es of E[i])for(let j of es)R[j].push(i)}for(let i=0;i<Q.length;i++)for(let j of R[Q[i]])if(!live.has(j)){live.add(j);Q.push(j)}
let V=[],ii=new Map,DT=[],DA=[];function sub(xs){let a=[...new Set(xs.filter(x=>live.has(x)))].sort((a,b)=>a-b),k=a.join(",");if(!ii.has(k)){ii.set(k,V.length);V.push(a)}return ii.get(k)}
sub(roots);for(let i=0;i<V.length;i++){if(V.length>cap)return{nfa:B.length,live:live.size,dfaCap:V.length};let m=0;for(let k of V[i])m|=A[k];DA.push(m);DT.push(Array.from({length:19},(_,x)=>sub(V[i].flatMap(k=>E[k][x]))))}
return{D:minMask({s:0,tr:DT,a:DA}),nfa:B.length,live:live.size,dfa:V.length,max:Math.max(...V.map(a=>a.length))}
}

function physical(q,c){let raw=q.concat(c===null?[]:[c],q.slice().reverse()),L=raw.length,C=[0],low=[];for(let i=0;i<L;i++){let z=raw[L-1-i]+C[i];low.push(z%10);C.push(Math.floor(z/10))}let g=C[L],d=low.slice().reverse();if(g)d.unshift(g);let q2=[];for(let i=0;i<d.length>>1;i++)q2.push(d[i]+d[d.length-1-i]);let P=[];for(let i=0;i<=q.length;i++)P.push(20*C[i]+10*C[L-i]+(g?(i===0?1:low[L-i]):0));return{q:q2,c:d.length%2?2*d[d.length>>1]:null,g,P,d}}

function assert(x,msg){if(!x)throw Error(msg)}
function equiv(a,b){let Q=[[a.s,b.s]],seen=new Set([Q[0].join(",")]);for(let i=0;i<Q.length;i++){let[x,y]=Q[i];if(a.a[x]!==b.a[y])return false;for(let d=0;d<19;d++){let w=[a.tr[x][d],b.tr[y][d]],k=w.join(",");if(!seen.has(k)){seen.add(k);Q.push(w)}}}return true}
const p=[10,8,8,10],A0={s:0,tr:Array.from({length:5},(_,i)=>Array.from({length:19},(_,x)=>i<4&&x===p[i]?(i+1)%4:4)),a:[1024,0,1024,0,0]};
function Xpair(){let E=[[[2,18]],[],[[3,18],[4,18]],[[5,0]],[[7,9]],[[8,0],[9,0]],[],[[10,9]],[[11,9]],[[2,18]],[[2,18]],[[12,9]],[[5,0]]],A=new Set([2,5,7,11]),Q=[],I=new Map,tr=[],a=[];function v(S){S=[...new Set(S)].sort((a,b)=>a-b);let k=S.join(",");if(!I.has(k)){I.set(k,Q.length);Q.push(S)}return I.get(k)}v([0]);for(let i=0;i<Q.length;i++){a.push(Q[i].some(j=>A.has(j))?1024:0);tr.push(Array.from({length:19},(_,x)=>v(Q[i].flatMap(j=>E[j].filter(z=>z[1]===x).map(z=>z[0])))))}return minMask({s:0,tr,a})}
function accept(D,q,c){let s=D.s;for(let x of q)s=D.tr[s][x];return !!(D.a[s]&(1<<(c===null?10:c/2)))}
const growthPreAny=(function growthPreAny(D,rs=[0,1,2,3,4],cap=100000,sourceParity=null){
let L=liveMaskD(D),B=[],ids=new Map,E=[],A=[],roots=[],memo=new Map;
function v(r,S,d,m,head=false){let k=r+";"+S.join(",")+";"+[d,m,+head].join(",");if(!ids.has(k)){ids.set(k,B.length);B.push({r,S,d,m,head})}return ids.get(k)}
for(let r of rs)roots.push(v(r,[11,...Array(r).fill(0)],D.s,0,true));
function macro(S,x,r){let k=r+";"+S.join(",")+";"+x;if(!memo.has(k)){let A=[[x,[],0]];for(let t=0;t<=r;t++){let N=[],g=t===0;for(let[q,T,m]of A){let m2=m|(g?q!==0&&q!==11?1<<t:0:q>9?1<<t:0);for(let[p,y]of op(S[t],q,g))N.push([y,T.concat(p),m2])}A=N}memo.set(k,A)}return memo.get(k)}
for(let i=0;i<B.length;i++){if(B.length>cap)return{nfaCap:B.length,processed:i};let z=B[i],G=[1,...Array(z.r).fill(0)],m=0;
if(!z.head)for(let c=0;c<=10;c++)if((sourceParity===null||sourceParity===(c===10?0:1))&&terminalAny(z.S,c===10?null:2*c,G,D,z.d,z.m))m|=1<<c;
A.push(m);let es=Array.from({length:19},()=>[]);
for(let x=z.head?1:0;x<=18;x++)for(let[y,S,flag]of macro(z.S,x,z.r)){let d=D.tr[z.d][y];if(!L.has(d))continue;es[x].push(v(z.r,S,d,z.m|flag))}
E.push(es.map(a=>[...new Set(a)]))}
let R=Array.from({length:B.length},()=>[]),live=new Set,Q=[];for(let i=0;i<B.length;i++){if(A[i]){live.add(i);Q.push(i)}for(let es of E[i])for(let j of es)R[j].push(i)}for(let i=0;i<Q.length;i++)for(let j of R[Q[i]])if(!live.has(j)){live.add(j);Q.push(j)}
let V=[],ii=new Map,DT=[],DA=[];function sub(xs){let a=[...new Set(xs.filter(x=>live.has(x)))].sort((a,b)=>a-b),k=a.join(",");if(!ii.has(k)){ii.set(k,V.length);V.push(a)}return ii.get(k)}
sub(roots);for(let i=0;i<V.length;i++){if(V.length>cap)return{nfa:B.length,live:live.size,dfaCap:V.length};let m=0;for(let k of V[i])m|=A[k];DA.push(m);DT.push(Array.from({length:19},(_,x)=>sub(V[i].flatMap(k=>E[k][x]))))}
return{D:minMask({s:0,tr:DT,a:DA}),nfa:B.length,live:live.size,dfa:V.length,max:Math.max(...V.map(a=>a.length))}
}
);
function terminalAny(S,c,G,D,d,m){let extra=null,center=c,full=(1<<G.length)-1;let Z=[{extra,center,m,d}];for(let t=0;t<G.length;t++){let N=[],p=S[t],g=G[t],l=Math.floor(p/20),h=Math.floor(p/10)%2,delay=p%10;for(let z of Z){let{center:c,extra, m,d}=z;if(extra===null){if(c===null){if(!g||l!==h)continue;N.push({center:2*delay,extra:null,m,d})}else{let x=c+l;if(Math.floor(x/10)!==h)continue;let m2=m|(g?c!==0?1<<t:0:c>9?1<<t:0);if(g)N.push({center:null,extra:delay+x%10,m:m2,d});else N.push({center:2*(x%10),extra:null,m:m2,d})}}
else{if(g)throw Error("multiple growth");let m2=m|(extra>9?1<<t:0),h2=Math.floor((extra+l)/10);for(let[p2,y]of op(p,extra,0))if(Math.floor(p2/10)%2===h2)N.push({center:null,extra:y,m:m2,d})}}
Z=N}return Z.some(z=>(z.extra===null?((D.a[z.d]>>(z.center===null?10:z.center/2))&1):((D.a[D.tr[z.d][z.extra]]>>10)&1)))
}

function all(D,par){return [0,1,2,3,4].map(r=>growthPreAny(D,[r],100000,par))}
function receipt(R){return R.map(z=>[z.D.a.length,z.nfa,z.live,z.dfa])}
let L1=all(A0,1);assert(String(L1.map(z=>z.D.a.length))==="5,1,1,1,1","layer1");
let L2=all(L1[0].D,0);assert(String(L2.map(z=>z.D.a.length))==="9,1,1,1,1","layer2");
assert(equiv(L2[0].D,Xpair()),"Xpair equivalence");
let L3=all(L2[0].D,1);assert(String(L3.map(z=>z.D.a.length))==="1,10,1,1,1","layer3");
let safe3=growthPre(L2[0].D,[1],100000,1);assert(safe3.live===0,"mandatory unsafe");
let L4=all(L3[1].D,0);assert(L4.every(z=>z.live===0),"layer4");
function val(q,c){let l=q.map(x=>Math.min(x,9)),r=q.map(x=>Math.max(0,x-9)).reverse();return BigInt(l.concat(c===null?[]:[c/2],r).join(""))}
function rev(n){return BigInt([...String(n)].reverse().join(""))}
let checks=0;
for(let s=1;s<=13;s++){let m=2*s-1,paths=[],todo=[{q:[18],H:true}];for(let i=0;i<todo.length;i++){let z=todo[i],q=z.q;if(q.length===m){paths.push(z);continue}if(q.length+2<=m)todo.push({q:q.concat(z.H?[18,0]:[0,18]),H:!z.H});if(q.length+4<=m)todo.push({q:q.concat(z.H?[18,9,9,18]:[0,9,9,0]),H:z.H})}for(let {q} of paths){assert(accept(Xpair(),q,null),"grammar");let a=physical(q,null),b=physical(a.q,a.c);assert(a.g===1&&b.g===1,"GG");assert(accept(L1[0].D,a.q,a.c)&&accept(A0,b.q,b.c),"folded relay");let n=val(q,null);for(let t=0;t<3;t++){n+=rev(n);assert(n!==rev(n),"safe output")}let U=(10n**BigInt(4*s)-1n)/101n;assert(n===110n*U,"literal target");checks++}}
console.log(JSON.stringify({layers:[receipt(L1),receipt(L2),receipt(L3),receipt(L4)],safe3:[safe3.nfa,safe3.live],literalChecks:checks,result:"PASS"}));
