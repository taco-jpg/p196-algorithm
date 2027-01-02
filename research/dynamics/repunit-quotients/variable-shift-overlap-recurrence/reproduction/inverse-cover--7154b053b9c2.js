
const G=[0,1,0,1],L=[0,1,1,0],H=[1,0,0,1],K=[0,2,0,0],p0=G.map(g=>10*g+g);
function pk(l,h,d){return 20*l+10*h+d}function un(p){return [Math.floor(p/20),Math.floor(p/10)%2,p%10]}
function local(port,s0){let next=Array(4),Q=[],states=[];function go(t,s){if(t===4){Q.push({p:[...next],s:s0,y:s,states:[...states]});return}states[t]=s;let[l,h,d]=un(port[t]),ll=Math.floor((s+l)/10),a=(s+l)%10;for(let c=0;c<=1;c++)if(Math.floor((s+c)/10)===h){let b=(s+c)%10;next[t]=pk(ll,c,G[t]?b:0);go(t+1,G[t]?d+a:a+b)}}go(0,s0);return Q}
function end(P){let [l0,h0,d0]=un(P[0]),[l1,h1,d1]=un(P[1]);if(l0!==1-H[0]||h0!==1-L[0]||l1!==1-H[1]||h1!==1-L[1])return null;
let q=d1+9-K[1],[l2,h2,d2]=un(P[2]),c2=1-L[2];if(Math.floor((q+c2)/10)!==h2||Math.floor((q+l2)/10)!==1-H[2])return null;
let y=(q+c2)%10+(q+l2)%10,[l3,h3,d3]=un(P[3]),c3=1-L[3];if(Math.floor((y+c3)/10)!==h3||Math.floor((y+l3)/10)!==1-H[3]||(y+c3)%10!==4)return null;
return {q,y,z:d3+(y+l3)%10}}

function graph(cap=50000){let Q=[{p:p0,f:0}],key=(p,f)=>String.fromCharCode(f,...p),I=new Map([[key(p0,0),0]]),E=[],A=[],parent=[null],nE=0;for(let i=0;i<Q.length;i++){let{p,f}=Q[i],es=[],a=end(p);A[i]=f===2&&a?.z===6?a:null;for(let s=0;s<19;s++){if(f===0&&s!==8||f===1&&s!==11)continue;for(let e of local(p,s)){if(f<2&&e.y!==s)continue;let n=Math.min(f+1,2),k=key(e.p,n);if(!I.has(k)){I.set(k,Q.length);Q.push({p:e.p,f:n});parent.push([i,s])}es.push({v:I.get(k),s,y:e.y})}}E.push(es);nE+=es.length;if(Q.length>cap)return{why:"cap",n:Q.length,i,nE}}let R=Q.map(()=>[]),Z=[],live=new Uint8Array(Q.length);E.forEach((es,u)=>es.forEach(e=>R[e.v].push(u)));A.forEach((a,i)=>{if(a){live[i]=1;Z.push(i)}});for(let u of Z)for(let v of R[u])if(!live[v]){live[v]=1;Z.push(v)}let N=Q.length,ids=new Int32Array(N).fill(-1),nodes=[];for(let i=0;i<N;i++)if(live[i]){ids[i]=nodes.length;nodes.push(i)}let arcs=nodes.map(i=>E[i].filter(e=>live[e.v]).map(e=>({...e,v:ids[e.v]}))),terms=nodes.map(i=>!!A[i]);
return{why:"complete",n:N,nE,term:A.filter(Boolean).length,live:nodes.length,liveArcs:arcs.reduce((s,x)=>s+x.length,0),start:ids[0],Q:nodes.map(i=>Q[i]),E:arcs,A:terms}}
const r=graph(),N=r.live;if(r.why!=="complete"||r.n!==13333||r.nE!==258248||r.term!==1||N!==12074||r.liveArcs!==233205)throw Error("relation");
let P=[Array.from({length:19},()=>Array.from({length:N},()=>[])),Array.from({length:19},()=>Array.from({length:N},()=>[]))];r.E.forEach((es,u)=>es.forEach(e=>{P[0][e.s][e.v].push(u);P[1][e.y][e.v].push(u)}));let T=r.A.map((x,i)=>x?i:-1).filter(x=>x>=0);
function pred(type,A,s){let Z=new Set;for(let v of A)for(let u of P[type][s][v])Z.add(u);return[...Z].sort((a,b)=>a-b)}
let D=T,I=null;for(let s of [6,13,5,0]){D=pred(0,D,s);I=I===null?(s===6?T:[]):pred(1,I,s)}let same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
if(D.length!==832||I.length!==0||!same(D,pred(0,D,0))||!same(I,pred(1,I,0)))throw Error("pump");
for(let s of [13,11,8]){D=pred(0,D,s);I=pred(1,I,s)}if(!D.includes(0)||I.includes(0)||D.length!==834)throw Error("difference");
let loops=[];for(let i=0;i<N;i++)for(let e of r.E[i])if(e.v===i&&e.s===6&&e.y===6)loops.push(i);if(loops.length!==1)throw Error("loop species");let i=loops[0],dist=new Int32Array(N).fill(-1),Q=[0];dist[0]=0;for(let u of Q)for(let e of r.E[u])if(dist[e.v]<0){dist[e.v]=dist[u]+1;Q.push(e.v)}
let Rv=Array.from({length:N},()=>[]);r.E.forEach((es,u)=>es.forEach(e=>Rv[e.v].push(u)));let B=new Int32Array(N).fill(-1),A=[i];B[i]=0;for(let u of A)for(let v of Rv[u])if(B[v]<0){B[v]=B[u]+1;A.push(v)}
let capLen=dist[i],paths=0,E=[],keys=new Map,words=[];function add(w){let k=w.join(",");if(!keys.has(k)){keys.set(k,words.length);words.push(w)}return keys.get(k)}
function dfs(u,x,y){if(u===i){if(x.length!==capLen)return;paths++;E.push([add(x),add(y)]);return}for(let e of r.E[u])if(dist[u]+1+B[e.v]===capLen)dfs(e.v,[...x,e.s],[...y,e.y])}dfs(0,[],[]);
let M=words.map(()=>[]),out=words.map(()=>0),Pr=words.map(()=>[]);for(let[u,v]of E){M[u].push(v);out[u]++;Pr[v].push(u)}let Z=[];out.forEach((n,i)=>{if(!n)Z.push(i)});for(let v of Z)for(let u of Pr[v])if(--out[u]===0)Z.push(u);if(capLen!==6||paths!==38||words.length!==61||out.some(n=>n))throw Error("shortest cap");
console.log({relation:[r.n,r.nE,N,r.liveArcs,r.term],difference:"[8,11,13]0^(n+1)[5,13,6]",pump:[832,0,834,0],scalar6Shortest:[capLen,paths,words.length,0]});