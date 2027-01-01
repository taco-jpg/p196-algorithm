// Exact finite internal controller and scoped stationary/robust obstructions.
function core(){
function rev(n,w){return Number([...String(n).padStart(w,"0")].reverse().join("")||"0")}
function build(){let Q=[],id=new Map,E=[];function key(p,U,W){return p+":"+U+":"+W}for(let p=0;p<2;p++)for(let U=0;U<10**(2-p);U++)for(let W=0;W<10**(1+p);W++){id.set(key(p,U,W),Q.length);Q.push({p,U,W})}
for(let {p,U,W} of Q){let B=10**(2-p),C=10**(1+p),T=U-rev(U,2-p),es=[];for(let l of T<0?[1]:T>0?[0]:[0,1]){let S=W+rev(W,1+p)+l,h=Math.floor(S/C);if(T===0&&h===l)continue;let A=T-1+h+l*B,WW=S-h*C;if(A<0||A>=B)throw Error("overlap bound");
es.push({v:id.get(key(p,A,WW)),l,h,g:0,kap:0,peel:false});let kap=A%10,UU=Math.floor(A/10),Z=WW+kap*C;
if(p===0)es.push({v:id.get(key(1,UU,Z)),l,h,g:1,kap,peel:false});else{if(UU!==0)throw Error("empty overlap");let u=Math.floor(Z/100),v=Z%10,a=9-v,M=Math.floor(Z/10)%10,NN=10*a+u;es.push({v:id.get(key(0,NN,M)),l,h,g:1,kap,peel:true,a,u})}}
E.push(es)}
let out=E.map(x=>x.length),R=Q.map(()=>[]),Z=[];E.forEach((es,u)=>es.forEach(e=>R[e.v].push(u)));out.forEach((n,i)=>{if(!n)Z.push(i)});for(let u of Z)for(let v of R[u])if(--out[v]===0)Z.push(v);let live=Q.map((_,i)=>i).filter(i=>out[i]),idx=new Int32Array(Q.length).fill(-1),lo=new Int32Array(Q.length),on=new Uint8Array(Q.length),stack=[],S=[],N=0;
function dfs(u){idx[u]=lo[u]=N++;stack.push(u);on[u]=1;for(let e of E[u])if(out[e.v]){let v=e.v;if(idx[v]===-1){dfs(v);lo[u]=Math.min(lo[u],lo[v])}else if(on[v])lo[u]=Math.min(lo[u],idx[v])}if(lo[u]===idx[u]){let C=[];while(true){let v=stack.pop();on[v]=0;C.push(v);if(v===u)break}if(C.length>1||E[u].some(e=>e.v===u))S.push(C)}}
for(let u of live)if(idx[u]===-1)dfs(u);return{Q,E,live,S}}
return build()}
function station(){
const G=[0,1,0,1],L=[0,1,1,0],H=[1,0,0,1],K=[0,2,0,0],p0=G.map(g=>10*g+g);
function pk(l,h,d){return 20*l+10*h+d}function un(p){return [Math.floor(p/20),Math.floor(p/10)%2,p%10]}
function local(port,s0){let next=Array(4),Q=[],states=[];function go(t,s){if(t===4){if(s===s0)Q.push({p:[...next],s:s0,states:[...states]});return}states[t]=s;let[l,h,d]=un(port[t]),ll=Math.floor((s+l)/10),a=(s+l)%10;for(let c=0;c<=1;c++)if(Math.floor((s+c)/10)===h){let b=(s+c)%10;next[t]=pk(ll,c,G[t]?b:0);go(t+1,G[t]?d+a:a+b)}}go(0,s0);return Q}
function end(P){let [l0,h0,d0]=un(P[0]),[l1,h1,d1]=un(P[1]);if(l0!==1-H[0]||h0!==1-L[0]||l1!==1-H[1]||h1!==1-L[1])return null;
let q=d1+9-K[1],[l2,h2,d2]=un(P[2]),c2=1-L[2];if(Math.floor((q+c2)/10)!==h2||Math.floor((q+l2)/10)!==1-H[2])return null;
let y=(q+c2)%10+(q+l2)%10,[l3,h3,d3]=un(P[3]),c3=1-L[3];if(Math.floor((y+c3)/10)!==h3||Math.floor((y+l3)/10)!==1-H[3]||(y+c3)%10!==4)return null;
return {q,y,z:d3+(y+l3)%10}}
function graph(){let Q=[{p:p0,f:0}],key=(p,f)=>String.fromCharCode(f,...p),I=new Map([[key(p0,0),0]]),E=[],A=[],parent=[null],nE=0;for(let i=0;i<Q.length;i++){let{p,f}=Q[i],es=[];A[i]=f===2?end(p):null;for(let s=0;s<19;s++){if(f===0&&s===0)continue;for(let e of local(p,s)){let n=Math.min(f+1,2),k=key(e.p,n);if(!I.has(k)){I.set(k,Q.length);Q.push({p:e.p,f:n});parent.push([i,s])}es.push({v:I.get(k),s,states:e.states})}}E.push(es);nE+=es.length}
let B=Q.map((_,i)=>A[i]?E[i].filter(e=>e.s===A[i].z&&A[e.v]):[]),out=B.map(x=>x.length),R=Q.map(()=>[]),Z=[];B.forEach((es,u)=>es.forEach(e=>R[e.v].push(u)));out.forEach((n,i)=>{if(!n)Z.push(i)});for(let u of Z)for(let v of R[u])if(--out[v]===0)Z.push(v);let live=Q.map((_,i)=>i).filter(i=>out[i]);let witness=null;if(live.length){let i=live[0],word=[],j=i;while(parent[j]){let[k,s]=parent[j];word.push(s);j=k}word.reverse();let cyc=[],S=new Set;for(let u=i;!S.has(u);){S.add(u);let e=B[u].find(e=>out[e.v]);cyc.push({u,s:e.s,to:e.v,p:Q[u].p,terminal:A[u]});u=e.v}witness={word,start:i,cyc}}
return{n:Q.length,nE,terms:A.filter(Boolean).length,append:B.reduce((s,x)=>s+x.length,0),live:live.length,witness,Q,E,A,B}}
return graph()}
function right(){
const G=[0,1,0,1],L=[0,1,1,0],H=[1,0,0,1],K=[0,2,0,0],p0=G.map(g=>10*g+g);
function pk(l,h,d){return 20*l+10*h+d}function un(p){return [Math.floor(p/20),Math.floor(p/10)%2,p%10]}
function local(port,s0){let next=Array(4),Q=[],states=[];function go(t,s){if(t===4){Q.push({p:[...next],s:s0,y:s,states:[...states]});return}states[t]=s;let[l,h,d]=un(port[t]),ll=Math.floor((s+l)/10),a=(s+l)%10;for(let c=0;c<=1;c++)if(Math.floor((s+c)/10)===h){let b=(s+c)%10;next[t]=pk(ll,c,G[t]?b:0);go(t+1,G[t]?d+a:a+b)}}go(0,s0);return Q}
function end(P){let [l0,h0,d0]=un(P[0]),[l1,h1,d1]=un(P[1]);if(l0!==1-H[0]||h0!==1-L[0]||l1!==1-H[1]||h1!==1-L[1])return null;
let q=d1+9-K[1],[l2,h2,d2]=un(P[2]),c2=1-L[2];if(Math.floor((q+c2)/10)!==h2||Math.floor((q+l2)/10)!==1-H[2])return null;
let y=(q+c2)%10+(q+l2)%10,[l3,h3,d3]=un(P[3]),c3=1-L[3];if(Math.floor((y+c3)/10)!==h3||Math.floor((y+l3)/10)!==1-H[3]||(y+c3)%10!==4)return null;
return {q,y,z:d3+(y+l3)%10}}

function graph(){let key=(p,s,x)=>String.fromCharCode(s,x,...p),Q=[{p:p0,s:19,x:0}],I=new Map([[key(p0,19,0),0]]),E=[],A=[],par=[null],nE=0;for(let i=0;i<Q.length;i++){let{p,s,x}=Q[i],es=[],term=end(p);A[i]=term&&s===term.z?term:null;for(let k=0;k<19;k++){if(i===0&&k===0)continue;for(let e of local(p,k)){if(i===0?e.y===0:e.y!==s)continue;let xx=i===0?e.y:x,u=key(e.p,k,xx);if(!I.has(u)){I.set(u,Q.length);Q.push({p:e.p,s:k,x:xx});par.push([i,k])}es.push({v:I.get(u),s:k,y:e.y})}}E.push(es);nE+=es.length}let T=[];for(let i=0;i<Q.length;i++)if(A[i]){let w=[],u=i;while(par[u]){let[j,s]=par[u];w.push(s);u=j}w.reverse();T.push({i,w,x:Q[i].x,a:A[i]})}
return{n:Q.length,nE,terms:T.length,T,Q,E,A}}
return graph()}
function robust(){
function rev(n,w){return Number([...String(n).padStart(w,"0")].reverse().join("")||"0")}
function build(){let Q=[],I=new Map,E=[],bad=[];function key(p,U,W,q){return p+":"+U+":"+W+":"+q}
for(let p=0;p<2;p++)for(let U=0;U<10**(2-p);U++)for(let W=0;W<10**(1+p);W++)for(let q=0;q<=18;q++){I.set(key(p,U,W,q),Q.length);Q.push({p,U,W,q})}
for(let i=0;i<Q.length;i++){let{p,U,W,q}=Q[i],T=U-rev(U,2-p),B=10**(2-p),C=10**(1+p),A=[],fail=false;
for(let e=0;e<=1;e++){let c=Math.floor((q+e)/10),l=T<0?1:T>0?0:c,h=Math.floor((W+rev(W,1+p)+l)/C);if(h!==1-c){fail=true;continue}let H=Math.floor((q+1-l)/10),b=(q+1-l)%10,a=(q+e)%10,UU=T-1+h+l*B,WW=W+rev(W,1+p)+l-h*C;
A.push({v:I.get(key(p,UU,WW,a+b)),e,g:0,d:0});let kap=UU%10,Z=WW+kap*C,un=Math.floor(UU/10);
if(p===0){A.push({v:I.get(key(1,un,Z,b+9-kap)),e,g:1,d:0})}else{let u=Math.floor(Z/100),aa=9-Z%10,M=Math.floor(Z/10)%10,NN=10*aa+u;if(b!==aa){fail=true;continue}let ds=new Set;for(let s=0;s<=18;s++)for(let z=0;z<=1;z++)if(Math.floor((s+z)/10)===e)ds.add((s+H)%10);for(let d of ds)A.push({v:I.get(key(0,NN,M,d+a)),e,g:1,d})}}
E.push(A);if(fail)bad.push(i)}
let R=Q.map(()=>[]);E.forEach((es,u)=>es.forEach(e=>R[e.v].push(u)));let dead=new Uint8Array(Q.length),Z=[];for(let i of bad)if(!dead[i]){dead[i]=1;Z.push(i)}for(let u of Z)for(let v of R[u])if(!dead[v]){dead[v]=1;Z.push(v)}let live=Q.map((_,i)=>i).filter(i=>!dead[i]);return{n:Q.length,arcs:E.reduce((s,x)=>s+x.length,0),initialBad:bad.length,live:live.length,witness:live.slice(0,20).map(i=>Q[i]),Q,E,dead:[...dead]}}
return build()}

const C=core(),ST=station(),RT=right(),B=robust();
const stats={core:[C.Q.length,C.E.reduce((s,x)=>s+x.length,0),C.live.length,C.S.map(c=>c.length)],stationary:[ST.n,ST.nE,ST.terms,ST.append,ST.live],right:[RT.n,RT.nE,RT.terms],robust:[B.n,B.arcs,B.initialBad,B.live]};
const expected={core:[2000,3800,1900,[58,10,10]],stationary:[17,16,0,0,0],right:[833,931,0],robust:[38000,73100,28100,0]};
if(JSON.stringify(stats)!==JSON.stringify(expected))throw Error(JSON.stringify(stats));
let cyc=[[0,40,6,8,11,0,1,0,1],[0,36,2,17,3,1,0,1,0],[1,7,25,8,11,1,0,0,1],[1,9,78,17,3,0,1,1,0]];
for(let t=0;t<4;t++){let[p,U,W,a,b,l,h,g,d]=cyc[t],[pp,UU,WW,aa,bb]=cyc[(t+1)%4],u=C.Q.findIndex(x=>x.p===p&&x.U===U&&x.W===W),v=C.Q.findIndex(x=>x.p===pp&&x.U===UU&&x.W===WW);let edge=C.E[u].find(e=>e.v===v&&e.l===l&&e.h===h&&e.g===g);if(!edge||t===1&&edge.kap!==2||t===3&&(!edge.peel||edge.kap!==0||edge.a!==4||edge.u!==0))throw Error("internal cycle");let hc=Math.floor((b+d)/10),lc=Math.floor(a/10);
if(Math.floor((a+hc)/10)!==g)throw Error("head clock");let A=g?1+a%10:(a+hc)%10+a%10,Bb=g?(a+hc)%10+(b+lc)%10:(b+d)%10+(b+lc)%10;
if(A!==aa||Bb!==bb)throw Error("head continuation");}
console.log(stats,"PASS internal and head-pair cycle only");
