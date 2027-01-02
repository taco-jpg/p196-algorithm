// Canonical two-flag contextual version of forward-only Boolean square certificate.
// H prefix parity = sum ordinary q mod2. A prefix parity = sum (l_out xor h_in)
// mod2, i.e. parity of opposite-port raw nine cells. Start both flags zero.
// Both source and target flags are updated by every physical ordinary edge,
// including newborn G-odd extra at the actual terminal. Only reachable and
// coaccessible product nodes from true starts are included.
// Every live terminal forces all non-head labels. Either head then accepts a
// literal palindrome row. This excludes only these exact flag-context support
// square certificates, not arbitrary finite/ordered invariants or Lychrel.
// No larger flag set, no sampled width/age horizon.
const S=44;
function pc(g,l,h,d=0){return g?4+(2*l+h)*10+d:2*l+h}
function un(p){if(p<4)return[0,p>>1,p&1,0];let x=p-4;return[1,Math.floor(x/20),Math.floor(x/10)%2,x%10]}
function initial(g){return pc(g,0,g,1)}
function local(p,q){let[g,l,h,d]=un(p),o=[];for(let j=0;j<2;j++)if(Math.floor((q+j)/10)===h){let a=q+l,b=q+j,pp=pc(g,Math.floor(a/10),j,b%10);o.push({p,q,p2:pp,y:a%10+(g?d:b%10)})}return o}
function terms(p,started){let[g,l,h,d]=un(p),o=[];if(started&&l===h)o.push({p,c:-1,c2:g?2*d:-1,extra:-1});for(let c=0;c<=18;c+=2)if((started||c>0)&&Math.floor((c+l)/10)===h)o.push({p,c,c2:g?-1:2*((c+l)%10),extra:g?(c+l)%10+d:-1});return o}
function liveGraph(E,T,starts){let n=E.length,R=Array.from({length:n},()=>[]),reach=Array(n).fill(0),co=Array(n).fill(0),Q=[...starts];for(let x of Q)reach[x]=1;for(let j=0;j<Q.length;j++){let x=Q[j];for(let e of E[x])if(!reach[e.j]){reach[e.j]=1;Q.push(e.j)}}for(let i=0;i<n;i++)if(reach[i])for(let e of E[i])R[e.j].push(i);Q=[];for(let i=0;i<n;i++)if(reach[i]&&T[i].length){co[i]=1;Q.push(i)}for(let j=0;j<Q.length;j++)for(let i of R[Q[j]])if(!co[i]){co[i]=1;Q.push(i)}return{live:co,edges:E.map((es,i)=>co[i]?es.filter(e=>co[e.j]):[]),term:T.map((ts,i)=>co[i]?ts:[]),starts}}
function make(){let A=[],L=Array.from({length:S},()=>Array.from({length:19},()=>[])),T=[],TI=new Map;for(let p=0;p<S;p++){for(let q=0;q<19;q++)for(let e of local(p,q)){L[p][q].push(A.length);A.push(e)}for(let z of terms(p,true)){TI.set(p+":"+z.c,T.length);T.push([p,z.c])}}let W=A.length;
function row(pal){let N=S+2,E=Array.from({length:N},()=>[]),Tr=Array.from({length:N},()=>[]);for(let i=0;i<N;i++){let p=i<S?i:initial(i-S);for(let q=i<S?0:1;q<19;q++)if(!pal||q%2===0)for(let a of L[p][q])E[i].push({j:A[a].p2,a});Tr[i]=terms(p,i<S)}return liveGraph(E,Tr,[S,S+1])}
let N=S*S+4,E=Array.from({length:N},()=>[]),Tr=Array.from({length:N},()=>[]),starts=[];for(let i=0;i<N;i++){let p,p2;if(i<S*S){p=Math.floor(i/S);p2=i%S}else{let x=i-S*S;p=initial(x>>1);p2=initial(x&1);starts.push(i)}for(let q=i<S*S?0:1;q<19;q++)for(let a of L[p][q]){let y=A[a].y;if(i>=S*S&&y===0)continue;for(let b of L[p2][y])E[i].push({a,b,j:A[a].p2*S+A[b].p2})}for(let z of terms(p,i<S*S)){if(z.extra<0){for(let zz of terms(p2,i<S*S))if(zz.c===z.c2)Tr[i].push({p,c:z.c,p2,c2:zz.c,extra:-1})}else{if(i>=S*S&&z.extra===0)continue;for(let e of L[p2][z.extra])for(let zz of terms(A[e].p2,true))if(zz.c===z.c2)Tr[i].push({p,c:z.c,p2:A[e].p2,c2:zz.c,extra:e})}}}
return{A,W,T,TI,RL:row(false),PL:row(true),JL:liveGraph(E,Tr,starts)}}
function contextual(){
let B=make(),K=4,flag=e=>(e.q%2)|((un(e.p2)[1]^un(e.p)[2])<<1);
let names=[""],ix=new Map,id=s=>{if(!ix.has(s)){ix.set(s,names.length);names.push(s)}return ix.get(s)},H=(i,f)=>id("H"+i+":"+f),Z=(p,c,f)=>id("Z"+p+":"+c+":"+f),V=i=>id("V"+i),A=g=>id("A"+g);
let adj=[[]],C=0;function imp(a,b,y){if(a===y||b===y)return;while(adj.length<names.length)adj.push([]);adj[a].push(b,y);if(b&&b!==a)adj[b].push(a,y);C++}
function aug(G,joint){let k=joint?16:4,seen=new Uint8Array(G.live.length*k),Q=[];for(let i of G.starts)if(G.live[i]){seen[i*k]=1;Q.push(i*k)}for(let x of Q){let i=Math.floor(x/k),f=x%k,a=f%4,b=f>>2;for(let e of G.edges[i]){let aa=a^flag(B.A[e.a]),bb=joint?(b^flag(B.A[e.b])):0,j=e.j*k+aa+4*bb;if(!seen[j]){seen[j]=1;Q.push(j)}}}return{G,k,Q,seen}}
let J=aug(B.JL,true),R=aug(B.RL,false),P=aug(B.PL,false);
for(let x of J.Q){let i=x>>4,f=x&15,a=f&3,b=f>>2;for(let e of B.JL.edges[i]){let j=e.j*16+(a^flag(B.A[e.a]))+4*(b^flag(B.A[e.b]));imp(H(e.a,a),V(j),V(x));imp(H(e.a,a),V(j),H(e.b,b))}for(let t of B.JL.term[i]){let z=Z(t.p,t.c,a),bb=b;if(t.extra>=0){imp(z,0,H(t.extra,b));bb^=flag(B.A[t.extra])}imp(z,0,V(x));imp(z,0,Z(t.p2,t.c2,bb))}}
for(let i of B.JL.starts)if(B.JL.live[i]){let x=i-S*S;imp(A(x>>1),V(i*16),A(x&1))}
for(let x of R.Q){let i=x>>2,f=x&3;for(let e of B.RL.edges[i])H(e.a,f);for(let t of B.RL.term[i])Z(t.p,t.c,f)}A(0);A(1);let N=names.length;while(adj.length<N)adj.push([]);
function close(on,more){let Q=new Int32Array(N),n=0;for(let x of more)if(!on[x]){on[x]=1;Q[n++]=x}for(let h=0;h<n;h++){let x=Q[h],ls=adj[x];for(let j=0;j<ls.length;j+=2){let a=ls[j],b=ls[j+1];if(!on[b]&&(!a||on[a])){on[b]=1;Q[n++]=b}}}return n}
function test(on,graph){let {G,k}=graph,Q=[],seen=new Uint8Array(G.live.length*k),paths=[];for(let g=0;g<2;g++)if(on[A(g)]&&G.live[S+g]){let x=(S+g)*4;seen[x]=1;Q.push(x);paths[x]=[]}for(let x of Q){let i=x>>2,f=x&3;for(let t of G.term[i])if(on[Z(t.p,t.c,f)])return{q:paths[x],c:t.c};for(let e of G.edges[i]){let j=e.j*4+(f^flag(B.A[e.a]));if(on[H(e.a,f)]&&!seen[j]){seen[j]=1;Q.push(j);paths[j]=[...paths[x],B.A[e.a].q]}}}return null}
let ts=[];for(let x of R.Q){let i=x>>2,f=x&3;for(let t of B.RL.term[i])ts.push([x,Z(t.p,t.c,f)])}let unique=[...new Set(ts.map(x=>x[1]))],hist=new Map,best=[],seed=null;let heads=[A(0),A(1)];
for(let z of unique){let on=new Uint8Array(N),n=close(on,[z]);let a=on.slice(),b=on.slice();close(a,[heads[0]]);close(b,[heads[1]]);let ap=!!test(a,P),bp=!!test(b,P),key=n+":"+ap+":"+bp;hist.set(key,1+(hist.get(key)||0));if(!ap){let t=test(a,R);if(t)seed=t;best.push([z,0,n])}if(!bp){let t=test(b,R);if(t)seed=t;best.push([z,1,n])}}
return{N,C,J:J.Q.length,R:R.Q.length,P:P.Q.length,ts:ts.length,unique:unique.length,hist:[...hist],best:best.slice(0,20),bestN:best.length,seed}}

let r=contextual();console.log(JSON.stringify(r));if(r.N!==14351||r.C!==461547||r.J!==10036||r.R!==178||r.P!==26||r.ts!==977||r.unique!==968||JSON.stringify(r.hist)!=='[["14348:true:true",968]]'||r.bestN!==0||r.seed!==null)throw Error("context closure");console.log("PASS exact parity-context forward-only Horn collapse");
