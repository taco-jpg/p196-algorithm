// Exact physical-square group presentation; decimal folded carry dynamics.
// Ordinary p=(g,l,h,d); head, both parity terminals, G odd extra cell preserved.
// Assign each H(source edge), V(cut pair), Z(terminal), A(head) a group element.
// For each true local square, H_e V_next = V_cut H_f.
// For terminal, Z=V_end H_extra Z' (or V_end Z'); for head A V_init=A'.
// Multiplication telescopes to equality of the complete row word A H... Z.
// All palindrome row words imposed identity by prefix-gauge U on coaccessible
// even-q reader (every such word is realizable by a positive palindrome).
// Gauge at physical state vertices can set both initial A=1 and a rooted
// spanning forest's horizontal edges=1. Artificial starts use corresponding
// physical vertex. This preserves every full row word and all relations.
// Exact free-group relation simplification: cancel adjacent inverse pairs and
// cyclic conjugate pairs; length1 kills generator, length2 identifies signed
// generators. Do not infer an involution relation from same-signed equality.
// Scope: group-valued invariants satisfying these local square factor equations;
// not arbitrary group-valued orbit invariants, not noninvertible monoids.
// No finite time/width cutoff used.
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
function presentation(){let B=make(),names=["1"],ix=new Map,rels=[],id=s=>{if(!ix.has(s)){ix.set(s,names.length);names.push(s)}return ix.get(s)},H=i=>id("H"+i),Z=(p,c)=>id("Z"+p+":"+c),V=i=>id("V"+i),U=i=>id("U"+i),A=g=>id("A"+g);
for(let i=0;i<B.JL.live.length;i++)if(B.JL.live[i]){for(let e of B.JL.edges[i])rels.push([H(e.a),V(e.j),-H(e.b),-V(i)]);for(let z of B.JL.term[i])rels.push([V(i),...(z.extra<0?[]:[H(z.extra)]),Z(z.p2,z.c2),-Z(z.p,z.c)])}
for(let i of B.JL.starts)if(B.JL.live[i]){let x=i-S*S;rels.push([A(x>>1),V(i),-A(x&1)])}
for(let i=0;i<B.PL.live.length;i++)if(B.PL.live[i]){for(let e of B.PL.edges[i])rels.push([U(i),H(e.a),-U(e.j)]);for(let z of B.PL.term[i])rels.push([U(i),Z(z.p,z.c)])}
for(let i of B.PL.starts)if(B.PL.live[i])rels.push([U(i),-A(i-S)]);
// gauge choose spanning forest of physical row paths; A_g =1, tree H=1, all row loop products unchanged
let Q=[...B.RL.starts],seen=new Set([...Q,initial(0),initial(1)]);for(let g=0;g<2;g++)if(B.RL.live[initial(g)])Q.push(initial(g));for(let i of Q)rels.push([A(i-S)]);for(let t=0;t<Q.length;t++)for(let e of B.RL.edges[Q[t]])if(!seen.has(e.j)){seen.add(e.j);Q.push(e.j);rels.push([H(e.a)])}
return{B,rels,names,ix}}
function red(w){let r=[];for(let x of w){if(!x)continue;if(r.at(-1)===-x)r.pop();else r.push(x)}while(r.length>1&&r[0]===-r.at(-1)){r.shift();r.pop()}return r}
function canon(w){if(!w.length)return "";let k=0;for(let i=1;i<w.length;i++)if(w[i]<w[k])k=i;return [...w.slice(k),...w.slice(0,k)].join(",")}
function normalize(R){let out=[],s=new Set;for(let x of R){let w=red(x);if(!w.length)continue;let a=canon(w),b=canon([...w].reverse().map(x=>-x)),k=a<b?a:b;if(!s.has(k)){s.add(k);out.push(w)}}return out}
function fast(){let P=presentation(),R=normalize(P.rels),n=P.names.length,trace=[],elims=[],rounds=[],par=Int32Array.from({length:n},(_,i)=>i),sg=Int8Array.from({length:n},()=>1);function find(x){let i=Math.abs(x),s=x<0?-1:1;while(par[i]!==i){s*=sg[i];i=par[i]}return s*i}function kill(x){x=Math.abs(find(x));if(x){par[x]=0;return true}return false}function merge(x,y){x=find(x);y=find(y);if(!x)return kill(y);if(!y)return kill(x);if(Math.abs(x)===Math.abs(y))return false;let a=Math.abs(x),b=Math.abs(y);if(a>b){par[a]=b;sg[a]=Math.sign(x*y)}else{par[b]=a;sg[b]=Math.sign(x*y)}return true}
let counts=()=>({rels:R.length,len:R.reduce((s,r)=>s+r.length,0),gens:new Set(R.flat().map(Math.abs)).size,max:Math.max(0,...R.map(r=>r.length))});trace.push(counts());
function batch(){let k=0;while(true){let changed=false;for(let r of R){let w=red(r.map(find));if(w.length===1)changed=kill(w[0])||changed;else if(w.length===2)changed=merge(w[0],-w[1])||changed}if(!changed)break;R=normalize(R.map(r=>r.map(find)));k++;rounds.push(counts())}return k}
batch();trace.push(counts());while(true){let occ=Array(n).fill(0),cand=null,score=Infinity;for(let r of R)for(let x of r)occ[Math.abs(x)]++;for(let r of R){if(r.length>8)continue;for(let i=0;i<r.length;i++){let x=r[i],g=Math.abs(x);if(r.filter(y=>Math.abs(y)===g).length!==1)continue;let v=(r.length-2)*occ[g]+(r.length-1)*.001;if(v<score){score=v;cand={r,i,g,x}}}}if(!cand||score>10000)break;let{r,i,g,x}=cand,u=[...r.slice(i+1),...r.slice(0,i)],v=x>0?[...u].reverse().map(y=>-y):u,iv=[...v].reverse().map(y=>-y);R=normalize(R.map(w=>w.flatMap(y=>y===g?v:y===-g?iv:[y])));elims.push([g,v]);batch();if(elims.length%20===0)trace.push(counts());if(R.reduce((s,r)=>s+r.length,0)>1000000)break}trace.push(counts());let roots=new Set;for(let i=1;i<n;i++)if(find(i))roots.add(Math.abs(find(i)));return{trace,rounds,elims,remaining:R,names:P.names,roots:[...roots],maps:Array.from({length:n},(_,i)=>find(i))}}

let result=fast();console.log(JSON.stringify({trace:result.trace,rounds:result.rounds,roots:result.roots.length,extraEliminations:result.elims.length}));if(result.roots.length!==0||result.remaining.length!==0||result.elims.length!==0)throw Error("nontrivial core");console.log("PASS exact group collapse");
