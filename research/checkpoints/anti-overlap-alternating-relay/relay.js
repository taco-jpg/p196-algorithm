// Exact all-width strict anti-overlap guard relay graph.
// Source odd raw [a]++U,c=18−2a, U anti reflected, a<10.
// Two G clocks target odd [b]++U2,c=18−2b, |U2|=|U|+1.
// Ordinary physical paired column, true terminal extra, moving reflection axis.
// This establishes a relation, not closed recurrence. Safety masks retained in reduced output.

function pm(p,w){let v=p>>2,l=p>>1&1,h=p&1,z=v+w,out=[];for(let k=0;k<2;k++){let y=z+k;if((y>=10)!==!!h)continue;let x=z+l;out.push([4*w+2*(x>=10)+k,x%10+y%10])}return out}
function pc(p){let v=p>>2,l=p>>1&1,h=p&1,z=2*v+l;return (z>=10)===!!h?2*(z%10):-1}
function pe(p){return (p>>1&1)===(p&1)}
function op(p,q,g){let l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10,out=[];for(let k=0;k<2;k++){let y=q+k;if((y>=10)!==!!h)continue;let x=q+l;out.push([20*(x>=10)+10*k+(g?y%10:0),x%10+(g?d:y%10)])}return out}
function enc(a,b,p){return (a*40+b)*40+p}
function dec(k){return [Math.floor(k/1600),Math.floor(k/40)%40,k%40]}
function edges(k,g,head=false){let [a,b,p]=dec(k),out=[];for(let x=head?1:0;x<=9;x++)for(let [a2,qa]of pm(a,x)){if(head&&qa===0)continue;for(let [p2,qb]of op(p,qa,g))for(let y=head?1:0;y<=9;y++)for(let [b2,r]of pm(b,y))if(r===qb)out.push([enc(a2,b2,p2),x,y,qa,qb]);}return out}
function terminal(k,g,odd){let [a,b,p]=dec(k),l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10;if(odd){let c=pc(a);if(c<0||Math.floor((c+l)/10)!==h)return false;let v=(c+l)%10;if(!g)return pc(b)===2*v;for(let y=0;y<10;y++)for(let [b2,r]of pm(b,y))if(r===d+v&&pe(b2))return true;return false;}if(!pe(a)||l!==h)return false;return g?pc(b)===2*d:pe(b)}
function graph(g){let root=enc(0,0,g?11:0),first=edges(root,g,true);let V=new Set(first.map(z=>z[0])),Q=[...V],E=new Map(),rev=new Map();for(let i=0;i<Q.length;i++){let k=Q[i],es=edges(k,g);E.set(k,es);for(let [j]of es){if(!V.has(j)){V.add(j);Q.push(j)}if(!rev.has(j))rev.set(j,[]);rev.get(j).push(k)}}let live=new Set(Q.filter(k=>terminal(k,g,false)||terminal(k,g,true))),P=[...live];for(let i=0;i<P.length;i++)for(let j of rev.get(P[i])||[])if(!live.has(j)){live.add(j);P.push(j)}return{g,first:first.filter(z=>live.has(z[0])),E,Q,live}}

function tempEdge(S,x,G){let Q=[[x,[]]];for(let t=0;t<G.length;t++){let N=[];for(let [q,p]of Q)for(let [p2,y]of op(S[t],q,G[t]))N.push([y,p.concat(p2)]);Q=N}return Q}
function endCenter(S,c,G,want){for(let t=0;t<G.length;t++){let l=Math.floor(S[t]/20),h=Math.floor(S[t]/10)%2,d=S[t]%10,x=c+l;if(Math.floor(x/10)!==h)return false;if(G[t])return d+x%10===want;c=2*(x%10)}return false}
function antiTail(r,a,cap=500000){
let G=[...Array(r).fill(0),1],root=G.map(g=>g?11:0),first=tempEdge(root,a,G).filter(z=>z[0]===1).map(z=>z[1]),Q=[],ids=new Map(),E=[],R=[];
function id(S){let k=S.join(",");if(!ids.has(k)){ids.set(k,Q.length);Q.push(S)}return ids.get(k)}
let starts=first.map(id);for(let i=0;i<Q.length;i++){let es=[];for(let x=0;x<=18;x++)for(let [y,S]of tempEdge(Q[i],x,G))if(y===8||y===9){let j=id(S);es.push([j,x,y]);if(!R[j])R[j]=[];R[j].push([i,x,y])}E.push(es)}
let ends=Q.map((S,i)=>endCenter(S,18-2*a,G,9)?i:-1).filter(i=>i>=0),V=[],keys=new Map(),P=[],acc=[],parents=[];
function v(l,h){let k=l*Q.length+h;if(!keys.has(k)){keys.set(k,V.length);V.push([l,h])}return keys.get(k)}
let roots=[];for(let l of starts)for(let h of ends)for(let e of E[l])if(e[2]===8)for(let f of R[h]||[])if(f[2]===9&&e[1]+f[1]===18){let k=v(e[0],f[0]);roots.push([k,l,h,e[1],f[1]]);if(!parents[k])parents[k]={root:roots[roots.length-1]}}
for(let i=0;i<V.length;i++){if(V.length>cap)return{cap:V.length,Q,E,ends};let[l,h]=V[i],es=[];if(l===h)acc.push([i,null]);for(let e of E[l])if(e[2]===9&&e[0]===h&&e[1]===9)acc.push([i,9]);for(let e of E[l])if(e[2]===9)for(let f of R[h]||[])if(f[2]===9&&e[1]+f[1]===18){let j=v(e[0],f[0]);es.push([j,e[1],f[1]]);if(!parents[j])parents[j]={prev:i,x:e[1],y:f[1]}}P.push(es)}
let back=Array.from({length:V.length},()=>[]);for(let i=0;i<P.length;i++)for(let e of P[i])back[e[0]].push(i);let live=new Set(acc.map(z=>z[0])),Z=[...live];for(let i=0;i<Z.length;i++)for(let j of back[Z[i]])if(!live.has(j)){live.add(j);Z.push(j)}
let recur=new Set(live),chg=true;while(chg){chg=false;for(let i of recur)if(!P[i].some(e=>recur.has(e[0]))){recur.delete(i);chg=true}}
function path(k,mid){let L=[],R=[];for(;;){let p=parents[k];if(p.root){L.push(p.root[3]);R.push(p.root[4]);break}L.push(p.x);R.push(p.y);k=p.prev}return[a,...L.reverse(),...(mid===null?[]:[mid]),...R]}
return{qN:Q.length,qE:E.reduce((s,a)=>s+a.length,0),starts,ends:ends.length,pN:V.length,pE:P.reduce((s,a)=>s+a.length,0),acc:acc.length,live:live.size,recur:recur.size,sample:acc.slice(0,5).map(z=>path(z[0],z[1])),Q,E,V,P,roots,accept:acc,parents}
}

function termStacks(G,c,want){
let A=[{c,extra:null,S:[]}];for(let g of G){let N=[];for(let z of A)for(let l=0;l<2;l++){if(z.extra===null){let x=z.c+l,h=Math.floor(x/10);if(g){for(let d=0;d<10;d++)N.push({extra:d+x%10,S:z.S.concat(20*l+10*h+d)})}else N.push({c:2*(x%10),extra:null,S:z.S.concat(20*l+10*h)})}else{if(g)throw Error("multiG");let q=z.extra,h2=Math.floor((q+l)/10),h=Math.floor((q+h2)/10),y=(q+l)%10+(q+h2)%10;N.push({extra:y,S:z.S.concat(20*l+10*h)})}}A=N}return A.filter(z=>(z.extra===null?z.c:z.extra)===want).map(z=>z.S)}
function revEdge(R,y,G){
let A=[[y,[]]];for(let t=G.length-1;t>=0;t--){let N=[],g=G[t],lo=Math.floor(R[t]/20),hn=Math.floor(R[t]/10)%2,dout=R[t]%10;for(let[out,S]of A){
if(!g){let lin=(out-hn+20)%2;for(let ho=0;ho<2;ho++){let q=(out-lin-hn+10*(lo+ho))/2;if(q<0||q>18||Math.floor((q+lin)/10)!==lo||Math.floor((q+hn)/10)!==ho)continue;N.push([q,[20*lin+10*ho].concat(S)])}}
else for(let ho=0;ho<2;ho++){let q=dout+10*ho-hn;if(q<0||q>18)continue;for(let lin=0;lin<2;lin++){if(Math.floor((q+lin)/10)!==lo)continue;let delay=out-(q+lin)%10;if(delay<0||delay>9)continue;N.push([q,[20*lin+10*ho+delay].concat(S)])}}
}A=N}return A}
function directPair(G,a,ht,B,qt1,want=B,cap=500000){
let root=G.map(g=>g?11:0),starts=tempEdge(root,a,G).filter(z=>z[0]===ht).map(z=>z[1]),ends=termStacks(G,a===10?18:18-2*a,want),rel=pairRel();
let V=[],ids=new Map(),P=[],acc=[],parents=[],layers=[],roots=[];
function v(L,R,b){let key=L.join(",")+";"+R.join(",")+";"+b;if(!ids.has(key)){ids.set(key,V.length);V.push({L,R,b})}return ids.get(key)}
function pairs(L,R,b,xout,yout,accept){let right=Array.from({length:19},()=>[]);for(let [y,R2]of revEdge(R,yout,G))right[y].push(R2);for(let x=0;x<=18;x++)for(let[out,L2]of tempEdge(L,x,G))if(out===xout)for(let y=0;y<=18;y++)if(right[y].length)for(let[b2,eL,eR]of rel[b][x][y])for(let R2 of right[y])accept(L2,R2,b2,eL,eR,x,y)}
for(let L of starts)for(let R of ends)pairs(L,R,a===10?1:0,qt1,B,(L2,R2,b,eL,eR,x,y)=>{let k=v(L2,R2,b);if(!parents[k])parents[k]={root:[L,R,eL,eR,x,y]};roots.push(k)});
layers.push(V.length);
for(let i=0;i<V.length;i++){if(V.length>cap)return{cap:V.length,processed:i,layers,starts:starts.length,ends:ends.length,acc:acc.length};let{L,R,b}=V[i],es=[],bl=b>>1,br=b&1;if(bl===br&&String(L)===String(R))acc.push([i,null]);for(let e=0;e<=9;e++){let d=(e-br+10)%10;if(+(e<br)!==bl)continue;for(let[out,T]of tempEdge(L,9+d-e,G))if(out===B&&String(T)===String(R))acc.push([i,e])}
pairs(L,R,b,B,B,(L2,R2,b2,eL,eR,x,y)=>{let j=v(L2,R2,b2);if(!parents[j])parents[j]={prev:i,eL,eR,x,y};es.push([j,eL,eR,x,y])});P.push(es)}
let back=Array.from({length:V.length},()=>[]);for(let i=0;i<P.length;i++)for(let e of P[i])back[e[0]].push(i);let live=new Set(acc.map(z=>z[0])),Z=[...live];for(let i=0;i<Z.length;i++)for(let j of back[Z[i]])if(!live.has(j)){live.add(j);Z.push(j)}let recur=new Set(live),chg=true;while(chg){chg=false;for(let i of recur)if(!P[i].some(e=>recur.has(e[0]))){recur.delete(i);chg=true}}
function path(k,mid){let L=[],R=[];for(;;){let p=parents[k];if(p.root){L.push(p.root[2]);R.push(p.root[3]);break}L.push(p.eL);R.push(p.eR);k=p.prev}return [...L.reverse(),...(mid===null?[]:[mid]),...R,10-a].join("")}
return{starts:starts.length,ends:ends.length,pN:V.length,pE:P.reduce((s,a)=>s+a.length,0),acc:acc.length,live:live.size,recur:recur.size,sample:acc.slice(0,5).map(z=>path(z[0],z[1])),V,P,roots,parents,accept:acc,liveIds:[...live]}
}

function term2(G,c,cwant){
let A=[{c,extra:null,S:[]}];for(let g of G){let N=[];for(let z of A){
if(z.extra===null){for(let l=0;l<2;l++){let x=z.c+l,h=Math.floor(x/10);if(g){for(let d=0;d<10;d++)N.push({c:null,extra:d+x%10,S:z.S.concat(20*l+10*h+d)})}else N.push({c:2*(x%10),extra:null,S:z.S.concat(20*l+10*h)})}}
else{for(let l=0;l<2;l++){let q=z.extra,lo=Math.floor((q+l)/10),a=(q+l)%10,h2;if(z.c===null)h2=lo;else h2=Math.floor((z.c+lo)/10);let h=Math.floor((q+h2)/10),b=(q+h2)%10;if(g){if(z.c!==null)throw Error("third G");for(let d=0;d<10;d++)N.push({c:2*b,extra:d+a,S:z.S.concat(20*l+10*h+d)})}else N.push({c:z.c===null?null:2*((z.c+lo)%10),extra:a+b,S:z.S.concat(20*l+10*h)})}}
}A=N}return A.filter(z=>z.c===cwant&&z.extra!==null).map(z=>[z.S,z.extra])}
function antiGuard(G,a,b,cap=300000){
let c=a===10?18:18-2*a,c2=b===10?18:18-2*b,starts=tempEdge(G.map(g=>g?11:0),a,G).filter(z=>z[0]===b).map(z=>z[1]),ends=term2(G,c,c2),rel=pairRel();
let V=[],ids=new Map(),P=[],acc=[],parents=[],roots=[];
function v(L,R,p,bs,bt){let k=L.join(",")+";"+R.join(",")+";"+[p,bs,bt].join(",");if(!ids.has(k)){ids.set(k,V.length);V.push({L,R,p,bs,bt})}return ids.get(k)}
for(let L of starts)for(let [R,p]of ends){let i=v(L,R,p,a===10?1:0,b===10?1:0);roots.push(i)}
let src=Array.from({length:4},(_,bs)=>rel[bs]);let count=0;
function stepState(z,accept){
 let {L,R,p,bs,bt}=z,right=Array.from({length:19},()=>[]);
 for(let y=0;y<=18;y++)for(let[x,R2]of revEdge(R,y,G))right[x].push([y,R2]);
 for(let x=0;x<=18;x++)for(let[y,L2]of tempEdge(L,x,G)){
   let tr=rel[bt][y][p];if(!tr.length)continue;
   for(let xr=0;xr<=18;xr++){let sr=rel[bs][x][xr];if(!sr.length)continue;for(let[yr,R2]of right[xr])for(let[s2,eL,eR]of sr)for(let[t2,fL,fR]of tr)accept(L2,R2,yr,s2,t2,x,xr,y,p,eL,eR,fL,fR)}
 }
}
function midok(b,e,q){let bl=b>>1,br=b&1,d=(e-br+10)%10;return +(e<br)===bl&&9+d-e===q}
for(let i=0;i<V.length;i++){if(V.length>cap)return{cap:V.length,processed:i,starts:starts.length,ends:ends.length,acc:acc.length};
 let z=V[i],{L,R,p,bs,bt}=z,es=[];
 if((bs>>1)===(bs&1)&&String(L)===String(R))for(let e=0;e<=9;e++)if(midok(bt,e,p)){acc.push([i,null,e]);break}
 for(let e=0;e<=9;e++)for(let q=8;q<=18;q++)if(midok(bs,e,q))for(let[y,T]of tempEdge(L,q,G))if(String(T)===String(R))for(let[t2,fL,fR]of rel[bt][y][p])if((t2>>1)===(t2&1))acc.push([i,e,[fL,fR]]);
 stepState(z,(L2,R2,p2,s2,t2,x,xr,y,p0,eL,eR,fL,fR)=>{let j=v(L2,R2,p2,s2,t2);if(!parents[j]&&!roots.includes(j))parents[j]={prev:i,eL,eR,fL,fR,x,xr,y,p0};es.push([j,eL,eR,fL,fR,x,xr,y,p0])})
 P.push(es);
}
let back=Array.from({length:V.length},()=>[]);for(let i=0;i<P.length;i++)for(let e of P[i])back[e[0]].push(i);let live=new Set(acc.map(z=>z[0])),Z=[...live];for(let i=0;i<Z.length;i++)for(let j of back[Z[i]])if(!live.has(j)){live.add(j);Z.push(j)}
let recur=new Set(live),chg=true;while(chg){chg=false;for(let i of recur)if(!P[i].some(e=>recur.has(e[0]))){recur.delete(i);chg=true}}
function path(k,m,n){let L=[],R=[],LL=[],RR=[];while(parents[k]){let p=parents[k];L.push(p.eL);R.push(p.eR);LL.push(p.fL);RR.push(p.fR);k=p.prev}return {E:[...L.reverse(),...(m===null?[]:[m]),...R,10-a].join(""),E2:[...LL.reverse(),...(Array.isArray(n)?n:[n]),...RR,10-b].join("")}}
return{starts:starts.length,ends:ends.length,N:V.length,E:P.reduce((s,a)=>s+a.length,0),A:acc.length,live:live.size,recur:recur.size,sample:acc.slice(0,5).map(z=>path(z[0],z[1],z[2])),V,P,roots,parents,accept:acc,liveIds:[...live]}
}

function strictAntiGuard(G,a,b,cap=300000){
let c=18-2*a,c2=18-2*b,starts=tempEdge(G.map(g=>g?11:0),a,G).filter(z=>z[0]===b).map(z=>z[1]),ends=term2(G,c,c2),V=[],ids=new Map(),P=[],acc=[],parents=[],roots=[];
let tabL=new Map,tabR=new Map;
function v(L,R,p){let k=L.join(",")+";"+R.join(",")+";"+p;if(!ids.has(k)){ids.set(k,V.length);V.push({L,R,p})}return ids.get(k)}
function left(L,out){let k=L.join(",")+":"+out;if(!tabL.has(k)){let A=[];for(let x=0;x<=18;x++)for(let [y,L2]of tempEdge(L,x,G))if(y===out)A.push([x,L2]);tabL.set(k,A)}return tabL.get(k)}
function right(R){let k=R.join(",");if(!tabR.has(k)){let A=Array.from({length:19},()=>[]);for(let y=0;y<=18;y++)for(let[x,R2]of revEdge(R,y,G))A[x].push([y,R2]);tabR.set(k,A)}return tabR.get(k)}
for(let L of starts)for(let[R,p]of ends){let i=v(L,R,p);roots.push(i)}
for(let i=0;i<V.length;i++){if(V.length>cap)return{cap:V.length,processed:i,acc:acc.length,starts:starts.length,ends:ends.length};
let{L,R,p}=V[i],es=[];
if(String(L)===String(R)&&p===9)acc.push([i,null]);
for(let[x,T]of left(L,18-p))if(x===9&&String(T)===String(R))acc.push([i,9]);
let A=right(R);for(let[x,L2]of left(L,18-p))for(let[y,R2]of A[18-x]){let j=v(L2,R2,y);if(!parents[j]&&!roots.includes(j))parents[j]={prev:i,x,y,p};es.push([j,x,p,y])}P.push(es)
}
let back=Array.from({length:V.length},()=>[]);for(let i=0;i<P.length;i++)for(let e of P[i])back[e[0]].push(i);let live=new Set(acc.map(z=>z[0])),Z=[...live];for(let i=0;i<Z.length;i++)for(let j of back[Z[i]])if(!live.has(j)){live.add(j);Z.push(j)}
let recur=new Set(live),chg=true;while(chg){chg=false;for(let i of recur)if(!P[i].some(e=>recur.has(e[0]))){recur.delete(i);chg=true}}
function digits(x){let z=x-9;return z>=0?[z,0]:[0,-z]}
function path(k,m){let L=[],R=[],LL=[],RR=[];while(parents[k]){let p=parents[k],d=digits(p.x),e=digits(18-p.p);L.push(d[0]);R.push(d[1]);LL.push(e[0]);RR.push(e[1]);k=p.prev}return {E:[...L.reverse(),...(m===null?[]:[0]),...R,10-a].join(""),E2:[...LL.reverse(),...(m===null?[0]:digits(18-V[k].p)),...RR,10-b].join("")}}
return{starts:starts.length,ends:ends.length,N:V.length,E:P.reduce((s,a)=>s+a.length,0),A:acc.length,live:live.size,recur:recur.size,sample:acc.slice(0,5).map(z=>path(z[0],z[1])),V,P,roots,parents,accept:acc,liveIds:[...live]}
}

function colmask(S,T,x,G){let q=x,mask=0,qs=[];for(let t=0;t<G.length;t++){qs.push(q);if(!G[t]&&q>9)mask|=1<<t;let z=op(S[t],q,G[t]).filter(e=>e[0]===T[t]);if(z.length!==1)throw Error("column state mismatch");q=z[0][1]}return{mask,q,qs}}
function terminalMask(S,c,G){let extra=null,mask=0,rows=[];for(let t=0;t<G.length;t++){let p=S[t],g=G[t],l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10;rows.push({c,extra});if(!g&&(c!==null&&c>9||extra!==null&&extra>9))mask|=1<<t;if(extra===null){if(c===null)throw Error("no center");let x=c+l;if(Math.floor(x/10)!==h)throw Error("term invalid");if(g){extra=d+x%10;c=null}else c=2*(x%10)}else{let q=extra,l2=Math.floor((q+l)/10),h2=c===null?l2:Math.floor((c+l2)/10),z=op(p,q,g).filter(e=>Math.floor(e[0]/10)%2===h2);if(z.length!==1)throw Error("extra invalid");extra=z[0][1];if(g)c=2*(z[0][0]%10);else if(c!==null)c=2*((c+l2)%10)}}return{mask,c,extra,rows}}
function halfRelation(z,G,a,b){
let live=new Set(z.liveIds),V=[...live],idx=new Map(V.map((x,i)=>[x,i])),full=G.reduce((m,g,t)=>m|(g?0:1<<t),0),root=G.map(g=>g?11:0),E=[],roots=[],A=[];
for(let i of z.roots){if(!live.has(i))continue;let v=z.V[i],h=colmask(root,v.L,a,G),t=terminalMask(v.R,18-2*a,G);if(h.q!==b||t.c!==18-2*b||t.extra!==v.p)throw Error("root invalid");roots.push([idx.get(i),h.mask|t.mask])}
let am=new Map();for(let [i,mid]of z.accept){if(!live.has(i))continue;let v=z.V[i],m=0,app=null;if(mid!==null){let q=colmask(v.L,v.R,9,G);m=q.mask;app=q.q;if(app+v.p!==18)throw Error("mid invalid")}if(!am.has(i))am.set(i,[]);am.get(i).push({odd:mid!==null,m,app})}
for(let i of V){let v=z.V[i],es=[];for(let [j,x,p,y]of z.P[i])if(live.has(j)){let w=z.V[j],l=colmask(v.L,w.L,x,G),r=colmask(w.R,v.R,18-x,G);if(l.q+p!==18||r.q!==y)throw Error("paired edge invalid");es.push([idx.get(j),x,l.q,l.mask|r.mask])}E.push([...new Map(es.map(e=>[e.join(","),e])).values()]);A.push(am.get(i)||[])}
return{N:V.length,E,roots,A,full}
}
function identityGrow(H){
let V=[],ids=new Map(),E=[],P=[],root=[];
function id(a,b,ma,mb){let key=[a,b,ma,mb].join(",");if(!ids.has(key)){ids.set(key,V.length);V.push([a,b,ma,mb])}return ids.get(key)}
for(let[a,ma]of H.roots)for(let[b,mb]of H.roots)root.push(id(a,b,ma,mb));
let end=[],parents=[];for(let i of root)parents[i]={root:true};
for(let i=0;i<V.length;i++){let[a,b,ma,mb]=V[i],es=[],apps=new Set();
if(H.A[a].some(z=>!z.odd&&((ma|z.m)&H.full)===H.full))for(let z of H.A[b])if(z.odd&&((mb|z.m)&H.full)===H.full)apps.add(z.app);
end.push(apps);
for(let x of H.E[a])if(x[1]===x[2])for(let y of H.E[b])if(y[1]===y[2]&&x[1]===y[1]){let j=id(x[0],y[0],ma|x[3],mb|y[3]);es.push([j,x[1]]);if(!parents[j])parents[j]={prev:i,x:x[1]}}
E.push(es);
}
let live=new Set(end.map((a,i)=>a.size?i:-1).filter(i=>i>=0)),G=E.map((es,i)=>es.filter(e=>end[i].has(e[1]))),chg=true;while(chg){chg=false;for(let i of live)if(!G[i].some(e=>live.has(e[0]))){live.delete(i);chg=true}}
function path(i){let x=[];while(!parents[i].root){let p=parents[i];x.push(p.x);i=p.prev}return x.reverse()}
return{N:V.length,E:E.reduce((s,a)=>s+a.length,0),good:end.filter(a=>a.size).length,live:live.size,sample:[...live].slice(0,4).map(i=>({w:path(i),app:[...end[i]],i})),V,E0:E,G,end,liveIds:[...live],parents}
}

for(const [G,a,b] of [[[0,1,0,1],8,8],[[0,1,0,1],8,6],[[0,1,0,0,1],6,8]]){
 let z=strictAntiGuard(G,a,b,300000);
 if(z.cap)throw Error("uncompleted graph");
 let H=halfRelation(z,G,a,b),A=H.A.flat();
 console.log({G,a,b,N:z.N,E:z.E,A:z.A,live:z.live,recur:z.recur,even:A.filter(z=>!z.odd).length,odd:A.filter(z=>z.odd).length,sample:z.sample,relation:{N:H.N,edgeCount:H.E.reduce((s,a)=>s+a.length,0),rootCount:H.roots.length}});
}
