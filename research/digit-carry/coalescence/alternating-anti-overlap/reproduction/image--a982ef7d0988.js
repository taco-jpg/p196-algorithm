// Exact safety-masked half-image projection of the four-clock anti-overlap relay.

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

function project(H,which){
 let Q=[],ids=new Map,DT=[],DA=[];
 function sub(xs){let a=[...new Set(xs)].sort((a,b)=>a-b),k=a.join(",");if(!ids.has(k)){ids.set(k,Q.length);Q.push(a)}return ids.get(k)}
 sub(H.roots.map(([i,m])=>i*16+m));
 for(let i=0;i<Q.length;i++){let S=Q[i];DA.push(S.some(z=>H.A[z>>4].some(a=>!a.odd&&((a.m|(z&15))&H.full)===H.full))?1:0);
 DT.push(Array.from({length:19},(_,x)=>sub(S.flatMap(z=>H.E[z>>4].filter(e=>e[which]===x).map(e=>e[0]*16+((z&15)|e[3]))))));}
 return minMask({s:0,tr:DT,a:DA})
}
let z=strictAntiGuard([0,1,0,1],8,8,300000),H=halfRelation(z,[0,1,0,1],8,8),A=H.A.flat();
if(A.some(z=>z.odd))throw Error("odd source anti-half gate exists");
let S=project(H,1),D=project(H,2);console.log("source/image",S.a.length,D.a.length);
let accepted=D.a.map((a,i)=>a?i:-1).filter(i=>i>=0),L=new Set(accepted),c=true;while(c){c=false;for(let i=0;i<D.a.length;i++)if(!L.has(i)&&D.tr[i].some(j=>L.has(j))){L.add(i);c=true}}
let E=D.tr.flatMap((row,i)=>L.has(i)?row.map((j,x)=>[i,x,j]).filter(z=>L.has(z[2])):[]);
console.log({states:D.a.length,live:L.size,accepted,E});
if(JSON.stringify(E)!==JSON.stringify([[0,8,2],[0,9,3],[0,10,4],[2,10,5],[4,1,5],[5,9,5]])||JSON.stringify(accepted)!==JSON.stringify([2,3,5]))throw Error("image shape differs");
console.log("PASS exact half-image [8], [9], [8,10]9*, [10,1]9*");
