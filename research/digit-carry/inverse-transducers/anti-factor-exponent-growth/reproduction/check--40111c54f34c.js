// Exact two-sided paired carry graph for large anti-factor overlap jumps.
// Source N=(Q-1)(Q+E+1), Q=10^k, 0<E<Q, k>=3.
// Source decimal digits: 1 | (E-1)_k | complement(E)_k.
// Outer source q0=10-E_units; true odd center=2*(E-1)_units.
// Pair relation retains both subtraction-borrow ends from E-1.
// Target raw inverse families and finite actual clocks derived in README.
// No bound on k, no time-width approximation; finite cases from actual q0 bound.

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

function termMacro(S,c,G,want){let states=[{c,extra:null}];for(let t=0;t<G.length;t++){let N=[],p=S[t],l=Math.floor(p/20),h=Math.floor(p/10)%2,d=p%10;for(let z of states){if(z.extra===null){let x=z.c+l;if(Math.floor(x/10)!==h)continue;if(G[t])N.push({extra:d+x%10});else N.push({c:2*(x%10),extra:null})}else{if(G[t])throw Error("too many G");for(let[p2,y]of op(p,z.extra,0))if(Math.floor(p2/20)===Math.floor(p2/10)%2)N.push({extra:y})}}states=N}return states.some(z=>(z.extra===null?z.c:z.extra)===want)}
function antiMacro(G,a,ht,B,qt1,want=B,cap=300000){
let root=G.map(g=>g?11:0),first=tempEdge(root,a,G).filter(z=>z[0]===ht).map(z=>z[1]),Q=[],ids=new Map(),E=[],R=[];
if(!first.length)return {skip:true};
function id(S){let k=S.join(",");if(!ids.has(k)){ids.set(k,Q.length);Q.push(S)}return ids.get(k)}
let starts=first.map(id);for(let i=0;i<Q.length;i++){if(Q.length>cap)return{qcap:Q.length};let es=[];for(let x=0;x<=18;x++)for(let[y,S]of tempEdge(Q[i],x,G))if(y===qt1||y===B){let j=id(S);es.push([j,x,y]);if(!R[j])R[j]=[];R[j].push([i,x,y])}E.push(es)}
let ends=Q.map((S,i)=>termMacro(S,18-2*a,G,want)?i:-1).filter(i=>i>=0),V=[],keys=new Map(),P=[],acc=[],parents=[];
function v(l,h){let k=l*Q.length+h;if(!keys.has(k)){keys.set(k,V.length);V.push([l,h])}return keys.get(k)}
let roots=[];for(let l of starts)for(let h of ends)for(let e of E[l])if(e[2]===qt1)for(let f of R[h]||[])if(f[2]===B&&e[1]+f[1]===18){let k=v(e[0],f[0]);roots.push([k,l,h,e[1],f[1]]);if(!parents[k])parents[k]={root:roots[roots.length-1]}}
for(let i=0;i<V.length;i++){if(V.length>cap)return{pcap:V.length};let[l,h]=V[i],es=[];if(l===h)acc.push([i,null]);for(let e of E[l])if(e[2]===B&&e[0]===h&&e[1]===9)acc.push([i,9]);for(let e of E[l])if(e[2]===B)for(let f of R[h]||[])if(f[2]===B&&e[1]+f[1]===18){let j=v(e[0],f[0]);es.push([j,e[1],f[1]]);if(!parents[j])parents[j]={prev:i,x:e[1],y:f[1]}}P.push(es)}
let back=Array.from({length:V.length},()=>[]);for(let i=0;i<P.length;i++)for(let e of P[i])back[e[0]].push(i);let live=new Set(acc.map(z=>z[0])),Z=[...live];for(let i=0;i<Z.length;i++)for(let j of back[Z[i]])if(!live.has(j)){live.add(j);Z.push(j)}
let recur=new Set(live),chg=true;while(chg){chg=false;for(let i of recur)if(!P[i].some(e=>recur.has(e[0]))){recur.delete(i);chg=true}}
function path(k,mid){let L=[],R=[];for(;;){let p=parents[k];if(p.root){L.push(p.root[3]);R.push(p.root[4]);break}L.push(p.x);R.push(p.y);k=p.prev}return[a,...L.reverse(),...(mid===null?[]:[mid]),...R]}
return{qN:Q.length,qE:E.reduce((s,a)=>s+a.length,0),ends:ends.length,pN:V.length,pE:P.reduce((s,a)=>s+a.length,0),acc:acc.length,live:live.size,recur:recur.size,sample:acc.slice(0,5).map(z=>path(z[0],z[1])),Q,E,V,P,roots,accept:acc,parents,liveIds:[...live]}
}

function pairRel(){
let A=Array.from({length:4},()=>Array.from({length:19},()=>Array.from({length:19},()=>[])));
for(let bl=0;bl<2;bl++)for(let br=0;br<2;br++)for(let eL=0;eL<=9;eL++)for(let iL=0;iL<2;iL++){let dL=(eL-iL+10)%10;if(+(eL<iL)!==bl)continue;for(let eR=0;eR<=9;eR++){let dR=(eR-br+10)%10,oR=+(eR<br),x=9+dL-eR,y=9+dR-eL;A[2*bl+br][x][y].push([2*iL+oR,eL,eR])}}
return A}
function borrowMacro(G,a,ht,B,qt1,want=B,cap=300000){
let root=G.map(g=>g?11:0),first=tempEdge(root,a,G).filter(z=>z[0]===ht).map(z=>z[1]),Q=[],ids=new Map(),E=[],R=[];
if(!first.length)return {skip:true};
function id(S){let k=S.join(",");if(!ids.has(k)){ids.set(k,Q.length);Q.push(S)}return ids.get(k)}
let starts=first.map(id);for(let i=0;i<Q.length;i++){if(Q.length>cap)return{qcap:Q.length};let es=[];for(let x=0;x<=18;x++)for(let[y,S]of tempEdge(Q[i],x,G))if(y===qt1||y===B){let j=id(S);es.push([j,x,y]);if(!R[j])R[j]=[];R[j].push([i,x,y])}E.push(es)}
let ends=Q.map((S,i)=>termMacro(S,18-2*(a===10?0:a),G,want)?i:-1).filter(i=>i>=0),V=[],keys=new Map(),P=[],acc=[],parents=[],rel=pairRel(); // a10 center18, others 18−2a
function v(l,h,b){let k=(l*Q.length+h)*4+b;if(!keys.has(k)){keys.set(k,V.length);V.push([l,h,b])}return keys.get(k)}
let roots=[],b0=a===10?1:0;for(let l of starts)for(let h of ends)for(let e of E[l])if(e[2]===qt1)for(let f of R[h]||[])if(f[2]===B)for(let [b,x,y]of rel[b0][e[1]][f[1]]){let k=v(e[0],f[0],b);roots.push([k,l,h,e[1],f[1],x,y]);if(!parents[k])parents[k]={root:roots[roots.length-1]}}
for(let i=0;i<V.length;i++){if(V.length>cap)return{pcap:V.length};let[l,h,b]=V[i],es=[],bl=b>>1,br=b&1;if(l===h&&bl===br)acc.push([i,null]);for(let e of E[l])if(e[2]===B&&e[0]===h)for(let z=0;z<=9;z++){let d=(z-br+10)%10;if(+(z<br)===bl&&e[1]===9+d-z){acc.push([i,z]);break}}
for(let e of E[l])if(e[2]===B)for(let f of R[h]||[])if(f[2]===B)for(let [b2,x,y]of rel[b][e[1]][f[1]]){let j=v(e[0],f[0],b2);es.push([j,e[1],f[1],x,y]);if(!parents[j])parents[j]={prev:i,x:e[1],y:f[1],dL:x,dR:y}}P.push(es)}
let back=Array.from({length:V.length},()=>[]);for(let i=0;i<P.length;i++)for(let e of P[i])back[e[0]].push(i);let live=new Set(acc.map(z=>z[0])),Z=[...live];for(let i=0;i<Z.length;i++)for(let j of back[Z[i]])if(!live.has(j)){live.add(j);Z.push(j)}
let recur=new Set(live),chg=true;while(chg){chg=false;for(let i of recur)if(!P[i].some(e=>recur.has(e[0]))){recur.delete(i);chg=true}}
function path(k,mid){let L=[],R=[];for(;;){let p=parents[k];if(p.root){L.push(p.root[5]);R.push(p.root[6]);break}L.push(p.dL);R.push(p.dR);k=p.prev}return [...L.reverse(),...(mid===null?[]:[mid]),...R,10-a].join("")}
return{qN:Q.length,qE:E.reduce((s,a)=>s+a.length,0),ends:ends.length,pN:V.length,pE:P.reduce((s,a)=>s+a.length,0),acc:acc.length,live:live.size,recur:recur.size,sample:acc.slice(0,5).map(z=>path(z[0],z[1])),Q,E,V,P,roots,accept:acc,parents,liveIds:[...live]}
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

let stats={cases:0,pN:0,pE:0,caps:0,max:0};
for(let r=0;r<=4;r++)for(let s=0;s<=3;s++){
  let G=[...Array(r).fill(0),1,...Array(s).fill(0)];
  for(let a=1;a<=10;a++){
    let possible=[...new Set(tempEdge(G.map(g=>g?11:0),a,G).map(z=>z[0]))].filter(x=>x>=1&&x<=9);
    for(let ht of possible)for(let B of [9,18]){
      if(B===18&&ht===9)continue;
      let z=directPair(G,a,ht,B,B-ht,B,100000);
      stats.cases++;if(z.cap)throw Error("uncompleted graph");
      stats.pN+=z.pN;stats.pE+=z.pE;stats.max=Math.max(stats.max,z.pN);
      if(z.acc)throw Error("accepted minus graph");
    }
  }
}
console.log("minus",stats);
if(stats.cases!==160||stats.pN!==1325||stats.pE!==1102||stats.max!==68)throw Error("incorrect minus totals");
stats={cases:0,pN:0,pE:0,caps:0,max:0};
for(let r=0;r<=4;r++){
  let G=Array(r).fill(0);
  for(let a=1;a<=10;a++){
    let possible=[...new Set(tempEdge(G.map(g=>g?11:0),a,G).map(z=>z[0]))].filter(x=>x>=10&&x<=18&&x!==11);
    for(let ht of possible){
      let z=directPair(G,a,ht,0,0,0,100000);
      stats.cases++;if(z.cap)throw Error("uncompleted graph");
      stats.pN+=z.pN;stats.pE+=z.pE;stats.max=Math.max(stats.max,z.pN);
      if(z.acc)throw Error("accepted plus graph");
    }
  }
}
console.log("plus",stats);
if(stats.cases!==28||stats.pN!==0||stats.pE!==0)throw Error("incorrect plus totals");
console.log("PASS all two-sided target graphs");
