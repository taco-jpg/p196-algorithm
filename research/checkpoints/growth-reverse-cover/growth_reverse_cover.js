// Growth checkpoint exact graph / backward-language prototype.
// Pair alphabet 0..9 equal, 10=(0,9),11=(9,0); center none=10.
// Clock-specific port state g=0: 4 started+init, g=1:40 started+init.
// Every transition is unchanged original Transition/emit.
// Do not infer closure from bounded products or protected examples.
const label=(a,b)=>a===b?a:a===0&&b===9?10:a===9&&b===0?11:-1;
function fields(g,s){if(s===(g?40:4))return [0,g,g?1:-1,false];return g?[Math.floor(s/20),Math.floor(s/10)%2,s%10,true]:[Math.floor(s/2),s%2,-1,true]}
function next(g,s,q,b){let[l,v,d,st]=fields(g,s);if(q<0||q>18||(!st&&!q)||Math.floor((q+b)/10)!==v)return null;let u=Math.floor((q+l)/10);return [g?20*u+10*b+(q+b)%10:2*u+b,(q+l)%10+(g?d:(q+b)%10),label(q-9*v,q-9*u)]}
function term(g,s,c){let[l,v,d,st]=fields(g,s);return(st||c>0)&&(c===null?l===v:c<=18&&c%2===0&&Math.floor((c+l)/10)===v)}
function extra(g,s,c){let[l,v,d]=fields(g,s);return g&&c!==null?(c+l)%10+d:null}
function center(g,s,c){let[l,v,d]=fields(g,s);return g?(c===null?2*d:null):(c===null?null:2*((c+l)%10))}
function graph(h,mode=-1,cap=1e9){
 const bad=mode>=0,gs=Array.from({length:h+1},(_,j)=>j===0||j===h&&mode!==0?1:0),base=gs.map(g=>g?40:4),mult=[1];
 for(let j=1;j<=h;j++)mult.push(mult[j-1]*base[j-1]);
 let init=base.reduce((a,b)=>a*b,1),local=gs.map((g,j)=>Array.from({length:base[j]+1},(_,s)=>Array.from({length:19},(_,q)=>[0,1].map(b=>next(g,s,q,b)).filter(Boolean))));
 let ids=new Int32Array(init+1);ids.fill(-1);ids[init]=0;
 let nodes=[init],offs=[0],edges=[],ends=[],endOff=[0],mask=[];
 function decode(v){return v===init?base:base.map((b,j)=>Math.floor(v/mult[j])%b)}
 function get(v){let u=ids[v];if(u<0){u=nodes.length;ids[v]=u;nodes.push(v)}return u}
 const good=(s,q)=>mode===0?q<=9:mode===1?(fields(1,s)[3]?q===0||q===11:q===11):true;
 function terminal(ps){
  let r=[],M=0;
  for(let c0 of [null,0,2,4,6,8,10,12,14,16,18]){
   if(!term(1,ps[0],c0))continue;
   let sc=c0===null?10:c0-9*fields(1,ps[0])[1],x=extra(1,ps[0],c0),c=center(1,ps[0],c0),y=12;
   for(let j=1;j<=h;j++){
    let g=gs[j],s=ps[j],u=s,z=null;
    if(x!==null){if(j===h&&!good(s,x))break;let l=fields(g,s)[0],b=Math.floor((x+l)/10),tr=next(g,s,x,b);if(!tr)break;u=tr[0];z=tr[1];if(j===h)y=tr[2]}
    if(!term(g,u,c))break;
    if(j===h){if(bad){if(c===null||(mode===0?c<=9:c===0||c===11))M|=1<<sc}
      else{let tc=c===null?10:c-9*fields(g,u)[1];r.push(sc*143+y*11+tc)}break}
    let t=extra(g,u,c);if(z!==null&&t!==null)break;x=z??t;c=center(g,u,c)
   }
  }
  return bad?M:[...new Set(r)]
 }
 for(let n=0;n<nodes.length;n++){
   if(nodes.length>cap)return{full:false,n:nodes.length,done:n};
   let ps=decode(nodes[n]),res=[];
   function go(j,q,v,x){
     if(j===h&&!good(ps[j],q))return;
     for(let[u,out,y]of local[j][ps[j]][q]){let w=v+u*mult[j],xx=j===0?y:x;if(j===h){let to=get(w);res.push(bad?to*16+xx:to*256+xx*16+y)}else go(j+1,out,w,xx)}
   }
   for(let q=0;q<19;q++)go(0,q,0,0);
   res.sort((a,b)=>a-b);let last=-1;for(let v of res)if(v!==last){edges.push(v);last=v}
   offs.push(edges.length);let t=terminal(ps);if(bad)mask.push(t);else{ends.push(...t);endOff.push(ends.length)}
 }
 return bad?{h,mode,offs,edges,mask,starts:[0],full:true}:{h,gs,base,mult,init,nodes,offs,edges,ends,endOff,full:true}
}
function coacc(N){
 let n=N.mask.length,E=N.edges.length,ro=new Int32Array(n+1);
 for(let e of N.edges)ro[(e>>4)+1]++;for(let i=1;i<=n;i++)ro[i]+=ro[i-1];
 let r=new Int32Array(E),pos=ro.slice();
 for(let i=0;i<n;i++)for(let k=N.offs[i];k<N.offs[i+1];k++)r[pos[N.edges[k]>>4]++]=i;
 let live=new Uint8Array(n),Q=[];for(let i=0;i<n;i++)if(N.mask[i]){live[i]=1;Q.push(i)}
 for(let j=0;j<Q.length;j++){let v=Q[j];for(let k=ro[v];k<ro[v+1];k++){let u=r[k];if(!live[u]){live[u]=1;Q.push(u)}}}
 let mp=new Int32Array(n);mp.fill(-1);let mask=[],offs=[0],edges=[];
 for(let i=0;i<n;i++)if(live[i]){mp[i]=mask.length;mask.push(N.mask[i])}
 for(let i=0;i<n;i++)if(live[i]){for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k],v=mp[e>>4];if(v>=0)edges.push(v*16+(e&15))}offs.push(edges.length)}
 return{mask,offs,edges,starts:N.starts.map(x=>mp[x]).filter(x=>x>=0)}
}
function union(Ns){let mask=[],offs=[0],edges=[],starts=[];for(let N of Ns){let o=mask.length;for(let s of N.starts)starts.push(s+o);mask.push(...N.mask);for(let i=0;i<N.mask.length;i++){for(let k=N.offs[i];k<N.offs[i+1];k++)edges.push(N.edges[k]+16*o);offs.push(edges.length)}}return{mask,offs,edges,starts}}
function bisim(N){
 let n=N.mask.length,p=new Int32Array(n),P=new Map;
 for(let i=0;i<n;i++){let m=N.mask[i];if(!P.has(m))P.set(m,P.size);p[i]=P.get(m)}
 let rounds=[];
 while(true){let mp=new Map,q=new Int32Array(n);for(let i=0;i<n;i++){let v=[];for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];v.push(p[e>>4]*16+(e&15))}v.sort((a,b)=>a-b);let sig=p[i]+":"+[...new Set(v)].join(",");if(!mp.has(sig))mp.set(sig,mp.size);q[i]=mp.get(sig)}rounds.push(mp.size);p=q;if(mp.size===P.size){P=mp;break}P=mp}
 let reps=new Int32Array(P.size);for(let i=0;i<n;i++)reps[p[i]]=i;let mask=[],offs=[0],edges=[];
 for(let c=0;c<P.size;c++){let i=reps[c];mask.push(N.mask[i]);let es=[];for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];es.push(p[e>>4]*16+(e&15))}es.sort((a,b)=>a-b);edges.push(...new Set(es));offs.push(edges.length)}
 return{mask,offs,edges,starts:[...new Set(N.starts.map(s=>p[s]))],rounds}
}
function det(N,cap=100000){
 let start=[...new Set(N.starts)].sort((a,b)=>a-b),ids=new Map([[start.join(","),0]]),sets=[start],mask=[],tr=[];
 for(let i=0;i<sets.length;i++){if(sets.length>cap)return{full:false,n:sets.length,done:i};let m=0,os=Array.from({length:12},()=>new Set);
 for(let u of sets[i]){m|=N.mask[u];for(let k=N.offs[u];k<N.offs[u+1];k++){let e=N.edges[k];os[e&15].add(e>>4)}}mask.push(m);
 for(let a=0;a<12;a++){let v=[...os[a]].sort((a,b)=>a-b),key=v.join(","),to=ids.get(key);if(to===undefined){to=sets.length;ids.set(key,to);sets.push(v)}tr.push(to)}}
 return{full:true,mask,tr,start:0}
}
function minimize(D){
 let n=D.mask.length,p=new Int32Array(n),P=new Map;
 for(let i=0;i<n;i++){let m=D.mask[i];if(!P.has(m))P.set(m,P.size);p[i]=P.get(m)}
 while(true){let mp=new Map,q=new Int32Array(n);for(let i=0;i<n;i++){let k=p[i]+":";for(let a=0;a<12;a++)k+=p[D.tr[i*12+a]]+",";if(!mp.has(k))mp.set(k,mp.size);q[i]=mp.get(k)}p=q;if(mp.size===P.size){P=mp;break}P=mp}
 let reps=new Int32Array(P.size);for(let i=0;i<n;i++)reps[p[i]]=i;let mask=[],tr=[];for(let c=0;c<P.size;c++){let i=reps[c];mask.push(D.mask[i]);for(let a=0;a<12;a++)tr.push(p[D.tr[i*12+a]])}
 return{mask,tr,start:p[D.start]}
}
function pre(G,D,cap=500000){
 let n=D.mask.length,dead=new Uint8Array(n);for(let i=0;i<n;i++)if(!D.mask[i]&&D.tr.slice(12*i,12*i+12).every(v=>v===i))dead[i]=1;
 let ids=new Map([[D.start,0]]),nodes=[D.start],offs=[0],edges=[],mask=[];
 function get(k){let id=ids.get(k);if(id===undefined){id=nodes.length;ids.set(k,id);nodes.push(k)}return id}
 for(let i=0;i<nodes.length;i++){if(nodes.length>cap)return{full:false,n:nodes.length,done:i,e:edges.length};let v=Math.floor(nodes[i]/n),s=nodes[i]%n,m=0;
 for(let z=G.endOff[v];z<G.endOff[v+1];z++){let r=G.ends[z],c0=Math.floor(r/143),y=Math.floor(r/11)%13,c1=r%11,ss=y===12?s:D.tr[s*12+y];if((D.mask[ss]>>c1)&1)m|=1<<c0}mask.push(m);
 let es=[];for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k],to=e>>8,x=(e>>4)&15,y=e&15,u=D.tr[s*12+y];if(!dead[u])es.push(get(to*n+u)*16+x)}
 es.sort((a,b)=>a-b);edges.push(...new Set(es));offs.push(edges.length)}
 return{full:true,mask,offs,edges,starts:[0]}
}
function dfaNFA(D){let offs=[0],edges=[];for(let i=0;i<D.mask.length;i++){for(let a=0;a<12;a++)edges.push(D.tr[i*12+a]*16+a);offs.push(edges.length)}return{offs,edges,mask:D.mask,starts:[D.start]}}
function actualCheckpoints(T){let a=196n,b=a+BigInt(a.toString().split("").reverse().join("")),out=[];for(let t=0;t<T;t++){let c=b+BigInt(b.toString().split("").reverse().join(""));if(b.toString().length>a.toString().length&&t>=20){let K=(c/11n).toString(),L=K.length,x=[];if(c%11n)throw Error("not quotient");for(let i=0;i<Math.floor(L/2);i++){let z=label(+K[L-1-i],+K[i]);if(z<0)throw Error("shadow");x.push(z)}out.push({t,x,c:L%2?+K[Math.floor(L/2)]:10,K})}a=b;b=c}return out}
function dfaAccept(D,w){let s=D.start;for(let a of w.x)s=D.tr[s*12+a];return!!((D.mask[s]>>w.c)&1)}
function prefixWiden(N,words,keepMask=false){
 let colors=Array.from({length:N.mask.length},()=>[]),sets=new Map,cnt=0;
 function insert(S){S=[...new Set(S)].sort((a,b)=>a-b);let sig=S.join(",");if(!sets.has(sig)){let id=cnt++;sets.set(sig,id);for(let s of S)colors[s].push(id)}return S}
 let start=insert(N.starts);
 for(let w of words){let S=start;for(let a of w.x){let v=new Set;for(let i of S)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];if((e&15)===a)v.add(e>>4)}if(!v.size)break;S=insert(v)}}
 let P=new Map,part=new Int32Array(N.mask.length),mask=[],outs=[];
 for(let i=0;i<N.mask.length;i++){let sig=(keepMask?N.mask[i]+":":"")+colors[i].join(","),u=P.get(sig);if(u===undefined){u=P.size;P.set(sig,u);mask.push(0);outs.push([])}part[i]=u;mask[u]|=N.mask[i]}
 for(let i=0;i<N.mask.length;i++)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];outs[part[i]].push(part[e>>4]*16+(e&15))}
 let offs=[0],edges=[];for(let es of outs){es.sort((a,b)=>a-b);edges.push(...new Set(es));offs.push(edges.length)}
 return{mask,offs,edges,starts:[...new Set(N.starts.map(i=>part[i]))],contexts:cnt}
}
function dfaEq(D,E){let Q=[[D.start,E.start]],seen=new Set([D.start*E.mask.length+E.start]);for(let i=0;i<Q.length;i++){let[a,b]=Q[i];if(D.mask[a]!==E.mask[b])return false;for(let x=0;x<12;x++){let c=D.tr[a*12+x],d=E.tr[b*12+x],k=c*E.mask.length+d;if(!seen.has(k)){seen.add(k);Q.push([c,d])}}}return true}

function trimG(G){
 let n=G.nodes.length,ro=new Int32Array(n+1);for(let e of G.edges)ro[(e>>8)+1]++;for(let i=1;i<=n;i++)ro[i]+=ro[i-1];
 let r=new Int32Array(G.edges.length),p=ro.slice();for(let i=0;i<n;i++)for(let k=G.offs[i];k<G.offs[i+1];k++)r[p[G.edges[k]>>8]++]=i;
 let live=new Uint8Array(n),Q=[];for(let i=0;i<n;i++)if(G.endOff[i]<G.endOff[i+1]){live[i]=1;Q.push(i)}
 for(let j=0;j<Q.length;j++){let v=Q[j];for(let k=ro[v];k<ro[v+1];k++){let u=r[k];if(!live[u]){live[u]=1;Q.push(u)}}}
 let mp=new Int32Array(n);mp.fill(-1);let nodes=[],offs=[0],edges=[],ends=[],endOff=[0];
 for(let i=0;i<n;i++)if(live[i]){mp[i]=nodes.length;nodes.push(G.nodes[i])}
 for(let i=0;i<n;i++)if(live[i]){for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k],v=mp[e>>8];if(v>=0)edges.push(v*256+(e&255))}offs.push(edges.length);ends.push(...G.ends.slice(G.endOff[i],G.endOff[i+1]));endOff.push(ends.length)}
 return{...G,nodes,offs,edges,ends,endOff};
}
function mergeWith(G,part,m){
 let outs=Array.from({length:m},()=>[]),terms=Array.from({length:m},()=>[]),reps=[];
 for(let i=0;i<G.nodes.length;i++){let u=part[i];reps[u]=G.nodes[i];for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k];outs[u].push(part[e>>8]*256+(e&255))}for(let k=G.endOff[i];k<G.endOff[i+1];k++)terms[u].push(G.ends[k])}
 let offs=[0],edges=[],endOff=[0],ends=[];
 for(let i=0;i<m;i++){let es=outs[i];es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length);ends.push(...[...new Set(terms[i])]);endOff.push(ends.length)}
 return{...G,nodes:reps,offs,edges,ends,endOff};
}
function exactG(G){
 let n=G.nodes.length,p=new Int32Array(n),P=new Map;
 for(let i=0;i<n;i++){let s=G.ends.slice(G.endOff[i],G.endOff[i+1]).sort((a,b)=>a-b).join(",");if(!P.has(s))P.set(s,P.size);p[i]=P.get(s)}
 let rounds=[];
 while(true){let mp=new Map,q=new Int32Array(n);for(let i=0;i<n;i++){let es=[];for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k];es.push(p[e>>8]*256+(e&255))}es.sort((a,b)=>a-b);let sig=p[i]+":"+[...new Set(es)].join(",");if(!mp.has(sig))mp.set(sig,mp.size);q[i]=mp.get(sig)}p=q;rounds.push(mp.size);if(mp.size===P.size){P=mp;break}P=mp}
 return{...mergeWith(G,p,P.size),rounds};
}
function abstractG(G,mode){
 let h=G.h,part=new Int32Array(G.nodes.length),P=new Map;
 for(let i=0;i<G.nodes.length;i++){
   let ps=G.base.map((b,j)=>Math.floor(G.nodes[i]/G.mult[j])%b),s=i===0?"START":ps[0]+":"+ps[h]+":";
   if(i>0){for(let j=1;j<h;j++){let f=fields(0,ps[j]),l=f[0],v=f[1],m=mode&15;s+=m===0?"":m===1?l:m===2?v:m===3?l+v:m===4?(j===1||j===h-1?ps[j]:"*"):m===5?(j%2===0?ps[j]:"*"):m===6?(j%2===1?ps[j]:"*"):m===8?(j===1?ps[j]:l):m===9?(j===h-1?ps[j]:v):ps[j]}
   if(mode>=16)s+=":"+G.ends.slice(G.endOff[i],G.endOff[i+1]).sort((a,b)=>a-b).join(",")}
   if(!P.has(s))P.set(s,P.size);part[i]=P.get(s)}
 return mergeWith(G,part,P.size)
}

function preNFA(G,N,cap=500000){
 let n=N.mask.length,ids=new Map,nodes=[],offs=[0],edges=[],mask=[],starts=[];
 let by=Array.from({length:n},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<n;i++)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];by[i][e&15].push(e>>4)}
 function get(k){let v=ids.get(k);if(v===undefined){v=nodes.length;ids.set(k,v);nodes.push(k)}return v}
 for(let s of N.starts)starts.push(get(s));
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{full:false,n:nodes.length,done:i,e:edges.length};
  let v=Math.floor(nodes[i]/n),s=nodes[i]%n,m=0;
  for(let k=G.endOff[v];k<G.endOff[v+1];k++){let z=G.ends[k],c0=Math.floor(z/143),y=Math.floor(z/11)%13,c1=z%11;
    if(y===12?((N.mask[s]>>c1)&1):by[s][y].some(j=>((N.mask[j]>>c1)&1)))m|=1<<c0}
  mask.push(m);let es=[];
  for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k],to=e>>8,x=(e>>4)&15,y=e&15;for(let u of by[s][y])es.push(get(to*n+u)*16+x)}
  es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length);
 }
 return{full:true,mask,offs,edges,starts};
}

function suffixWiden(N,words,keepMask=true){
 let n=N.mask.length,rev=Array.from({length:n},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<n;i++)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];rev[e>>4][e&15].push(i)}
 let colors=Array.from({length:n},()=>[]),sets=new Map,cnt=0,maxReach=0;
 function ins(S){S=[...new Set(S)].sort((a,b)=>a-b);let sig=S.join(",");if(!sets.has(sig)){let id=cnt++;sets.set(sig,id);maxReach=Math.max(maxReach,S.length);for(let s of S)colors[s].push(id)}return S}
 let starts=Array.from({length:11},(_,c)=>ins(Array.from({length:n},(_,i)=>i).filter(i=>(N.mask[i]>>c)&1)));
 for(let w of words){let S=starts[w.c];for(let j=w.x.length-1;j>=0;j--){let a=w.x[j],V=new Set;for(let i of S)for(let u of rev[i][a])V.add(u);if(!V.size)break;S=ins([...V])}}
 let P=new Map,part=new Int32Array(n),mask=[],outs=[];
 for(let i=0;i<n;i++){let sig=(keepMask?N.mask[i]+":":"")+colors[i].join(","),u=P.get(sig);if(u===undefined){u=P.size;P.set(sig,u);mask.push(0);outs.push([])}part[i]=u;mask[u]|=N.mask[i]}
 for(let i=0;i<n;i++)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];outs[part[i]].push(part[e>>4]*16+(e&15))}
 let offs=[0],edges=[];for(let es of outs){es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length)}
 return{mask,offs,edges,starts:[...new Set(N.starts.map(i=>part[i]))],contexts:cnt,maxReach}
}

function simulate(N){
 let n=N.mask.length,by=Array.from({length:n},()=>Array.from({length:12},()=>[])),labs=new Int32Array(n);
 for(let i=0;i<n;i++)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];by[i][e&15].push(e>>4);labs[i]|=1<<(e&15)}
 let rel=new Uint8Array(n*n),count=0;for(let a=0;a<n;a++)for(let b=0;b<n;b++)if((N.mask[a]&~N.mask[b])===0&&(labs[a]&~labs[b])===0){rel[a*n+b]=1;count++}
 let rounds=[count],change=true;
 while(change){change=false;for(let a=0;a<n;a++)for(let b=0;b<n;b++){if(a===b||!rel[a*n+b])continue;let ok=true;
  outer:for(let x=0;x<12;x++)for(let u of by[a][x]){let good=false;for(let v of by[b][x])if(rel[u*n+v]){good=true;break}if(!good){ok=false;break outer}}
  if(!ok){rel[a*n+b]=0;count--;change=true}}
 rounds.push(count)}
 let part=new Int32Array(n);part.fill(-1);let reps=[];
 for(let i=0;i<n;i++)if(part[i]<0){let p=reps.length;reps.push(i);part[i]=p;for(let j=i+1;j<n;j++)if(rel[i*n+j]&&rel[j*n+i])part[j]=p}
 function reduce(S){S=[...new Set(S.map(x=>part[x]))];return S.filter(a=>!S.some(b=>a!==b&&rel[reps[a]*n+reps[b]]))}
 let mask=[],offs=[0],edges=[],outs=Array.from({length:reps.length},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<n;i++)for(let x=0;x<12;x++)for(let u of by[i][x])outs[part[i]][x].push(u);
 for(let i=0;i<reps.length;i++){mask.push(N.mask[reps[i]]);for(let x=0;x<12;x++)for(let u of reduce(outs[i][x]))edges.push(u*16+x);offs.push(edges.length)}
 let M={mask,offs,edges,starts:reduce(N.starts)};
 // remove now-unreachable states
 let vis=new Uint8Array(mask.length),Q=[];for(let x of M.starts)if(!vis[x]){vis[x]=1;Q.push(x)}
 for(let i=0;i<Q.length;i++)for(let k=offs[Q[i]];k<offs[Q[i]+1];k++){let v=edges[k]>>4;if(!vis[v]){vis[v]=1;Q.push(v)}}
 let mp=new Int32Array(mask.length);mp.fill(-1);let m=[],o=[0],e=[];
 for(let i=0;i<mask.length;i++)if(vis[i]){mp[i]=m.length;m.push(mask[i])}
 for(let i=0;i<mask.length;i++)if(vis[i]){for(let k=offs[i];k<offs[i+1];k++)e.push(mp[edges[k]>>4]*16+(edges[k]&15));o.push(e.length)}
 return{mask:m,offs:o,edges:e,starts:M.starts.map(i=>mp[i]),rounds,mutual:reps.length};
}

function coarsenD(D,depth){
 let n=D.mask.length,part=new Int32Array(n),P=new Map,dead=new Uint8Array(n);
 for(let i=0;i<n;i++){dead[i]=!D.mask[i]&&D.tr.slice(12*i,12*i+12).every(v=>v===i)?1:0;let sig=D.mask[i]+":"+dead[i];if(!P.has(sig))P.set(sig,P.size);part[i]=P.get(sig)}
 for(let t=0;t<depth;t++){let mp=new Map,q=new Int32Array(n);for(let i=0;i<n;i++){let sig=part[i]+":";for(let a=0;a<12;a++)sig+=part[D.tr[i*12+a]]+",";if(!mp.has(sig))mp.set(sig,mp.size);q[i]=mp.get(sig)}part=q;if(mp.size===P.size){P=mp;break}P=mp}
 let cn=P.size,mask=new Int32Array(cn),deadC=new Uint8Array(cn),tr=Array.from({length:cn},()=>Array.from({length:12},()=>new Set));
 for(let i=0;i<n;i++){let c=part[i];mask[c]|=D.mask[i];deadC[c]=dead[i];for(let a=0;a<12;a++){let u=D.tr[i*12+a];if(!dead[u])tr[c][a].add(part[u])}}
 return{part,mask,deadC,tr:tr.map(xs=>xs.map(s=>[...s])),cn,dead};
}
function preHybrid(G,D,words,depth=0,cap=400000){
 let n=D.mask.length,B=coarsenD(D,depth),{part:dpart,cn,dead}=B,ids=new Map,keys=[],colors=[],contexts=new Map,cnt=0,maxReach=0;
 function get(k){let id=ids.get(k);if(id===undefined){id=keys.length;ids.set(k,id);keys.push(k);colors.push([])}return id}
 function ins(S){let a=[...new Set(S.map(get))].sort((a,b)=>a-b),sig=a.join(",");if(!contexts.has(sig)){let id=cnt++;contexts.set(sig,id);maxReach=Math.max(maxReach,a.length);for(let x of a)colors[x].push(id)}return a}
 let R=ins([D.start]);
 for(let w of words){let S=R;for(let a of w.x){let V=new Set;for(let i of S){let k0=keys[i],v=Math.floor(k0/n),s=k0%n;for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k];if(((e>>4)&15)!==a)continue;let u=D.tr[s*12+(e&15)];if(!dead[u])V.add((e>>8)*n+u)}}if(!V.size)break;S=ins([...V]);if(keys.length>cap)return{full:false,known:keys.length}}}
 let P=new Map,part=new Int32Array(keys.length),mask=[],outs=[],Umap=new Map,Ukeys=[];
 for(let i=0;i<keys.length;i++){let sig=colors[i].join(","),u=P.get(sig);if(u===undefined){u=P.size;P.set(sig,u);mask.push(0);outs.push([])}part[i]=u}
 let cN=P.size;
 function getU(k){let u=Umap.get(k);if(u===undefined){u=cN+Ukeys.length;Umap.set(k,u);Ukeys.push(k);mask.push(0);outs.push([])}return u}
 for(let i=0;i<keys.length;i++){let k0=keys[i],v=Math.floor(k0/n),s=k0%n,p=part[i];
  for(let k=G.endOff[v];k<G.endOff[v+1];k++){let z=G.ends[k],c0=Math.floor(z/143),y=Math.floor(z/11)%13,c1=z%11,u=y===12?s:D.tr[s*12+y];if((D.mask[u]>>c1)&1)mask[p]|=1<<c0}
  for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k],to=e>>8,x=(e>>4)&15,y=e&15,u=D.tr[s*12+y];if(dead[u])continue;let id=ids.get(to*n+u),v2=id===undefined?getU(to*cn+dpart[u]):part[id];outs[p].push(v2*16+x)}
 }
 for(let i=0;i<Ukeys.length;i++){
  if(Ukeys.length>cap)return{full:false,unknown:Ukeys.length,known:keys.length,classes:cn};
  let k0=Ukeys[i],v=Math.floor(k0/cn),s=k0%cn,p=cN+i;
  for(let k=G.endOff[v];k<G.endOff[v+1];k++){let z=G.ends[k],c0=Math.floor(z/143),y=Math.floor(z/11)%13,c1=z%11;if(y===12?((B.mask[s]>>c1)&1):B.tr[s][y].some(u=>(B.mask[u]>>c1)&1))mask[p]|=1<<c0}
  for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k],to=e>>8,x=(e>>4)&15,y=e&15;for(let u of B.tr[s][y])outs[p].push(getU(to*cn+u)*16+x)}
 }
 let offs=[0],edges=[];for(let es of outs){es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length)}
 return{full:true,mask,offs,edges,starts:[part[ids.get(D.start)]],known:keys.length,knownClasses:cN,unknown:Ukeys.length,classes:cn,contexts:cnt,maxReach}
}

function trie(words){
 let T=[{a:new Map,ends:[]}];
 for(let w of words){let j=0;for(let x of w.x){let u=T[j].a.get(x);if(u===undefined){u=T.length;T[j].a.set(x,u);T.push({a:new Map,ends:[]})}j=u}T[j].ends.push([w.c,w.t])}
 return T;
}
function byLabel(N){
 let by=Array.from({length:N.mask.length},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<N.mask.length;i++)for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];by[i][e&15].push(e>>4)}
 return by;
}
function prefixSupport(N,T){
 let by=byLabel(N),colors=Array.from({length:N.mask.length},()=>[]),Q=[[0,N.starts]],bad=[],work=0;
 for(let i=0;i<Q.length;i++){let [j,S]=Q[i];S=[...new Set(S)];let m=0;for(let s of S){colors[s].push(j);m|=N.mask[s]}work+=S.length;
   for(let[c,t]of T[j].ends)if(m>>c&1)bad.push(t);
   for(let[a,u]of T[j].a){let V=new Set;for(let s of S)for(let v of by[s][a])V.add(v);if(V.size)Q.push([u,[...V]])}
 }
 return{colors:colors.map(x=>x.sort((a,b)=>a-b).join(",")),bad,work};
}
function preSupported(G,N,T,cap=500000){
 let n=N.mask.length,by=byLabel(N),ids=new Map,keys=[],colors=[],bad=[],work=0;
 function get(k){let v=ids.get(k);if(v===undefined){v=keys.length;ids.set(k,v);keys.push(k);colors.push([])}return v}
 let starts=N.starts.map(get),Q=[[0,starts]];
 function termMask(k0){let v=Math.floor(k0/n),s=k0%n,m=0;
  for(let k=G.endOff[v];k<G.endOff[v+1];k++){let z=G.ends[k],c0=Math.floor(z/143),y=Math.floor(z/11)%13,c1=z%11;if(y===12?((N.mask[s]>>c1)&1):by[s][y].some(u=>(N.mask[u]>>c1)&1))m|=1<<c0}return m}
 for(let i=0;i<Q.length;i++){
   let[j,S]=Q[i];S=[...new Set(S)];work+=S.length;let m=0;
   for(let id of S){colors[id].push(j);if(T[j].ends.length)m|=termMask(keys[id])}
   for(let[c,t]of T[j].ends)if(m>>c&1)bad.push(t);
   for(let[a,u]of T[j].a){
    let V=new Set;
    for(let id of S){let k0=keys[id],v=Math.floor(k0/n),s=k0%n;for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k];if(((e>>4)&15)!==a)continue;for(let q of by[s][e&15])V.add((e>>8)*n+q)}}
    if(V.size)Q.push([u,[...V].map(get)]);if(keys.length>cap)return{full:false,n:keys.length,work}
   }
 }
 let top=keys.length,mask=[],offs=[0],edges=[];
 for(let i=0;i<keys.length;i++){let k0=keys[i],v=Math.floor(k0/n),s=k0%n,es=[];mask.push(termMask(k0));
  for(let k=G.offs[v];k<G.offs[v+1];k++){let e=G.edges[k],to=e>>8,x=(e>>4)&15,y=e&15;for(let u of by[s][y])es.push((ids.get(to*n+u)??top)*16+x)}
  es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length)}
 colors.push([]);mask.push(2047);for(let a=0;a<12;a++)edges.push(top*16+a);offs.push(edges.length);
 return{full:true,mask,offs,edges,starts,colors:colors.map(x=>x.sort((a,b)=>a-b).join(",")),bad,work,known:top}
}
function unionColored(Ns){
 let sigs=[...new Set(Ns.flatMap(N=>N.colors))].sort(),P=new Map(sigs.map((s,i)=>[s,i])),mask=Array(sigs.length).fill(0),outs=Array.from({length:sigs.length},()=>[]),starts=[];
 for(let N of Ns){let part=N.colors.map(x=>P.get(x));for(let s of N.starts)starts.push(part[s]);for(let i=0;i<N.mask.length;i++){let p=part[i];mask[p]|=N.mask[i];for(let k=N.offs[i];k<N.offs[i+1];k++){let e=N.edges[k];outs[p].push(part[e>>4]*16+(e&15))}}}
 let offs=[0],edges=[];for(let es of outs){es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length)}
 return{mask,offs,edges,starts:[...new Set(starts)].sort((a,b)=>a-b),colors:sigs};
}
function sameNFA(A,B){return JSON.stringify(A.colors)===JSON.stringify(B.colors)&&JSON.stringify(A.mask)===JSON.stringify(B.mask)&&JSON.stringify(A.starts)===JSON.stringify(B.starts)&&JSON.stringify(A.offs)===JSON.stringify(B.offs)&&JSON.stringify(A.edges)===JSON.stringify(B.edges)}

function witnessBit(N,D,state,c,minPairs=5,cap=1000000){
 let n=D.mask.length,base=minPairs+1,ids=new Map,queue=[],pred=[],lab=[];
 function put(v,s,k,par,a){let key=(v*n+s)*base+k;let id=ids.get(key);if(id===undefined){id=queue.length;ids.set(key,id);queue.push(key);pred.push(par);lab.push(a)}return id}
 for(let v of N.starts)put(v,D.start,0,-1,-1);
 for(let i=0;i<queue.length;i++){
  if(queue.length>cap)return{cap:queue.length,done:i};
  let k=queue[i]%base,z=Math.floor(queue[i]/base),v=Math.floor(z/n),s=z%n;
  if(k===minPairs&&s===state&&((N.mask[v]>>c)&1)){
    let x=[],j=i;while(pred[j]>=0){x.push(lab[j]);j=pred[j]}x.reverse();return{x,c,n:queue.length,done:i+1};
  }
  for(let t=N.offs[v];t<N.offs[v+1];t++){let e=N.edges[t],a=e&15;put(e>>4,D.tr[s*12+a],Math.min(minPairs,k+1),i,a)}
 }
 return{empty:true,n:queue.length};
}
function readState(D,x){let s=D.start;for(let a of x)s=D.tr[s*12+a];return s}
function numericWord(w){let a=[],b=[];for(let x of w.x){a.push(x<10?x:x===10?0:9);b.push(x<10?x:x===10?9:0)}return b.join("")+(w.c===10?"":w.c)+a.reverse().join("")}
function numericNext(K){let n=11n*BigInt(K);return ((n+BigInt(n.toString().split("").reverse().join("")))/11n).toString()}

function witnessResidue(N,D,state,c,modResidue,exactPairs=null,minPairs=5,cap=1000000){
 let n=D.mask.length,base=(exactPairs??minPairs)+1,ids=new Map,queue=[],pred=[],lab=[];
 function put(v,s,k,r,par,a){let key=((v*n+s)*base+k)*9+r,id=ids.get(key);if(id===undefined){id=queue.length;ids.set(key,id);queue.push(key);pred.push(par);lab.push(a)}}
 for(let v of N.starts)put(v,D.start,0,0,-1,-1);
 for(let i=0;i<queue.length;i++){
  if(queue.length>cap)return{cap:queue.length,done:i};
  let r=queue[i]%9,u=Math.floor(queue[i]/9),k=u%base,z=Math.floor(u/base),v=Math.floor(z/n),s=z%n;
  if(k===(exactPairs??minPairs)&&s===state&&(r+(c===10?0:c))%9===modResidue&&((N.mask[v]>>c)&1)){
    let x=[],j=i;while(pred[j]>=0){x.push(lab[j]);j=pred[j]}x.reverse();return{x,c,n:queue.length,done:i+1};
  }
  if(exactPairs!==null&&k===exactPairs)continue;
  for(let t=N.offs[v];t<N.offs[v+1];t++){let e=N.edges[t],a=e&15;put(e>>4,D.tr[s*12+a],Math.min(minPairs,k+1),(r+(a<10?2*a:9))%9,i,a)}
 }
 return{empty:true,n:queue.length};
}

/** Exact bad ancestry for arbitrary specified G/F calendar.
 * Last clock 0 requires allLow; last clock1 exceptional.
 * Scan arbitrary shared m columns, then genuine finite extra
 * list per row (all growths respected, no virtual centers).
 */
function temporalBad(gs,cap=500000){
 let h=gs.length-1,mode=gs[h],base=gs.map(g=>g?40:4),mult=[1];for(let j=1;j<=h;j++)mult.push(mult[j-1]*base[j-1]);
 let init=base.reduce((a,b)=>a*b,1),local=gs.map((g,j)=>Array.from({length:base[j]+1},(_,s)=>Array.from({length:19},(_,q)=>[0,1].map(b=>next(g,s,q,b)).filter(Boolean))));
 let ids=new Map([[init,0]]),nodes=[init],offs=[0],edges=[],mask=[];
 function decode(v){return v===init?base:base.map((b,j)=>Math.floor(v/mult[j])%b)}
 function get(v){let u=ids.get(v);if(u===undefined){u=nodes.length;ids.set(v,u);nodes.push(v)}return u}
 const good=(s,q)=>mode===0?q<=9:fields(1,s)[3]?q===0||q===11:q===11;
 function terminal(ps){
   let m=0;
   for(let c0 of [null,0,2,4,6,8,10,12,14,16,18]){
    if(!term(1,ps[0],c0))continue;
    let sc=c0===null?10:c0-9*fields(1,ps[0])[1];
    let x0=extra(1,ps[0],c0),c1=center(1,ps[0],c0);
    function row(j,x,c){
      let g=gs[j];
      function consume(i,s,out){
       if(i===x.length){
        if(!term(g,s,c))return false;
        if(j===h)return c===null||(mode===0?c<=9:c===0);
        let t=extra(g,s,c),cc=center(g,s,c);return row(j+1,t===null?out:out.concat(t),cc);
       }
       let q=x[i];if(j===h&&!good(s,q))return false;
       for(let[u,z]of local[j][s][q])if(consume(i+1,u,out.concat(z)))return true;
       return false;
      }
      return consume(0,ps[j],[]);
    }
    if(row(1,x0===null?[]:[x0],c1))m|=1<<sc
   }
   return m;
 }
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{full:false,n:nodes.length,done:i,e:edges.length};
  let ps=decode(nodes[i]),es=[];
  function go(j,q,v,x){
    if(j===h&&!good(ps[j],q))return;
    for(let[u,z,y]of local[j][ps[j]][q]){let w=v+u*mult[j],xx=j===0?y:x;if(j===h)es.push(get(w)*16+xx);else go(j+1,z,w,xx)}
  }
  for(let q=0;q<19;q++)go(0,q,0,0);
  es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length);mask.push(terminal(ps));
 }
 return{full:true,mask,offs,edges,starts:[0],gs}
}
function twoGrowthCalendars(){
 let out=[];for(let h=1;h<=5;h++)for(let j=1;j<=5;j++)for(let mode=0;mode<=1;mode++){
  let gs=[1,...Array(h-1).fill(0),1,...Array(j-1).fill(0),mode];out.push({h,j,mode,gs})}
 return out;
}

/** Exact pair-of-paths test for whether output can remain
 * ambiguous for arbitrarily long common SOURCE prefixes.
 * Every state of G must be coaccessible. A directed cycle
 * reachable after the first differing y proves unbounded
 * lookahead (not nonfunctionality). */
function delayGraph(G,cap=1000000){
 let n=G.nodes.length,by=Array.from({length:n},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<n;i++)for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k];by[i][(e>>4)&15].push(e)}
 let ids=new Map([[0,0]]),nodes=[0],offs=[0],edges=[],witness=[],first=[],pred=[-1],sym=[-1];
 function get(u,v,b,par,x,y,z){if(u>v){let t=u;u=v;v=t}let k=(u*n+v)*2+b,id=ids.get(k);if(id===undefined){id=nodes.length;ids.set(k,id);nodes.push(k);pred.push(par);sym.push(x*256+y*16+z)}return id}
 let badDiag=null;
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{full:false,n:nodes.length,done:i,e:edges.length,badDiag};
  let b=nodes[i]%2,k=Math.floor(nodes[i]/2),u=Math.floor(k/n),v=k%n;
  if(b&&u===v&&!badDiag)badDiag=i;
  let es=[];
  for(let x=0;x<12;x++)for(let a of by[u][x])for(let d of by[v][x]){let y=a&15,z=d&15,bb=b||(y!==z)?1:0,j=get(a>>8,d>>8,bb,i,x,y,z);if(bb)es.push(j)}
  es.sort((a,b)=>a-b);for(let v of new Set(es))edges.push(v);offs.push(edges.length);
 }
 // Graph of diverged states only; find cycle by Kahn prune
 let indeg=new Int32Array(nodes.length),count=0;
 for(let i=0;i<nodes.length;i++)if(nodes[i]%2){count++;for(let k=offs[i];k<offs[i+1];k++)indeg[edges[k]]++}
 let Q=[];for(let i=0;i<nodes.length;i++)if(nodes[i]%2&&!indeg[i])Q.push(i);
 let longest=new Int32Array(nodes.length);
 for(let j=0;j<Q.length;j++){let u=Q[j];for(let k=offs[u];k<offs[u+1];k++){let v=edges[k];longest[v]=Math.max(longest[v],longest[u]+1);if(--indeg[v]===0)Q.push(v)}}
 let cyc=null;if(Q.length<count){let i=nodes.findIndex((x,i)=>x%2&&indeg[i]>0);let prefix=[],j=i;while(pred[j]>=0){prefix.push(sym[j]);j=pred[j]}cyc={i,prefix:prefix.reverse()}}
 return{full:true,n:nodes.length,e:edges.length,diverged:count,acyclic:Q.length===count,removed:Q.length,badDiag,maxDelay:Q.length===count?longest.reduce((a,b)=>Math.max(a,b),0)+1:null,cyc};
}

function ambiguousSelfLoop(G,cap=500000){
 let n=G.nodes.length,by=Array.from({length:n},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<n;i++)for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k];by[i][(e>>4)&15].push(e)}
 let ids=new Map([[0,0]]),nodes=[0],pred=[-1],sym=[null];
 function get(u,v,b,par,x,y,z){let k=(u*n+v)*2+b,id=ids.get(k);if(id===undefined){id=nodes.length;ids.set(k,id);nodes.push(k);pred.push(par);sym.push([x,y,z,u,v])}return id}
 function finish(v){
   let Q=[v],ids=new Map([[v,0]]),P=[-1],lab=[null];
   for(let i=0;i<Q.length;i++){
    let s=Q[i];if(G.endOff[s]<G.endOff[s+1]){let z=G.ends[G.endOff[s]],path=[],j=i;while(P[j]>=0){path.push(lab[j]);j=P[j]}return{path:path.reverse(),terminal:{sourceCenter:Math.floor(z/143),targetExtra:Math.floor(z/11)%13,targetCenter:z%11},state:s}}
    for(let k=G.offs[s];k<G.offs[s+1];k++){let e=G.edges[k],u=e>>8;if(!ids.has(u)){ids.set(u,Q.length);Q.push(u);P.push(i);lab.push([(e>>4)&15,e&15,u])}}
   }
 }
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{cap:nodes.length,done:i};let b=nodes[i]%2,k=Math.floor(nodes[i]/2),u=Math.floor(k/n),v=k%n;
  for(let x=0;x<12;x++)for(let a of by[u][x])for(let d of by[v][x]){
   let y=a&15,z=d&15,uu=a>>8,vv=d>>8,bb=b||(y!==z)?1:0;
   if(b&&uu===u&&vv===v){let prefix=[],j=i;while(pred[j]>=0){prefix.push(sym[j]);j=pred[j]}return{u,v,prefix:prefix.reverse(),loop:[x,y,z,u,v],left:finish(u),right:finish(v),nodes:nodes.length}}
   get(uu,vv,bb,i,x,y,z)
  }
 }
 return{empty:true,n:nodes.length}
}

function ambiguousCycle(G,cap=500000){
 let n=G.nodes.length,by=Array.from({length:n},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<n;i++)for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k];by[i][(e>>4)&15].push(e)}
 let ids=new Map([[0,0]]),nodes=[0],pred=[-1],sym=[null],adj=[];
 function get(u,v,b,par,x,y,z){let k=(u*n+v)*2+b,id=ids.get(k);if(id===undefined){id=nodes.length;ids.set(k,id);nodes.push(k);pred.push(par);sym.push([x,y,z,u,v])}return id}
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{cap:nodes.length,done:i};
  let b=nodes[i]%2,k=Math.floor(nodes[i]/2),u=Math.floor(k/n),v=k%n,A=[];
  for(let x=0;x<12;x++)for(let a of by[u][x])for(let d of by[v][x]){
   let y=a&15,z=d&15,uu=a>>8,vv=d>>8,bb=b||(y!==z)?1:0,j=get(uu,vv,bb,i,x,y,z);
   if(b)A.push([j,x,y,z,uu,vv]);
  }adj.push(A)
 }
 let color=new Uint8Array(nodes.length),dp=new Int32Array(nodes.length);dp.fill(-1);let de=[],cycle=null;
 function dfs(i){color[i]=1;for(let e of adj[i]){let v=e[0];if(color[v]===0){dp[v]=i;de[v]=e;if(dfs(v))return true}else if(color[v]===1){let path=[],j=i;while(j!==v){path.push(de[j]);j=dp[j]}path.reverse();path.push(e);cycle={base:v,edges:path};return true}}color[i]=2;return false}
 for(let i=0;i<nodes.length;i++)if(nodes[i]%2&&!color[i]&&dfs(i))break;
 if(!cycle)return{empty:true,n:nodes.length};
 let k=Math.floor(nodes[cycle.base]/2),u=Math.floor(k/n),v=k%n;
 let prefix=[],j=cycle.base;while(pred[j]>=0){prefix.push(sym[j]);j=pred[j]}prefix.reverse();
 function finish(v){
   let Q=[v],ids=new Map([[v,0]]),P=[-1],lab=[null];
   for(let i=0;i<Q.length;i++){
    let s=Q[i];if(G.endOff[s]<G.endOff[s+1]){let z=G.ends[G.endOff[s]],path=[],j=i;while(P[j]>=0){path.push(lab[j]);j=P[j]}return{path:path.reverse(),terminal:{sourceCenter:Math.floor(z/143),targetExtra:Math.floor(z/11)%13,targetCenter:z%11},state:s}}
    for(let k=G.offs[s];k<G.offs[s+1];k++){let e=G.edges[k],u=e>>8;if(!ids.has(u)){ids.set(u,Q.length);Q.push(u);P.push(i);lab.push([(e>>4)&15,e&15,u])}}
   }
 }
 return{u,v,prefix,loop:cycle.edges.map(e=>e.slice(1)),left:finish(u),right:finish(v),nodes:nodes.length}
}

function parityG(G,e){let ends=[],endOff=[0];for(let i=0;i<G.nodes.length;i++){for(let k=G.endOff[i];k<G.endOff[i+1];k++){let z=G.ends[k],c=Math.floor(z/143);if((c===10?0:1)===e)ends.push(z)}endOff.push(ends.length)}return trimG({...G,ends,endOff})}

function sourceObservers(G,cap=100000){
 let n=G.nodes.length,by=Array.from({length:n},()=>Array.from({length:12},()=>[])),rev=Array.from({length:n},()=>Array.from({length:12},()=>[])),termMasks=new Int32Array(n);
 for(let i=0;i<n;i++){for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k],x=(e>>4)&15,v=e>>8;by[i][x].push(v);rev[v][x].push(i)}for(let k=G.endOff[i];k<G.endOff[i+1];k++)termMasks[i]|=1<<Math.floor(G.ends[k]/143)}
 function expand(seeds,edges){
  let sets=[],ids=new Map,tr=[],starts=[];
  function get(S){S=[...new Set(S)].sort((a,b)=>a-b);let key=S.join(","),id=ids.get(key);if(id===undefined){id=sets.length;ids.set(key,id);sets.push(S)}return id}
  for(let s of seeds)starts.push(get(s));
  for(let i=0;i<sets.length;i++){
   if(sets.length>cap)return{full:false,n:sets.length,done:i};
   let S=sets[i];for(let x=0;x<12;x++){let V=new Set;for(let u of S)for(let v of edges[u][x])V.add(v);tr.push(get([...V]))}
  }
  return{full:true,sets,tr,starts}
 }
 let L=expand([[0]],by),R=expand(Array.from({length:11},(_,c)=>Array.from({length:n},(_,i)=>i).filter(i=>termMasks[i]>>c&1)),rev);
 return{L,R}
}

function bimachine(G,O,cap=500000){
 let L=O.L,R=O.R,nR=R.sets.length,Rsets=R.sets.map(s=>new Set(s)),rinv=Array.from({length:nR},()=>Array.from({length:12},()=>[])),term=[];
 for(let r=0;r<nR;r++)for(let x=0;x<12;x++)rinv[R.tr[r*12+x]][x].push(r);
 for(let r=0;r<nR;r++)term.push([]);for(let c=0;c<11;c++)term[R.starts[c]].push(c);
 let nodes=[],ids=new Map,starts=[],offs=[0],edges=[],ends=[],endOff=[0],bad=null;
 function get(l,r){let k=l*nR+r,v=ids.get(k);if(v===undefined){v=nodes.length;ids.set(k,v);nodes.push(k)}return v}
 for(let r=0;r<nR;r++)if(Rsets[r].has(0))starts.push(get(L.starts[0],r));
 let by=Array.from({length:G.nodes.length},()=>Array.from({length:12},()=>[]));
 for(let i=0;i<G.nodes.length;i++)for(let k=G.offs[i];k<G.offs[i+1];k++){let e=G.edges[k];by[i][(e>>4)&15].push(e)}
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{full:false,n:nodes.length,done:i};
  let l=Math.floor(nodes[i]/nR),r=nodes[i]%nR,es=[],ts=[];
  for(let c of term[r]){let out=new Set;for(let u of L.sets[l])for(let k=G.endOff[u];k<G.endOff[u+1];k++){let z=G.ends[k];if(Math.floor(z/143)===c)out.add(z)}
   if(out.size>1)bad={kind:"terminal",l,r,c,out:[...out]};ts.push(...out)}
  for(let x=0;x<12;x++)for(let r1 of rinv[r][x]){
   let y=-1,rs=Rsets[r1];for(let u of L.sets[l])for(let e of by[u][x])if(rs.has(e>>8)){let z=e&15;if(y>=0&&y!==z)bad={kind:"edge",l,r,r1,x,y,z};y=z}
   if(y>=0)es.push(get(L.tr[l*12+x],r1)*256+x*16+y)
  }
  es.sort((a,b)=>a-b);edges.push(...new Set(es));offs.push(edges.length);ends.push(...new Set(ts));endOff.push(ends.length)
 }
 return{full:true,nodes,offs,edges,ends,endOff,starts,bad}
}

function pair(x){return x<10?[x,x]:x===10?[0,9]:[9,0]}
function oriented(x){return x<10?[x,x]:x===10?[-1,10]:[10,-1]}
function dTransition(mask,x){
 let[a,b]=pair(x),r=0;
 for(let i=0;i<4;i++)if(mask>>i&1){let l=i>>1,h=i&1,q=a+9*h,u=Math.floor((q+l)/10);if(q-9*u!==b)continue;
  for(let v=0;v<2;v++)if(Math.floor((q+v)/10)===h)r|=1<<(2*u+v)}
 return r
}
function dTerminal(mask,c){
 for(let i=0;i<4;i++)if(mask>>i&1){let l=i>>1,h=i&1;if(c===null?l===h:(c+9*h)%2===0&&Math.floor((c+9*h+l)/10)===h)return true}return false
}
function localGraph(h,cap=1000000){
 const gs=Array.from({length:h},(_,j)=>j===h-1?1:0),base=gs.map(g=>g?40:4),mult=[1];
 for(let j=1;j<h;j++)mult.push(mult[j-1]*base[j-1]);
 const V=base.reduce((a,b)=>a*b,1),init=V;
 let local=gs.map((g,j)=>Array.from({length:base[j]+1},(_,s)=>Array.from({length:19},(_,q)=>[0,1].map(b=>next(g,s,q,b)).filter(Boolean))));
 const code=(v,d,u)=>((v*16+d)*12+u+1),decode=z=>{let u=z%12-1,m=Math.floor(z/12)%16,v=Math.floor(z/192);return{v,d:m,u,ps:v===init?base:base.map((b,j)=>Math.floor(v/mult[j])%b)}};
 let k0=code(init,2,0),ids=new Map([[k0,0]]),nodes=[k0],offs=[0],edges=[],ends=[],endOff=[0];
 function get(k){let v=ids.get(k);if(v===undefined){v=nodes.length;ids.set(k,v);nodes.push(k)}return v}
 function terminal(d,u,ps){
   let r=[];
   for(let c of [null,0,1,2,3,4,5,6,7,8,9]){
    if(!dTerminal(d,c))continue;
    let sc=c===null?10:c,x=c===null?null:c+u,cc=c===null?2*u:null,y=12;
    if(x!==null&&(x<0||x>18)||cc!==null&&(cc<0||cc>18))continue;
    for(let j=0;j<h;j++){
     let s=ps[j],g=gs[j],p=s,z=null;
     if(x!==null){let b=Math.floor((x+fields(g,s)[0])/10),tr=next(g,s,x,b);if(!tr)break;p=tr[0];z=tr[1];if(j===h-1)y=tr[2]}
     if(!term(g,p,cc))break;
     if(j===h-1){let tc=cc===null?10:cc-9*fields(g,p)[1];r.push(sc*143+y*11+tc);break}
     let t=extra(g,p,cc);if(z!==null&&t!==null)break;x=z??t;cc=center(g,p,cc);
    }
   }
  return[...new Set(r)]
 }
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{full:false,n:nodes.length,done:i};
  let {d,u,ps}=decode(nodes[i]),es=[];
  function go(j,q,v,x,d1,u1){for(let [t,z,y]of local[j][ps[j]][q]){let w=v+t*mult[j];if(j===h-1)es.push(get(code(w,d1,u1))*256+x*16+y);else go(j+1,z,w,x,d1,u1)}}
  for(let x=0;x<12;x++){let d1=dTransition(d,x),[u1,v1]=oriented(x),q=v1+u;if(!d1||q<0||q>18)continue;go(0,q,0,x,d1,u1)}
  es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length);ends.push(...terminal(d,u,ps));endOff.push(ends.length);
 }
 return{full:true,h,gs,base,mult,init,nodes,offs,edges,ends,endOff};
}
function unionGraph(A,B){
 let n=A.nodes.length,offs=A.offs.slice(),edges=A.edges.slice(),endOff=A.endOff.slice(),ends=A.ends.slice(),nodes=A.nodes.concat(B.nodes);
 for(let i=0;i<B.nodes.length;i++){for(let k=B.offs[i];k<B.offs[i+1];k++)edges.push(B.edges[k]+256*n);offs.push(edges.length);for(let k=B.endOff[i];k<B.endOff[i+1];k++)ends.push(B.ends[k]);endOff.push(ends.length)}
 return{nodes,offs,edges,endOff,ends,nA:n};
}
function safeGraph(h,cap=1000000){
 const gs=Array.from({length:h},(_,j)=>j===h-1?1:0),base=gs.map(g=>g?40:4),mult=[1];
 for(let j=1;j<h;j++)mult.push(mult[j-1]*base[j-1]);
 const V=base.reduce((a,b)=>a*b,1),init=V,FM=1<<h;
 let local=gs.map((g,j)=>Array.from({length:base[j]+1},(_,s)=>Array.from({length:19},(_,q)=>[0,1].map(b=>next(g,s,q,b)).filter(Boolean))));
 const code=(v,d,u)=>((v*16+d)*12+u+1),decode=z=>{let u=z%12-1,m=Math.floor(z/12)%16,v=Math.floor(z/192);return{v,d:m,u,ps:v===init?base:base.map((b,j)=>Math.floor(v/mult[j])%b)}};
 let k0=code(init,2,0)*FM,ids=new Map([[k0,0]]),nodes=[k0],offs=[0],edges=[],ends=[],endOff=[0];
 function get(k){let v=ids.get(k);if(v===undefined){v=nodes.length;ids.set(k,v);nodes.push(k)}return v}
 function terminal(d,u,ps,flags){
   let r=[];
   for(let c of [null,0,1,2,3,4,5,6,7,8,9]){
    if(!dTerminal(d,c))continue;
    let sc=c===null?10:c,x=c===null?null:c+u,cc=c===null?2*u:null,y=12,ff=flags;
    if(x!==null&&(x<0||x>18)||cc!==null&&(cc<0||cc>18))continue;
    for(let j=0;j<h;j++){
     let s=ps[j],g=gs[j],p=s,z=null; if((x!==null&&x>9&&x!==11)||(cc!==null&&cc>9&&cc!==11))ff|=1<<j;
     if(x!==null){let b=Math.floor((x+fields(g,s)[0])/10),tr=next(g,s,x,b);if(!tr)break;p=tr[0];z=tr[1];if(j===h-1)y=tr[2]}
     if(!term(g,p,cc))break;
     if(j===h-1){let tc=cc===null?10:cc-9*fields(g,p)[1];if(ff===FM-1)r.push(sc*143+y*11+tc);break}
     let t=extra(g,p,cc);if(z!==null&&t!==null)break;x=z??t;cc=center(g,p,cc);
    }
   }
  return[...new Set(r)]
 }
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>cap)return{full:false,n:nodes.length,done:i};
  let {d,u,ps}=decode(Math.floor(nodes[i]/FM)),es=[],flags=nodes[i]%FM;
  function go(j,q,v,x,d1,u1,f){if(q>9&&q!==11)f|=1<<j;for(let [t,z,y]of local[j][ps[j]][q]){let w=v+t*mult[j];if(j===h-1)es.push(get(code(w,d1,u1)*FM+f)*256+x*16+y);else go(j+1,z,w,x,d1,u1,f)}}
  for(let x=0;x<12;x++){let d1=dTransition(d,x),[u1,v1]=oriented(x),q=v1+u;if(!d1||q<0||q>18)continue;go(0,q,0,x,d1,u1,flags)}
  es.sort((a,b)=>a-b);for(let e of new Set(es))edges.push(e);offs.push(edges.length);ends.push(...terminal(d,u,ps,flags));endOff.push(ends.length);
 }
 return{full:true,h,gs,base,mult,init,nodes,offs,edges,ends,endOff};
}
function imgNFA(G,source=null,cap=500000){let n=source?source.mask.length:1,ids=new Map(),nodes=[],out=[],mask=[],starts=[];function get(k){let v=ids.get(k);if(v===undefined){v=nodes.length;ids.set(k,v);nodes.push(k);}return v};starts.push(get(source?source.start:0));for(let i=0;i<nodes.length;i++){if(nodes.length>cap)return{full:false,n:nodes.length,done:i};let u=Math.floor(nodes[i]/n),p=nodes[i]%n,es=[],m=0;
for(let j=G.offs[u];j<G.offs[u+1];j++){let e=G.edges[j],v=e>>8,x=e>>4&15,y=e&15,p1=source?source.tr[p*12+x]:0;es.push(get(v*n+p1)*16+y);}
for(let j=G.endOff[u];j<G.endOff[u+1];j++){let e=G.ends[j],a=Math.floor(e/143),y=Math.floor(e/11)%13,b=e%11;if(source&&!(source.mask[p]>>a&1))continue;if(y===12)m|=1<<b;else es.push(-(b*16+y+1));}
out.push([...new Set(es)]);mask.push(m);
}
let N=nodes.length,offs=[0],edges=[];for(let es of out){for(let e of es){if(e>=0)edges.push(e);else{let k=-e-1;edges.push((N+(k>>4))*16+(k&15));}}offs.push(edges.length)}for(let b=0;b<11;b++){mask.push(1<<b);offs.push(edges.length)}
return{full:true,mask,offs,edges,starts};}

function pruneReverse(G,D0,opts={}){
 const M0=opts.m0??3,cap=opts.cap??60000,rounds=opts.rounds??20;
 let D={...D0,mask:D0.mask.slice()},hist=[],N=0;
 function productMiss(D,I){let by=Array.from({length:I.mask.length},()=>Array.from({length:12},()=>[]));for(let u=0;u<I.mask.length;u++)for(let j=I.offs[u];j<I.offs[u+1];j++){let e=I.edges[j];by[u][e&15].push(e>>4);}let sets=[],prev=[],labels=[],nodes=[],ids=new Map(),deadMask=D.mask.slice(),kills=[],found=0;
 let alive=deadMask.reduce((a,m)=>a+(m?1:0),0);
 function key(s,p,k){return s.join(",")+":"+p+":"+k}
 function get(s,p,k,pr,a){let K=key(s,p,k),id=ids.get(K);if(id===undefined){id=nodes.length;ids.set(K,id);nodes.push([s,p,k]);prev.push(pr);labels.push(a);}return id}
 function word(i){let out=[];while(prev[i]>=0){out.push(labels[i]);i=prev[i]}return out.reverse()}
 function kill(p,m,i){let bad=deadMask[p]&~m;if(bad){deadMask[p]&=~bad;if(deadMask[p]===0)alive--;found++;if(kills.length<20)kills.push({p,bad,w:word(i),len:word(i).length});}}
 let start=[...new Set(I.starts)].sort((a,b)=>a-b);get(start,D.start,0,-1,-1);let i=0;
 for(;i<nodes.length;i++){if(nodes.length>cap)break;let[s,p,k]=nodes[i],m=0;for(let u of s)m|=I.mask[u];if(k>=M0)kill(p,m,i);if(!alive)break;
 for(let x=0;x<12;x++){let p1=D.tr[p*12+x],v=new Set();for(let u of s)for(let w of by[u][x])v.add(w);get([...v].sort((a,b)=>a-b),p1,Math.min(k+1,M0),i,x)}
 }
 return{mask:deadMask,kills,found,complete:i>=nodes.length||alive===0,n:nodes.length,done:i,remaining:deadMask.filter(x=>x).length};
 }
 for(let r=0;r<rounds;r++){let I=imgNFA(G,D,400000);if(!I.full)return{status:"imgcap",r,hist,I,D};
 I=bisim(coacc(I));let a=productMiss(D,I);let before=D.mask.reduce((a,m)=>a+pop(m),0),after=a.mask.reduce((a,m)=>a+pop(m),0);
 hist.push({r,im:N=I.mask.length,edges:I.edges.length,...a,before,after});D.mask=a.mask;
 if(!after)return{status:"emptyMask",r,hist,D};if(after===before)return{status:a.complete?"stable":"cap",r,hist,D};
 }
 return{status:"roundcap",hist,D}
}
function pop(x){let n=0;while(x){x&=x-1;n++}return n}

function imgOfNFA(G,L,cap=300000){let n=L.mask.length,by=Array.from({length:n},()=>Array.from({length:12},()=>[]));for(let u=0;u<n;u++)for(let j=L.offs[u];j<L.offs[u+1];j++){let e=L.edges[j];by[u][e&15].push(e>>4)}
let ids=new Map(),nodes=[],out=[],mask=[],starts=[];
function get(k){let u=ids.get(k);if(u===undefined){u=nodes.length;ids.set(k,u);nodes.push(k)}return u}
for(let s of L.starts)starts.push(get(s));
for(let i=0;i<nodes.length;i++){if(nodes.length>cap)return{full:false,n:nodes.length,done:i};let u=Math.floor(nodes[i]/n),p=nodes[i]%n,es=[],m=0;
for(let j=G.offs[u];j<G.offs[u+1];j++){let e=G.edges[j],v=e>>8,x=e>>4&15,y=e&15;for(let p1 of by[p][x])es.push(get(v*n+p1)*16+y)}
for(let j=G.endOff[u];j<G.endOff[u+1];j++){let e=G.ends[j],a=Math.floor(e/143),y=Math.floor(e/11)%13,b=e%11;if(!(L.mask[p]>>a&1))continue;if(y===12)m|=1<<b;else es.push(-(b*16+y+1))}
out.push([...new Set(es)]);mask.push(m);}
let N=nodes.length,offs=[0],edges=[];for(let es of out){for(let e of es){if(e>=0)edges.push(e);else{let k=-e-1;edges.push((N+(k>>4))*16+(k&15));}}offs.push(edges.length)}for(let b=0;b<11;b++){mask.push(1<<b);offs.push(edges.length)}
return{full:true,mask,offs,edges,starts};
}
function missNFA(L,I,M0=4,cap=100000){let n=L.mask.length,m=I.mask.length,by=Array.from({length:m},()=>Array.from({length:12},()=>[]));for(let u=0;u<m;u++)for(let j=I.offs[u];j<I.offs[u+1];j++){let e=I.edges[j];by[u][e&15].push(e>>4)}
let nodes=[],prev=[],labels=[],ids=new Map(),ants=Array.from({length:n*(M0+1)},()=>[]),deadMask=L.mask.slice(),kills=[],found=0,alive=deadMask.filter(x=>x).length,dom=0;
function subset(A,B){if(A.length>B.length)return false;let i=0,j=0;while(i<A.length&&j<B.length){if(A[i]===B[j]){i++;j++}else if(A[i]>B[j])j++;else return false;}return i===A.length}
function get(s,p,k,pr,a){let key=s.join(",")+":"+p+":"+k,id=ids.get(key);if(id!==undefined)return;let A=ants[p*(M0+1)+k];for(let v of A)if(subset(nodes[v][0],s)){dom++;return}let v=nodes.length;ants[p*(M0+1)+k]=A.filter(w=>!subset(s,nodes[w][0])).concat(v);ids.set(key,v);nodes.push([s,p,k]);prev.push(pr);labels.push(a)}
function word(i){let out=[];while(prev[i]>=0){out.push(labels[i]);i=prev[i]}return out.reverse()}
let start=[...new Set(I.starts)].sort((a,b)=>a-b);for(let p of L.starts)get(start,p,0,-1,-1);
let i=0;
for(;i<nodes.length;i++){if(nodes.length>cap)break;let[s,p,k]=nodes[i],mask=0;for(let u of s)mask|=I.mask[u];if(k>=M0){let bad=deadMask[p]&~mask;if(bad){deadMask[p]&=~bad;found++;if(!deadMask[p])alive--;if(kills.length<20)kills.push({p,bad,w:word(i)})}}
if(!alive)break;let outs=Array(12);for(let j=L.offs[p];j<L.offs[p+1];j++){let e=L.edges[j],a=e&15,v=e>>4;if(outs[a]===undefined){let t=new Set();for(let u of s)for(let w of by[u][a])t.add(w);outs[a]=[...t].sort((x,y)=>x-y);}get(outs[a],v,Math.min(M0,k+1),i,a)}
}
return{mask:deadMask,kills,found,alive,complete:i>=nodes.length||!alive,n:nodes.length,done:i,dom}
}
function pruneNFA(G,L0,M0=4,cap=100000,rounds=20){let L={...L0,mask:L0.mask.slice()},hist=[];
for(let r=0;r<rounds;r++){let I=imgOfNFA(G,L,400000);if(!I.full)return{status:"imgcap",r,hist,I,L};I=bisim(coacc(I));let a=missNFA(L,I,M0,cap),before=L.mask.reduce((n,m)=>n+pop(m),0),after=a.mask.reduce((n,m)=>n+pop(m),0);hist.push({r,ln:L.mask.length,in:I.mask.length,ie:I.edges.length,before,after,...a});L.mask=a.mask;if(!after)return{status:"empty",hist,L};if(after===before)return{status:a.complete?"stable":"cap",hist,L};L=bisim(coacc(L));}
return{status:"roundcap",hist,L}
}

function imgProvenance(G){
 let n=G.nodes.length,mask=[],out=[],term=[];
 for(let u=0;u<n;u++){let es=[],m=0,S=new Map();for(let j=G.offs[u];j<G.offs[u+1];j++){let e=G.edges[j];es.push((e>>8)*16+(e&15))}
 for(let j=G.endOff[u];j<G.endOff[u+1];j++){let e=G.ends[j],y=Math.floor(e/11)%13,b=e%11;if(y===12)m|=1<<b;else{let k=y*11+b;if(!S.has(k)){S.set(k,term.length);term.push(1<<b)}es.push((n+S.get(k))*16+y)}}
 out.push([...new Set(es)]);mask.push(m);}
 let offs=[0],edges=[];for(let es of out){edges.push(...es);offs.push(edges.length)}for(let m of term){mask.push(m);offs.push(edges.length)}return{mask,offs,edges,starts:[0]};
}
function reachableNFA(N){let live=new Uint8Array(N.mask.length),Q=[];for(let s of N.starts)if(!live[s]){live[s]=1;Q.push(s)}for(let i=0;i<Q.length;i++){let u=Q[i];for(let j=N.offs[u];j<N.offs[u+1];j++){let v=N.edges[j]>>4;if(!live[v]){live[v]=1;Q.push(v)}}}
 let mp=new Int32Array(N.mask.length);mp.fill(-1);let mask=[],offs=[0],edges=[];for(let i=0;i<live.length;i++)if(live[i]){mp[i]=mask.length;mask.push(N.mask[i])}
 for(let i=0;i<live.length;i++)if(live[i]){for(let j=N.offs[i];j<N.offs[i+1];j++){let e=N.edges[j],v=e>>4;if(mp[v]>=0)edges.push(mp[v]*16+(e&15))}offs.push(edges.length)}
 return{mask,offs,edges,starts:N.starts.filter(s=>mp[s]>=0).map(s=>mp[s])}
}
function pruneProv(G,L0,M0=4,cap=100000,rounds=20){let L=reachableNFA(coacc(L0)),hist=[];
for(let r=0;r<rounds;r++){if(!L.starts.length)return{status:"empty",hist,L};let I=imgOfNFA(G,L,600000);if(!I.full)return{status:"imgcap",r,hist,I,L};I=bisim(coacc(I));let a=missNFA(L,I,M0,cap),before=L.mask.reduce((n,m)=>n+pop(m),0),after=a.mask.reduce((n,m)=>n+pop(m),0);hist.push({r,ln:L.mask.length,in:I.mask.length,ie:I.edges.length,before,after,...a});L.mask=a.mask;if(!after)return{status:"empty",hist,L};if(after===before)return{status:a.complete?"stable":"cap",hist,L};L=reachableNFA(coacc(L));}
return{status:"roundcap",hist,L}
}
function srcNFA(G){let mask=[],offs=[0],edges=[];for(let i=0;i<G.nodes.length;i++){let m=0;for(let j=G.endOff[i];j<G.endOff[i+1];j++)m|=1<<Math.floor(G.ends[j]/143);mask.push(m);let es=[];for(let j=G.offs[i];j<G.offs[i+1];j++){let e=G.edges[j];es.push((e>>8)*16+(e>>4&15))}edges.push(...new Set(es));offs.push(edges.length);}return{mask,offs,edges,starts:[0]}}