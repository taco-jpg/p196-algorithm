// P53 exact finite no-erasure-segment compression, two ordinary columns.
// Macro vertices are only live immediate post-erase first-defect/endpoint states.
// No larger cap width: second raw column is a transient exact segment witness.
const MAXWORK=20000000,MAXEDGES=100000;
const c=[1,0,0,1,0,1,0,1,1,0,1,0],g=[1,0,0,0,1,0,0,0,1,0,0,0],N=10800;
const id=(t,x,a,u)=>((t*9+x)*10+a)*10+u,decode=i=>[Math.floor(i/900),Math.floor(i/100)%9,Math.floor(i/10)%10,i%10];
function opts(l,h){let out=new Set();for(let q=0;q<=18;q++)for(let k=0;k<=1;k++)if(Math.floor((q+k)/10)===h)out.add(10*((q+k)%10)+(q+l)%10);return [...out]}
const endpoints=Array.from({length:4},(_,i)=>opts(i>>1,i&1));
let edges=Array.from({length:N+12},()=>[]),reset=new Set();
function R(t){let j=N+t;if(!reset.has(t)){reset.add(t);for(let x=0;x<=8;x++)for(let a=0;a<=9;a++)for(let u=0;u<=9;u++)edges[j].push({j:id(t,x,a,u),w:0,tag:'R'})}return j}
for(let i=0;i<N;i++){let [t,x,a,u]=decode(i),nt=(t+1)%12,l=1-c[t];for(let k=0;k<=1;k++){let ss=a+u+k,f=+(ss>=10),uu=(a+u+l)%10;
 if(g[t]){edges[i].push({j:id(nt,x,x+f,uu),w:1,tag:'G'});continue}
 let y=2*x+c[t]+f,aa=ss%10;
 if(y===9){let q=aa+uu;if(q===9)edges[i].push({j:R(nt),w:-4,tag:'E2'});else if(c[nt]===1-Number(q>=10)){let ln=+(a+u+l>=10);for(let v of endpoints[2*ln+k])edges[i].push({j:id(nt,q%10,Math.floor(v/10),v%10),w:-2,tag:'E1'})}}
 else if(c[nt]===1-Number(y>=10))edges[i].push({j:id(nt,y%10,aa,uu),w:0,tag:'F'})
}}
let live=new Set(edges.map((_,i)=>i));for(;;){let S=new Set([...live].filter(i=>edges[i].some(e=>live.has(e.j))));if(S.size===live.size){live=S;break}live=S}
let B=new Set();for(let i of live)for(let e of edges[i])if(live.has(e.j)&&e.tag[0]==='E'){if(e.j<N)B.add(e.j);else for(let a of edges[e.j])if(live.has(a.j))B.add(a.j)}
const roots=[...B],rootID=new Map(roots.map((i,k)=>[i,k]));
// Prove no-erasure graph acyclic and exact maximal segment length.
let no=Array.from({length:N},()=>[]),ind=new Int32Array(N),active=[...live].filter(i=>i<N);
for(let i of active)for(let e of edges[i])if(e.tag==='F'||e.tag==='G'){if(live.has(e.j)){no[i].push(e.j);ind[e.j]++}}
let topo=active.filter(i=>ind[i]===0),depth=new Int32Array(N);for(let k=0;k<topo.length;k++){let i=topo[k];for(let j of no[i]){depth[j]=Math.max(depth[j],depth[i]+1);if(--ind[j]===0)topo.push(j)}}
if(topo.length!==active.length)throw Error('no-erasure cycle: theorem prerequisite fails');
let maxNo=Math.max(...active.map(i=>depth[i])),W=0,error=null,macro=roots.map(()=>new Map()),nedge=0,visits=0;
function rec(start){let out=macro[start],root=roots[start],seen=new Map(),path=[];
 function emit(j,w,r){if(!rootID.has(j))return;let k=rootID.get(j),prior=out.get(k);if(!prior||prior.w<w){if(!prior&&++nedge>MAXEDGES)throw Error('macro edge cap');out.set(k,{w,r,path:path.slice()})}}
 function go(i,q2,weight){
  if(++W>MAXWORK)throw Error('work cap');
  let key=19*i+q2,old=seen.get(key);if(old!==undefined&&old>=weight)return;seen.set(key,weight);visits++;
  let [t,x,a,u]=decode(i),nt=(t+1)%12,l=1-c[t],q=a+u;
  for(let k=0;k<=1;k++){
   let ss=q+k,h=+(ss>=10),ln=+(q+l>=10),lo=(q+l)%10,hi=ss%10;
   let nextX=-1,erase=false;
   if(g[t])nextX=x;else{let y=2*x+c[t]+h;if(y===9)erase=true;else if(c[nt]===1-Number(y>=10))nextX=y%10}
   if(nextX<0&&!erase)continue;
   for(let k2=0;k2<=1;k2++){
    if(Math.floor((q2+k2)/10)!==k)continue;
    let ln2=Math.floor((q2+ln)/10),lo2=(q2+ln)%10,hi2=(q2+k2)%10,y2=lo2+(g[t]?hi:hi2);
    path.push({front:decode(i),q2,k,k2,out:[lo,hi],out2:[lo2,hi2],y2});
    if(!erase){let j=id(nt,nextX,g[t]?x+h:hi,lo);if(live.has(j))go(j,y2,weight+g[t])}
    else{
      let y1=lo+hi;
      if(y1!==9){if(c[nt]===1-Number(y1>=10))emit(id(nt,y1%10,hi2,lo2),weight-2,1)}
      else if(y2!==9){if(c[nt]===1-Number(y2>=10))for(let v of endpoints[2*ln2+k2])emit(id(nt,y2%10,Math.floor(v/10),v%10),weight-4,2)}
      else for(let j of roots)if(Math.floor(j/900)===nt)emit(j,weight-6,3)
    }
    path.pop();
   }
  }
 }
 for(let q=0;q<=18;q++)go(root,q,0);
}
let completeRoots=0;
try{for(let i=0;i<roots.length;i++){rec(i);completeRoots++}}catch(e){error=String(e)}
function cycle(scale=1,bonus=0){let V=roots.length,d=new Int32Array(V),pred=new Int32Array(V).fill(-1),pre=Array(V),x=-1;
 for(let pass=0;pass<V;pass++){x=-1;for(let i=0;i<V;i++)for(let [j,e] of macro[i])if(d[j]<d[i]+scale*e.w+bonus){d[j]=d[i]+scale*e.w+bonus;pred[j]=i;pre[j]=e;x=j}if(x<0)break}
 if(x<0)return null;for(let k=0;k<V;k++)x=pred[x];let root=x,out=[];do{out.push({to:decode(roots[x]),from:decode(roots[pred[x]]),...pre[x]});x=pred[x]}while(x!==root&&out.length<=V);return out.reverse()
}
let positive=cycle(),nonnegative=(!error&&!positive)?cycle(roots.length+1,1):null;
console.log(JSON.stringify({status:positive?'POSITIVE_RELAXED_SEGMENT_CYCLE':error?'UNKNOWN':nonnegative?'COMPLETE_ZERO_DEBT_CYCLE':'COMPLETE_STRICT_NEGATIVE_DEBT',error,live:live.size,roots:roots.length,completeRoots,maxNo,work:W,visits,edges:nedge,positive,nonnegative,weight:positive?.reduce((a,x)=>a+x.w,0)}));

// Independently checked longest-path potential for the complete macro graph.
let pot=new Int32Array(roots.length),rounds=0;
if(!error&&!positive){for(;;){let changed=false;for(let i=0;i<roots.length;i++)for(let [j,e] of macro[i])if(pot[j]<pot[i]+e.w){pot[j]=pot[i]+e.w;changed=true}rounds++;if(!changed)break;if(rounds>roots.length)throw Error('potential positive cycle')}
 for(let i=0;i<roots.length;i++)for(let [j,e] of macro[i])if(pot[j]<pot[i]+e.w)throw Error('potential check')}
let dead=edges.map((_,i)=>i).filter(i=>!live.has(i)),din=new Int32Array(edges.length),dh=new Int32Array(edges.length);
for(let i of dead)for(let e of edges[i]){if(live.has(e.j))throw Error('dead->live');din[e.j]++}
let dq=dead.filter(i=>din[i]===0);for(let k=0;k<dq.length;k++){let i=dq[k];for(let e of edges[i]){dh[e.j]=Math.max(dh[e.j],dh[i]+e.w);if(--din[e.j]===0)dq.push(e.j)}}
if(dq.length!==dead.length)throw Error('dead graph cycle');
console.log(JSON.stringify({potentialRange:[Math.min(...pot),Math.max(...pot)],potentialRounds:rounds,deadVertices:dead.length,deadMaxDebt:Math.max(...dead.map(i=>dh[i])),deadTopo:dq.length}));
let tight=macro.map((a,i)=>[...a.entries()].filter(([j,e])=>pot[j]===pot[i]+e.w).map(([j,e])=>({j,e})));
let liveT=new Set(roots.map((_,i)=>i));for(;;){let a=new Set([...liveT].filter(i=>tight[i].some(e=>liveT.has(e.j))));if(a.size===liveT.size)break;liveT=a}
let bk=tight.map(()=>[]);for(let i of liveT)for(let e of tight[i])if(liveT.has(e.j))bk[e.j].push(i);
let seen=new Set(),ord=[];for(let i of liveT)if(!seen.has(i)){let st=[[i,0]];seen.add(i);while(st.length){let p=st.at(-1),a=tight[p[0]];if(p[1]>=a.length){ord.push(p[0]);st.pop();continue}let j=a[p[1]++].j;if(liveT.has(j)&&!seen.has(j)){seen.add(j);st.push([j,0])}}}
let co=new Int32Array(roots.length).fill(-1),groups=[];for(let i of ord.reverse())if(co[i]<0){let z=[i],ci=groups.length;co[i]=ci;for(let k=0;k<z.length;k++)for(let j of bk[z[k]])if(co[j]<0){co[j]=ci;z.push(j)}groups.push(z)}
let cyc=[];for(let [ci,x] of groups.entries()){let es=x.flatMap(i=>tight[i].filter(a=>co[a.j]===ci).map(a=>({from:decode(roots[i]),to:decode(roots[a.j]),w:a.e.w,r:a.e.r,length:a.e.path.length})));if(es.length)cyc.push({size:x.length,edges:es})}
console.log(JSON.stringify({tightLive:liveT.size,tightEdges:[...liveT].reduce((a,i)=>a+tight[i].filter(e=>liveT.has(e.j)).length,0),tightSCCs:groups.length,cyclic:cyc}));

// Third-column temporal compatibility restricted to recurrent tight SCC roots.
// No general depth or cap enlargement; only the 8 exact tight recurrent controls.
let cyclicRoots=new Set();for(let [ci,x] of groups.entries())if(x.some(i=>tight[i].some(e=>co[e.j]===ci)))for(let i of x)cyclicRoots.add(i);
let rr=[...cyclicRoots],rid=new Map(rr.map((x,i)=>[x,i])),M=rr.length*19,ae=Array.from({length:M},()=>new Map()),aw=0,av=0;
if(rr.length!==8)throw Error('expected tight root reduction');
for(let ai=0;ai<M;ai++){
 let root=rr[Math.floor(ai/19)],startQ=ai%19,rootFront=roots[root],allow=new Map(tight[root].filter(e=>co[e.j]===co[root]).map(e=>[roots[e.j],e.e.w])),seen3=new Set(),path3=[];
 function go3(i,q2,q3,weight){
  if(++aw>MAXWORK)throw Error('third compatibility work cap');
  let key=[i,q2,q3,weight].join(',');if(seen3.has(key))return;seen3.add(key);av++;
  let [t,x,a,u]=decode(i),nt=(t+1)%12,l=1-c[t],q=a+u;
  for(let k=0;k<=1;k++){
   let ss=q+k,h=+(ss>=10),ln=+(q+l>=10),lo=(q+l)%10,hi=ss%10,nextX=-1,erase=false;
   if(g[t])nextX=x;else{let y=2*x+c[t]+h;if(y===9)erase=true;else if(c[nt]===1-Number(y>=10))nextX=y%10}
   if(nextX<0&&!erase)continue;
   for(let k2=0;k2<=1;k2++){
    if(Math.floor((q2+k2)/10)!==k)continue;
    let ln2=Math.floor((q2+ln)/10),lo2=(q2+ln)%10,hi2=(q2+k2)%10,y2=lo2+(g[t]?hi:hi2);
    for(let k3=0;k3<=1;k3++){
     if(Math.floor((q3+k3)/10)!==k2)continue;
     let lo3=(q3+ln2)%10,hi3=(q3+k3)%10,y3=lo3+(g[t]?hi2:hi3);
     path3.push({front:decode(i),q2,q3,k,k2,k3,outs:[[lo,hi],[lo2,hi2],[lo3,hi3]],y2,y3});
     if(!erase){let j=id(nt,nextX,g[t]?x+h:hi,lo);if(live.has(j))go3(j,y2,y3,weight+g[t])}
     else{
      let y1=lo+hi;
      if(y1!==9&&c[nt]===1-Number(y1>=10)){
       let j=id(nt,y1%10,hi2,lo2),w=weight-2;
       if(allow.get(j)===w){let aj=19*rid.get(rootID.get(j))+y3;if(!ae[ai].has(aj))ae[ai].set(aj,path3.slice())}
      }
     }
     path3.pop();
    }
   }
  }
 }
 for(let q3=0;q3<=18;q3++)go3(rootFront,startQ,q3,0);
}
let al=new Set(ae.map((_,i)=>i)),arounds=[];for(;;){let n=new Set([...al].filter(i=>[...ae[i].keys()].some(j=>al.has(j))));arounds.push(n.size);if(n.size===al.size){al=n;break}al=n}
let acyc=[];
if(al.size){let seen=new Map(),v=[...al][0],path=[];while(!seen.has(v)){seen.set(v,path.length);path.push(v);v=[...ae[v].keys()].find(j=>al.has(j))}path=path.slice(seen.get(v));for(let i=0;i<path.length;i++){let a=path[i],j=path[(i+1)%path.length];acyc.push({front:decode(roots[rr[Math.floor(a/19)]]),q2:a%19,to:decode(roots[rr[Math.floor(j/19)]]),nextq2:j%19,path:ae[a].get(j)})}}
console.log(JSON.stringify({thirdStatus:al.size?'LIVE_RELAXED_THIRD':'COMPLETE_NO_THIRD_COMPATIBLE_TIGHT_CYCLE',thirdStates:M,thirdEdges:ae.reduce((s,a)=>s+a.size,0),thirdWork:aw,thirdVisits:av,thirdRounds:arounds,thirdLive:al.size,cycle:acyc}));

// Independently check that the uniform gate's 18 branch tags exhaust ALL
// recurrent third-compatible tight control cycles.
let back3=ae.map(()=>[]);for(let i of al)for(let j of ae[i].keys())if(al.has(j))back3[j].push(i);
let se3=new Set(),ord3=[];for(let i of al)if(!se3.has(i)){let st=[[i,0,[...ae[i].keys()]]];se3.add(i);while(st.length){let p=st.at(-1);if(p[1]>=p[2].length){ord3.push(p[0]);st.pop();continue}let j=p[2][p[1]++];if(al.has(j)&&!se3.has(j)){se3.add(j);st.push([j,0,[...ae[j].keys()]])}}}
let co3=new Int32Array(M).fill(-1),gr3=[];for(let i of ord3.reverse())if(co3[i]<0){let z=[i],ci=gr3.length;co3[i]=ci;for(let k=0;k<z.length;k++)for(let j of back3[z[k]])if(co3[j]<0){co3[j]=ci;z.push(j)}gr3.push(z)}
const nm=i=>decode(roots[rr[Math.floor(i/19)]]).concat(i%19).join(',');
let recurrent=[];for(let [ci,z] of gr3.entries()){let es=z.flatMap(i=>[...ae[i].keys()].filter(j=>co3[j]===ci).map(j=>nm(i)+'>'+nm(j)));if(es.length)recurrent.push({size:z.length,edges:[...new Set(es)].sort()})}
const HH='11,3,0,9,3',AA=[[4,4,2],[4,4,3],[4,4,11],[4,4,12],[9,8,2],[9,8,3]],BB=[[0,1,9],[0,1,11],[0,1,12],[0,1,14],[1,2,16],[1,2,17]],AN=a=>[8,4,...a].join(','),BN=b=>[10,6,...b].join(',');
let expected=[];for(let a of AA){expected.push(HH+'>'+AN(a));for(let [j,b] of BB.entries())if(([2,11].includes(a[2])&&j<4)||([3,12].includes(a[2])&&j>=4))expected.push(AN(a)+'>'+BN(b))}
for(let b of BB)expected.push(BN(b)+'>'+HH);expected.sort();
if(recurrent.length!==1||recurrent[0].size!==13||JSON.stringify(recurrent[0].edges)!==JSON.stringify(expected))throw Error('uniform recurrent control completeness');
console.log(JSON.stringify({thirdSCCs:gr3.length,recurrent,expectedEdges:expected.length,uniformBranches:expected.length-12,exact:'PASS'}));
