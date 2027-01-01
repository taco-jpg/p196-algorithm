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