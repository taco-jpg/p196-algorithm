// Exact safe overapproximation of P53 first-defect doubled cap debt.
// Physical immediate F erase reset endpoints, no larger cap or width.
const c=[1,0,0,1,0,1,0,1,1,0,1,0],g=[1,0,0,0,1,0,0,0,1,0,0,0],N=10800;
const id=(t,x,a,u)=>((t*9+x)*10+a)*10+u,decode=i=>[Math.floor(i/900),Math.floor(i/100)%9,Math.floor(i/10)%10,i%10];
let edges=Array.from({length:N+12},()=>[]),reset=new Set(),E1=0,E2=0;
function pairOutputs(l,h){let S=new Set();for(let q=0;q<=18;q++)for(let k=0;k<=1;k++){if(Math.floor((q+k)/10)!==h)continue;S.add(10*((q+k)%10)+(q+l)%10)}return [...S]}
const opts=Array.from({length:4},(_,i)=>pairOutputs(i>>1,i&1));
function addE2(t){let j=N+t;if(!reset.has(t)){reset.add(t);for(let x=0;x<=8;x++)for(let a=0;a<=9;a++)for(let u=0;u<=9;u++)edges[j].push({j:id(t,x,a,u),w:0,tag:'reset2'})}return j}
for(let i=0;i<N;i++){let [t,x,a,u]=decode(i),next=(t+1)%12,l=1-c[t];for(let k of [0,1]){let ss=a+u+k,f=+(ss>=10),uu=(a+u+l)%10;
 if(g[t]){edges[i].push({j:id(next,x,x+f,uu),w:1,tag:'G'});continue}
 let y=2*x+c[t]+f,aa=ss%10;
 if(y===9){let q=aa+uu;
  if(q===9){edges[i].push({j:addE2(next),w:-4,tag:'E2'});E2++}
  else if(c[next]===1-Number(q>=10)){
   let ln=+(a+u+l>=10);for(let v of opts[2*ln+k]){edges[i].push({j:id(next,q%10,Math.floor(v/10),v%10),w:-2,tag:'E1'});E1++}
  }
 }else if(c[next]===1-Number(y>=10))edges[i].push({j:id(next,y%10,aa,uu),w:0,tag:'F'})
}}
let live=new Set(edges.map((_,i)=>i)),rounds=[];
for(;;){let a=new Set([...live].filter(i=>edges[i].some(e=>live.has(e.j))));rounds.push(a.size);if(a.size===live.size){live=a;break}live=a}
let back=edges.map(()=>[]);for(let i of live)for(let e of edges[i])if(live.has(e.j))back[e.j].push(i);
let seen=new Set(),order=[];for(let i of live)if(!seen.has(i)){let st=[[i,0]];seen.add(i);while(st.length){let p=st.at(-1),a=edges[p[0]];if(p[1]>=a.length){order.push(p[0]);st.pop();continue}let j=a[p[1]++].j;if(live.has(j)&&!seen.has(j)){seen.add(j);st.push([j,0])}}}
let comp=new Int32Array(edges.length).fill(-1),groups=[];for(let i of order.reverse())if(comp[i]===-1){let z=[i],n=groups.length;comp[i]=n;for(let k=0;k<z.length;k++)for(let j of back[z[k]])if(comp[j]===-1){comp[j]=n;z.push(j)}groups.push(z)}
let dist=new Int32Array(edges.length),pred=new Int32Array(edges.length).fill(-1),pre=Array(edges.length),cycle=[],positive=false,cyclicGroups=0,relax=0;
for(let [ci,z] of groups.entries()){
 let es=z.flatMap(i=>edges[i].filter(e=>comp[e.j]===ci).map(e=>({...e,i})));if(!es.length)continue;cyclicGroups++;let changed=-1;
 for(let pass=0;pass<z.length;pass++){changed=-1;for(let e of es){relax++;if(dist[e.j]<dist[e.i]+e.w){dist[e.j]=dist[e.i]+e.w;pred[e.j]=e.i;pre[e.j]=e;changed=e.j}}if(changed===-1)break}
 if(changed!==-1){let v=changed;for(let i=0;i<z.length;i++)v=pred[v];let root=v;do{cycle.push({v:v<N?decode(v):{reset2:v-N},incoming:pre[v]});v=pred[v]}while(v!==root&&cycle.length<z.length+1);cycle.reverse();positive=true;break}
}
console.log(JSON.stringify({states:edges.length,edges:edges.reduce((a,b)=>a+b.length,0),E1,E2,opts:opts.map(x=>x.length),rounds,live:live.size,components:groups.length,cyclicGroups,relax,positive,cycle,weight:cycle.reduce((a,x)=>a+x.incoming.w,0)}));
