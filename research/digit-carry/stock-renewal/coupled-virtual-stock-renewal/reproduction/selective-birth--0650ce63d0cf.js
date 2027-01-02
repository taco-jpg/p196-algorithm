function main(trials=8000,horizon=160){
let seed=196;const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n};
const safe=q=>q[0]>0&&q.some(a=>a>=10)&&q.some(a=>a!==0&&a!==11);
function full(s,k=[]){let h=[],i=0;for(const [a,n,m] of s.r){const z=n+(m?(k[i++]||0):0);for(let t=0;t<z;t++)h.push(a)}return h.concat(s.c===null?[]:[s.c],h.slice().reverse())}
function step(q){let c=[0],d=[];for(const a of q){let v=a+c[c.length-1];d.push(v%10);c.push(Math.floor(v/10))}const g=c[c.length-1];if(g)d.push(g);return {c,d,g,q:d.map((a,i)=>a+d[d.length-1-i])}}
const key=s=>JSON.stringify(s);
const count=s=>s.r.filter(r=>r[2]).length;
let stats={trials:0,edges:0,multiEdges:0,zeroContacts:0,mergers:0,births:0,negativeCoordinates:0,controls:0,infeasiblePrefixes:0,shapeReturns:0,feasibleReturns:0,maxDepth:0,maxStocks:0,uniqueShapes:0};
function edge(s,birth){
 const q=full(s);if(!safe(q))return null;
 const z=step(q),h=z.q.slice(0,Math.floor(z.q.length/2));if(!safe(z.q))return null;
 let contacts=new Map(),pos=0,idx=0;
 for(const [a,n,m] of s.r){if(m){const j=pos+1,l=z.c[j],r=z.c[q.length+z.g-j];if(j<=0||j>=h.length||Math.floor((a+l)/10)!==l||Math.floor((a+r)/10)!==r||(z.g&&q[q.length-j]!==a))return null;
 const y=2*a-9*(l+r);if(y<0||y>18)return null;contacts.set(j,[y,idx++]);}pos+=n}
 // A virtual marker is NOT a baseline cell. Group it with equal adjacent symbols.
 let groups=[];function put(a,m){let t=groups[groups.length-1];if(!t||t.a!==a){t={a,n:0,ids:[]};groups.push(t)}if(m===null)t.n++;else t.ids.push(m)}
 for(let j=0;j<h.length;j++){if(contacts.has(j)){const [a,i]=contacts.get(j);put(a,i)}put(h[j],null)}
 const r=[],b=[],f=Array(idx).fill(-1);let births=0,mergers=0,zero=0;
 for(let j=0;j<groups.length;j++){const v=groups[j],marked=v.ids.length>0||(birth&&j>0&&v.n>=4);if(marked){if(j===0)return null;let k=b.length;for(const i of v.ids)f[i]=k;b.push(v.n-2);r.push([v.a,2,1]);if(v.ids.length===0)births++;if(v.ids.length>1)mergers+=v.ids.length-1;if(v.n===0)zero++;}else{if(v.n===0)throw Error("empty unmarked group");r.push([v.a,v.n,0])}}
 const t={r,c:z.q.length%2?z.q[h.length]:null};
 if(!safe(full(t))||f.some(i=>i<0)||full(t).length>260||!b.length)return null;
 if(full(t).length+2*b.reduce((a,v)=>a+v,0)!==q.length+z.g)throw Error("length accounting");
 return {t,b,f,g:z.g,births,mergers,zero};
}
function apply(e,k){let v=e.b.slice();for(let i=0;i<k.length;i++)v[e.f[i]]+=k[i];return v}
function control(s,e){let k=Array.from({length:count(s)},()=>2+rnd(7));let v=apply(e,k);if(v.some(x=>x<0))throw Error("guard");let q=full(s,k),a=step(q),b=full(e.t,v);if(a.q.join(",")!==b.join(","))throw Error("expanded mismatch");let x=BigInt(a.d.slice().reverse().join(""));let y=x+BigInt(x.toString().split("").reverse().join(""));let actual=y.toString().split("").reverse().map(Number);let target=step(b).d;if(actual.join(",")!==target.join(","))throw Error("decimal mismatch");for(let n of [x,y])if(n.toString()===n.toString().split("").reverse().join(""))throw Error("palindrome");stats.controls++}
function compose(es,n){let sets=Array.from({length:n},(_,i)=>[i]),b=Array(n).fill(0),guards=[];for(const e of es){let ns=e.b.map(()=>[]),nb=e.b.slice();for(let i=0;i<sets.length;i++){ns[e.f[i]].push(...sets[i]);nb[e.f[i]]+=b[i]}sets=ns;b=nb;for(let j=0;j<b.length;j++)if(b[j]<0)guards.push([sets[j].slice(),-b[j]])}return {sets,b,guards}}
function feasible(es,n){const {sets,b,guards}=compose(es,n);if(sets.length!==n||b.reduce((a,v)=>a+v,0)<=0)return null;let f=Array(n).fill(-1);sets.forEach((v,j)=>v.forEach(i=>f[i]=j));if(f.some(x=>x<0))throw Error("lost stock");let deg=sets.map(v=>v.length),credit=b.slice(),u=Array(n).fill(null),Q=[];for(let i=0;i<n;i++)if(!deg[i])Q.push(i);for(let a=0;a<Q.length;a++){let i=Q[a];if(credit[i]<0)return null;u[i]=credit[i];credit[f[i]]+=u[i];if(--deg[f[i]]===0)Q.push(f[i])}
 let K=1+guards.reduce((a,g)=>a+g[1],0)+credit.reduce((a,x)=>a+Math.abs(x),0);
 for(let i=0;i<n;i++)if(u[i]===null){let cyc=[i];for(let j=f[i];j!==i;j=f[j])cyc.push(j);if(cyc.reduce((a,j)=>a+credit[j],0)<0)return null;u[i]=K;for(let j=1;j<cyc.length;j++)u[cyc[j]]=u[cyc[j-1]]+credit[cyc[j]]}
 let v=u.slice();for(const e of es){v=apply(e,v);if(v.some(x=>x<0))return null}if(v.some((x,i)=>x<u[i]))return null;return {u,v}}
let witness=null,seenAll=new Set();
for(let t=0;t<trials&&!witness;t++){
 let r=[],len=5+rnd(12),prev=-1;for(let j=0;j<len;j++){let a=j===0?1+rnd(18):rnd(19);if(a===prev)a=(a+1)%19;prev=a;let m=j>0&&rnd(4)===0?1:0;r.push([a,m?2:1+rnd(3),m])}let s={r,c:rnd(3)?null:2*rnd(10)};if(!safe(full(s))||count(s)<2)continue;stats.trials++;let history=[s],es=[],seen=new Map([[key(s),0]]),possible=Array(count(s)).fill(true),offset=Array(count(s)).fill(0);
 for(let d=0;d<horizon;d++){
  stats.maxStocks=Math.max(stats.maxStocks,count(s));let e=edge(s,rnd(3)===0);if(!e)break;
  stats.edges++;if(count(s)>1)stats.multiEdges++;stats.births+=e.births;stats.mergers+=e.mergers;stats.zeroContacts+=e.zero;stats.negativeCoordinates+=e.b.filter(x=>x<0).length;if(stats.edges%17===0)control(s,e);
  const np=e.b.map(()=>false),no=e.b.slice();for(let i=0;i<possible.length;i++){np[e.f[i]]||=possible[i];no[e.f[i]]+=offset[i]}if(no.some((x,i)=>x<0&&!np[i])){stats.infeasiblePrefixes++;break}possible=np;offset=no;
  es.push(e);s=e.t;history.push(s);let k=key(s);if(seenAll.size<250000)seenAll.add(k);stats.maxDepth=Math.max(stats.maxDepth,d+1);
  if(seen.has(k)){stats.shapeReturns++;let j=seen.get(k),cyc=es.slice(j),w=feasible(cyc,count(s));if(w){stats.feasibleReturns++;witness={shape:s,edges:cyc,...w};break}}seen.set(k,d+1);
 }
}
stats.uniqueShapes=seenAll.size;return {stats,seed,witness,trials,horizon};
}
console.log(JSON.stringify(main(Number(process.argv[2]||8000),Number(process.argv[3]||160)),null,2));
