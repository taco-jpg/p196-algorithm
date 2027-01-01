// Exact backwards virtual-contact synthesis, standalone Node.js.
function main(trials=10000,horizon=100,beam=12){
let rng=1962027;const rand=n=>{rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n};
const stats={trials:0,attempts:0,dpViable:0,edges:0,virtual:0,oneCell:0,controls:0,duplicate:0,shapeReturns:0,renewals:0,maxDepth:0,stockCounts:{},growthEdges:0,uniqueShapes:0};
const key=s=>JSON.stringify(s);
function full(s,k=[]){let h=[],i=0;for(const [a,n,m] of s.r)for(let j=0,z=n+(m?(k[i++]||0):0);j<z;j++)h.push(a);return h.concat(s.c===null?[]:[s.c],h.slice().reverse())}
function norm(q){let d=[],c=0;for(const a of q){let x=a+c;d.push(x%10);c=Math.floor(x/10)}if(c)d.push(c);return {d,g:c,q:d.map((x,i)=>x+d[d.length-1-i])}}
function safe(q){return q.length>0&&q[0]>0&&q.some(x=>x>=10)&&q.some(x=>x!==0&&x!==11)}
function shape(q){let h=q.slice(0,q.length>>1),r=[];for(const a of h){let x=r[r.length-1];if(x&&x[0]===a)x[1]++;else r.push([a,1,0])}let can=r.map((x,i)=>x[1]>=2&&(x[0]%2===0||x[0]===9)?i:-1).filter(i=>i>=0);if(!can.length)return null;let n=1+rand(Math.min(3,can.length));while(n--){let i=can.splice(rand(can.length),1)[0];r[i][1]=2;r[i][2]=1}return {r,c:q.length%2?q[q.length>>1]:null}}
const tab=[[],[]];for(let g=0;g<=1;g++){for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let z=0;z<(g?10:1);z++){let p=(l*2+h)*10+z;tab[g][p]=Array.from({length:19},()=>[]);for(let q=0;q<=18;q++)for(let v=0;v<2;v++){if(Math.floor((q+v)/10)!==h)continue;let u=Math.floor((q+l)/10),A=(q+l)%10,B=(q+v)%10,y=A+(g?z:B),p2=(u*2+v)*10+(g?B:0);tab[g][p][y].push([q,p2])}}}
function inverse(t,g,randomCut){
 stats.attempts++;
 let target=full(t),h=target.slice(0,target.length>>1),m=h.length-(g&&t.c===null?1:0);if(m<1)return null;
 let tokens=[],j=0,id=0,extra=h[m],odd=g?t.c===null:t.c!==null;
 // insert zero-width variable tokens at an exact position in each target run
 for(const [a,n,mark] of t.r){let cut=mark?(randomCut?rand(3):1):-1;cut=mark?Math.min(n,Math.max(j===0?1:0,cut)):cut;if(mark&&j+cut>m)return null;
 for(let i=0;i<=n;i++){if(i===cut){tokens.push([a,id++]);stats.virtual+=0}if(i<n&&j+i<m)tokens.push([a,-1])}j+=n}
 function terminal(p){let l=p>=20?1:0,H=(p/10|0)%2,z=p%10;if(!odd){if(l!==H)return [];if(g&&t.c!==2*z)return [];return [null]}let out=[];for(let c=0;c<=18;c+=2){if(Math.floor((c+l)/10)!==H)continue;let C=(c+l)%10;if(g?C+z===extra:2*C===t.c)out.push(c)}return out}
 let memo=Array.from({length:tokens.length+1},()=>new Int8Array(40).fill(-1));
 function opts(i,p){let [y,tag]=tokens[i];return tab[g][p][y].filter(([q,n])=>(tag<0||(p===n&&(q===9?y===9:q%2===0)))&&(i!==0||q>0))}
 function viable(i,p){let v=memo[i][p];if(v!==-1)return !!v;let ok=i===tokens.length?terminal(p).length>0:opts(i,p).some(([,n])=>viable(i+1,n));memo[i][p]=+ok;return ok}
 let p=g?11:0;if(!viable(0,p))return null;stats.dpViable++;
 let groups=[];for(let i=0;i<tokens.length;i++){let [y,tag]=tokens[i],o=opts(i,p).filter(([,n])=>viable(i+1,n));let [q,n]=o[rand(o.length)];let a=groups[groups.length-1];if(!a||a.q!==q){a={q,n:0,ids:[]};groups.push(a)}if(tag>=0)a.ids.push(tag);else a.n++;p=n}
 let centers=terminal(p),c=centers[rand(centers.length)],r=[],b=[],ids=[];for(const a of groups){if(a.ids.length>1)return null;if(a.ids.length){r.push([a.q,2,1]);b.push(a.n-2);ids.push(a.ids[0]);}else r.push([a.q,a.n,0])}
 if(ids.some((v,i)=>v!==i)||b.length!==id)return null;let s={r,c};if(!safe(full(s))||full(s).length>180)return null;
 // backward source reserve = target reserve + b. Both reserve vectors must be nonnegative.
 if(full(s).length+2*b.reduce((a,x)=>a+x,0)+g!==target.length)throw Error("length");
 stats.edges++;stats.growthEdges+=g;stats.virtual+=b.filter(x=>x===-2).length;stats.oneCell+=b.filter(x=>x===-1).length;
 if(stats.edges%11===0){for(let z=0;z<2;z++){let v=b.map(x=>Math.max(0,-x)+rand(9)),u=v.map((x,i)=>x+b[i]);let Q=full(s,u),Y=norm(Q),R=full(t,v);if(Y.g!==g||Y.q.join(",")!==R.join(","))throw Error("physical mismatch");let X=BigInt(Y.d.slice().reverse().join("")),W=X+BigInt(X.toString().split("").reverse().join(""));if(W.toString()!==norm(R).d.slice().reverse().join(""))throw Error("integer mismatch");if([X,W].some(n=>n.toString()===n.toString().split("").reverse().join("")))throw Error("unsafe");stats.controls++}}
 return {s,b,g}
}
let witness=null,all=new Set();
for(let trial=0;trial<trials&&!witness;trial++){
 let h=Array.from({length:3+rand(16)},(_,i)=>i?rand(19):1+rand(18));for(let j=0,n=1+rand(3);j<n;j++){let a=rand(10)*2;if(rand(3)===0)a=9;h.splice(1+rand(h.length),0,...Array(3+rand(9)).fill(a))}let q=h.concat(rand(2)?[2*rand(10)]:[],h.slice().reverse());
 for(let i=0,n=rand(30);i<n;i++)q=norm(q).q;
 let t=shape(q);if(!t||!safe(full(t)))continue;stats.trials++;let n=t.r.filter(a=>a[2]).length;stats.stockCounts[n]=(stats.stockCounts[n]||0)+1;
 let frontier=[{t,states:[t],es:[],ks:new Map([[key(t),0]])}];
 for(let depth=0;depth<horizon&&frontier.length&&!witness;depth++){
  let next=[],dedup=new Set();
  for(const path of frontier){for(let a=0;a<12;a++){let e=inverse(path.t,a%2,a>=4);if(!e)continue;let k=key(e.s);if(all.size<200000)all.add(k);stats.maxDepth=Math.max(stats.maxDepth,depth+1);
   if(path.ks.has(k)){stats.shapeReturns++;let j=path.ks.get(k),es=path.es.slice(j).concat(e),b=Array(n).fill(0);for(let x of es)x.b.forEach((v,i)=>b[i]+=v);if(b.every(x=>x<=0)&&b.some(x=>x<0)){stats.renewals++;witness={states:path.states.slice(j).concat(e.s),es,b};break}}
   if(dedup.has(k)){stats.duplicate++;continue}dedup.add(k);let ks=new Map(path.ks);ks.set(k,path.states.length);next.push({t:e.s,states:path.states.concat(e.s),es:path.es.concat(e),ks});
  }if(witness)break}
  // Favor short shapes, but preserve alternatives. This is deliberately heuristic.
  next.sort((a,b)=>full(a.t).length-full(b.t).length);frontier=next.slice(0,beam)
 }
}
stats.uniqueShapes=all.size;return {trials,horizon,beam,rng:rng>>>0,stats,witness}
}
console.log(JSON.stringify(main(...process.argv.slice(2).map(Number)),null,2));
