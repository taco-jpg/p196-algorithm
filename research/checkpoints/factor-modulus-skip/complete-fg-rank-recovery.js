const assert=require('node:assert/strict');
// Complete finite two-ended graph for first-overlap nonzero-LSD F,G recovery.
let P=[],idx=new Map;for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let L=0;L<2;L++)for(let H=0;H<2;H++)for(let d=0;d<10;d++){idx.set([l,h,L,H,d].join(),P.length);P.push([l,h,L,H,d])}
let E=Array.from({length:P.length},()=>Array.from({length:19},()=>[])),I=Array.from({length:P.length},()=>Array.from({length:19},()=>[]));
for(let i=0;i<P.length;i++){let [l,h,L,H,d]=P[i];for(let q=0;q<=18;q++)for(let j=0;j<2;j++){let ll=+(q+l>=10),hh=+(q+j>=10);if(h!==hh)continue;let r=2*q+l+j-10*(ll+hh);for(let J=0;J<2;J++){let LL=+(r+L>=10),HH=+(r+J>=10);if(H!==HH)continue;let Y=d+r+L-10*LL,D=r+J-10*HH,to=idx.get([ll,j,LL,J,D].join());if(Y>=0&&Y<=18){E[i][q].push([Y,to]);I[to][q].push([Y,i])}}}}
let init=idx.get("0,0,0,1,1");
function digits(h,l,delta,H){let a=delta+H-10*h,raw=-delta+l,L=raw<0?-1:0,b=raw-10*L;if(a<0||a>9||b<0||b>9)return null;return [H,L,a,b]}
let S=[],id=new Map(),edges=[],ends=[],roots=[];function node(s){let k=s.join();if(!id.has(k)){id.set(k,S.length);S.push(s)}return id.get(k)}
for(let b=1;b<=9;b++){let q0=10-b,c=2*(b-1),delta=10-b;for(let [y,x] of E[init][q0])for(let l=0;l<2;l++)for(let L=0;L<2;L++){
 let h=+(c+l>=10),c1=2*((c+l)%10),H=+(c1+L>=10),d=18-y-(c1+L-10*H);if(d<0||d>9)continue;
 let term=idx.get([l,h,L,H,d].join());for(let B of [0,-1]){let z=digits(0,0,delta,B);if(z){let t=node([x,term,z[0],z[1],z[2]]);roots.push({id:t,b,y,delta,port0:x,term})}}
}}
function matches(a,b,q){let out=[];for(let [y,x] of E[a][q])for(let [w,t] of I[b][18-q])if(y+w===18)out.push([x,t,y]);return out}
for(let i=0;i<S.length;i++){let [a,b,h,l,p]=S[i],e=[];
 if(h===l){
 if(E[a][9].some(([y,x])=>y===9&&x===b))ends.push({i,odd:false});
 let q=9+p-(h===-1?9:0);if(q>=0&&q<=18)for(let [y,x] of E[a][q])if(I[b][18-q].some(([w,t])=>w===18-y&&t===x))ends.push({i,odd:true,q,y});
 }
 for(let d=-9;d<=9;d++)for(let H of [0,-1]){let z=digits(h,l,d,H);if(!z)continue;let q=9+p-z[3];if(q<0||q>18)continue;for(let [x,t,y] of matches(a,b,q)){let j=node([x,t,z[0],z[1],z[2]]);e.push([j,d,H,y])}}
 edges.push(e);
}
let live=new Set(ends.map(x=>x.i)),n;do{n=live.size;for(let i=0;i<S.length;i++)if(edges[i].some(e=>live.has(e[0])))live.add(i)}while(live.size!==n);
let rootsLive=roots.filter(r=>live.has(r.id));assert.equal(roots.length,96);assert.equal(S.length,2716);assert.equal(edges.reduce((a,b)=>a+b.length,0),4677);assert.equal(ends.length,15);assert.equal(live.size,156);assert.equal(rootsLive.length,4);
assert.deepEqual([...new Set(rootsLive.map(x=>x.b+":"+x.y))].sort(),["3:6","5:1","5:2"]);
for(let r of rootsLive){
 let pre=r.b===3?[10]:r.y===1?[0]:[1,10],todo=[[r.id,0]],seen=new Set([r.id+":0"]);
 for(let [i,k] of todo){for(let e of edges[i])if(live.has(e[0])){assert.equal(e[3],pre[k]??9);let l=Math.min(pre.length,k+1),key=e[0]+":"+l;if(!seen.has(key)){seen.add(key);todo.push([e[0],l])}}
 for(let end of ends.filter(t=>t.i===i)){if(end.odd){assert.equal(end.y,pre[k]??9);assert(Math.min(pre.length,k+1)===pre.length)}else assert.equal(k,pre.length)}}
}
console.log('PASS complete all-b FG graph: three output anti prefix types only.');
// b3 exact finite certificate with one 10-coefficient loop and two terminal phases.
const data={"root":{"id":60,"b":3,"y":6,"delta":7,"port0":76,"term":4},"rootState":[[0,1,1,1,6],[0,0,0,0,4],0,-1,7],"end":{"i":570,"odd":true,"q":2,"y":9},"terminalState":[[0,0,1,0,3],[1,1,1,0,3],-1,-1,2],"cut":197,"cutState":[[1,1,1,0,3],[0,0,1,0,3],0,-1,9],"prefix":[{"state":[[0,1,1,1,6],[0,0,0,0,4],0,-1,7],"delta":9,"H":0,"y":10}],"loop":[{"state":[[1,1,1,0,3],[0,0,1,0,3],0,-1,9],"delta":3,"H":0,"y":9},{"state":[[1,0,0,1,6],[1,0,0,1,6],0,-1,3],"delta":3,"H":-1,"y":9},{"state":[[0,0,1,0,3],[1,1,1,0,3],-1,-1,2],"delta":0,"H":-1,"y":9},{"state":[[0,1,0,0,5],[0,1,1,1,5],-1,-1,9],"delta":-7,"H":-1,"y":9},{"state":[[1,0,0,0,4],[1,0,1,1,4],-1,0,2],"delta":-9,"H":0,"y":9},{"state":[[0,0,0,1,6],[1,1,0,1,6],0,0,1],"delta":6,"H":-1,"y":9},{"state":[[0,1,1,0,3],[0,1,1,0,3],-1,-1,5],"delta":-3,"H":0,"y":9},{"state":[[1,1,0,1,6],[0,0,0,1,6],0,0,7],"delta":0,"H":0,"y":9},{"state":[[1,0,1,1,4],[1,0,0,0,4],0,0,0],"delta":7,"H":0,"y":9},{"state":[[0,1,1,1,5],[0,1,0,0,5],0,-1,7],"delta":9,"H":0,"y":9}],"suffix":[{"state":[[1,1,1,0,3],[0,0,1,0,3],0,-1,9],"delta":3,"H":0,"y":9},{"state":[[1,0,0,1,6],[1,0,0,1,6],0,-1,3],"delta":3,"H":-1,"y":9}],"p0":9,"inc":20,"suffix2":[{"state":[[1,1,1,0,3],[0,0,1,0,3],0,-1,9],"delta":3,"H":0,"y":9},{"state":[[1,0,0,1,6],[1,0,0,1,6],0,-1,3],"delta":3,"H":-1,"y":9},{"state":[[0,0,1,0,3],[1,1,1,0,3],-1,-1,2],"delta":0,"H":-1,"y":9},{"state":[[0,1,0,0,5],[0,1,1,1,5],-1,-1,9],"delta":-7,"H":-1,"y":9},{"state":[[1,0,0,0,4],[1,0,1,1,4],-1,0,2],"delta":-9,"H":0,"y":9},{"state":[[0,0,0,1,6],[1,1,0,1,6],0,0,1],"delta":6,"H":-1,"y":9},{"state":[[0,1,1,0,3],[0,1,1,0,3],-1,-1,5],"delta":-3,"H":0,"y":9}],"terminal2":[[1,1,0,1,6],[0,0,0,1,6],0,0,7],"end2":{"i":1451,"odd":true,"q":16,"y":9}};
function physical(P0,q,y,P1){let i=idx.get(P0.join()),j=idx.get(P1.join());assert(E[i][q].some(([Y,J])=>Y===y&&J===j))}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function segment(seg,end){for(let i=0;i<seg.length;i++){let {state,delta,H,y}=seg[i],next=seg[i+1]?.state??end;
 let [l,r,h,b,p]=state,[L,R,H1,B,A]=next,z=digits(h,b,delta,H);assert.deepEqual([H1,B,A],z.slice(0,3));let q=9+p-z[3];physical(l,q,y,L);physical(R,18-q,18-y,r);}}
assert(same(data.prefix[0].state,data.rootState));physical(P[init],7,6,data.rootState[0]);
assert.deepEqual(data.rootState.slice(2),[0,-1,7]);assert.deepEqual(digits(0,0,7,0),[0,-1,7,3]);
assert.deepEqual(data.rootState[1],[0,0,0,0,4]); // center4 -> flat center8 -> growth last12
segment(data.prefix,data.cutState);assert(same(data.loop[0].state,data.cutState));segment(data.loop,data.cutState);
assert(same(data.suffix[0].state,data.cutState)&&same(data.suffix2[0].state,data.cutState));
segment(data.suffix,data.terminalState);segment(data.suffix2,data.terminal2);
for(let t of [data.terminalState,data.terminal2]){let [l,r,h,b,p]=t;assert.equal(h,b);let q=9+p-(b===-1?9:0),x=q===2?[0,1,0,1,6]:[1,0,1,0,3];physical(l,q,9,x);physical(x,18-q,9,r)}
const rev=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+rev(n);
let rows=0;
for(let j=0;j<2;j++)for(let k=0;k<=12;k++){
 let suff=j?data.suffix2:data.suffix,ds=[7,...data.prefix.map(x=>x.delta),...Array.from({length:k},()=>data.loop.map(x=>x.delta)).flat(),...suff.map(x=>x.delta)],p=2*ds.length+1,Q=10n**BigInt(p),V=Q/100n;
 assert.equal(p,9+10*j+20*k);
 const E=ds.reduce((v,x,i)=>v+BigInt(x)*(10n**BigInt(p-1-i)-10n**BigInt(i)),0n),D=BigInt(ds.map(x=>Math.max(0,x)).join('')+'0'+[...ds].reverse().map(x=>Math.max(0,-x)).join(''));
 assert.equal(D-rev(D),E);
 let n=(D+1n)*(Q-1n),N=F(n),Y=F(N),Z=F(Y),U=F(Z);
 assert.equal(N,(Q+E+1n)*(Q-1n));assert.equal(String(N).length,2*p+1);assert.equal(String(Y).length,2*p+1);assert.equal(String(Z).length,2*p+2);
 for(let x of [n,N,Y,Z,U])assert.notEqual(x,rev(x));
 let s=String(Z),q=[];for(let i=0;i<p+1;i++)q.push(+s[i]+ +s[s.length-1-i]);assert.deepEqual(q,[6,10,...Array(p-3).fill(9),8,12]);
 assert.equal(U,(710n*V-6n)*(10n*Q-1n));
 let Dnew=710n*V-7n;assert.equal(rev(Dnew),400n*V-93n);assert.equal(Dnew+10n*Q-rev(Dnew),1310n*V+86n);
 rows+=4;
}
console.log('PASS b3 all-pump certificate, '+rows+' literal true transitions; next overlap E=310P+86.');
