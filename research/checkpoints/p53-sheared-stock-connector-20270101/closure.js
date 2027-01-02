// Node.js. Exact forward closure; no external dependencies.
const G=[0,0,1,0,0,0,1,0,0,0,1,0],P=[1,0,1,0,0,1,0,1,0,1,1,0];
const enc=(l,h,z)=>22*l+11*h+z+1,key=a=>String.fromCharCode(...a),un=s=>Array.from(s,c=>c.charCodeAt(0));
const stock=(b,d)=>key(b.map((l,t)=>enc(l,1-l,G[t%12]?9*l:-1)).concat(Array(d).fill(9)));
function tab(g){let a=Array.from({length:44},()=>Array.from({length:19},()=>[]));for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let z=g?0:-1;z<=(g?9:-1);z++)for(let q=0;q<19;q++)for(let v=0;v<2;v++){let u=+(q+l>=10),A=q+l-10*u,B=q+v-10*h;if(B<0||B>9)continue;let x=enc(l,h,z),y=enc(u,v,g?B:-1),k=A+(g?z:B);a[x][q].push([k,y])}return a}
const tabs=[tab(0),tab(1)];
function* adj(s,T,d){let a=un(s),m=a.slice(T),ts=a.slice(0,T).map((x,t)=>tabs[G[t%12]][x]),out=Array(T);let R=Array(T+1);R[T]=1<<m[0];for(let j=T-1;j>=0;j--){let mask=0;for(let q=0;q<19;q++)if(ts[j][q].some(([k])=>R[j+1]&(1<<k)))mask|=1<<q;R[j]=mask}
function* walk(j,q,q0){if(j===T){yield key(out.concat(m.slice(1),q0));return}for(let [k,y] of ts[j][q])if(R[j+1]&(1<<k)){out[j]=y;yield*walk(j+1,k,q0)}}
for(let q0=0;q0<19;q0++)if(R[0]&(1<<q0))yield*walk(0,q0,q0)}
function closure(T,d,cap){let a=stock(Array.from({length:T},(_,i)=>P[i%12]),d),S=new Set([a]),Q=[a],edges=0,processed=0,cut=false;outer:for(let i=0;i<Q.length;i++){processed++;for(let n of adj(Q[i],T,d)){edges++;if(!S.has(n)){S.add(n);Q.push(n)}if(S.size>=cap){cut=true;break outer}}}return{T,d,states:S.size,edges,processed,cut,opposingStocks:Q.filter(s=>{let b=un(s);return b.slice(T).every(x=>x===9)&&b.slice(0,T).every((x,t)=>{let l=Math.floor(x/22);return x===enc(l,1-l,G[t%12]?9*l:-1)})}).length}}
for(let T of [24,48])for(let d=1;d<=T/8;d++)console.log(JSON.stringify(closure(T,d,T===24?500000:150000)));
