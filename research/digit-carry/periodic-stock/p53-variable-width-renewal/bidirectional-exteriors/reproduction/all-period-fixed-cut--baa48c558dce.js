/*
All temporal multiples of P53: exact fixed-cut rigidity.
A temporal path at the P53 stock port of period 12m gives a closed walk
of length m in the 19-vertex twelve-phase coefficient relation R.
The only cyclic vertices of R are 6 and 9, with no mutual reachability.
Hence the coefficient at every block boundary is the same 6 or 9.
In the 9 case the sole 12-phase return is the all-nine loop and the
destination stock port is identical. In the 6 case each block independently
chooses one of the eight enumerated ports. A further spatial column would
give a closed walk in U, the union of their twelve-phase relations.
U is acyclic (indeed its only edges go from 1 or 3 to 7,8,9,10).
Therefore such a column is a dead end for every m >= 1.
All eight dead port variants fail to be an opposing stock port, since their
first phase has l=h=0. Thus any finite fixed-cut connector from the P53
stock to an opposing stock port consists exclusively of nine columns
and has the identical port schedule, for every temporal multiple of 12.
None of the three discovered core schedules equals P repeated, so no fixed
connector at any common temporal multiple can join them. This is an
all-period mathematical argument conditional on the exactly enumerated
finite local tables, not a Lean proof or an exclusion of moving cuts.
Reproduction: node all-period-fixed-cut.js.
Executed certificate:
{"R":[0,0,0,0,512,512,262140,0,0,512,0,0,0,0,0,0,0,0,0],"cycles":[6,9],"dead":8,"U":[0,1920,0,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"deadCycles":[]}
*/
// Node.js; exact cyclic column constraints, bounded search only.
const cores=[{"period":48,"root":[17,12,14,14,12,17],"b":[0,0,0,1,1,1,0,1,1,1,1,0,0,0,1,0,0,0,0,1,1,1,0,1,1,1,1,0,0,0,1,0,0,0,0,1,1,1,0,1,1,1,1,0,0,0,1,0],"r":[0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0]},{"period":24,"root":[0,3,15,9,14,9,15,3,0],"b":[1,1,1,0,1,0,1,0,1,1,1,0,1,0,1,0,1,1,1,0,1,0,1,0],"r":[0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0]},{"period":24,"root":[12,9,1,10,14,14,10,1,9,12],"b":[0,1,0,1,0,0,0,1,0,1,0,1,0,0,0,1,0,1,0,1,0,0,0,1],"r":[0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0]}];
const G=[0,0,1,0,0,0,1,0,0,0,1,0],P=[1,0,1,0,0,1,0,1,0,1,1,0];
const enc=(l,h,z)=>22*l+11*h+z+1,key=a=>String.fromCharCode(...a),un=s=>Array.from(s,c=>c.charCodeAt(0));
const stock=b=>key(b.map((l,t)=>enc(l,1-l,G[t%12]?9*l:-1)));
const root=T=>key(Array.from({length:T},(_,t)=>enc(0,G[t%12],G[t%12]?1:-1)));
function tab(g,back){let a=Array.from({length:44},()=>Array.from({length:19},()=>[]));for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let z=g?0:-1;z<=(g?9:-1);z++)for(let q=0;q<19;q++)for(let v=0;v<2;v++){let u=+(q+l>=10),A=q+l-10*u,B=q+v-10*h;if(B<0||B>9)continue;let x=enc(l,h,z),y=enc(u,v,g?B:-1),k=A+(g?z:B);a[back?y:x][q].push([k,back?x:y])}return a}
const tabs=[[tab(0,0),tab(1,0)],[tab(0,1),tab(1,1)]];
function* adj(s,back,pos=false){let a=un(s),T=a.length,ts=a.map((x,t)=>tabs[+back][G[t%12]][x]),r=0;for(let i=1;i<T;i++)if(ts[i].filter(x=>x.length).length<ts[r].filter(x=>x.length).length)r=i;ts=ts.slice(r).concat(ts.slice(0,r));let out=Array(T),qs=Array(T);
for(let q0=+pos;q0<19;q0++){let R=Array(T+1);R[T]=1<<q0;for(let j=T-1;j>=0;j--){let m=0;for(let q=+pos;q<19;q++)if(ts[j][q].some(([k])=>R[j+1]&(1<<k)))m|=1<<q;R[j]=m}if(!(R[0]&(1<<q0)))continue;
function* walk(j,q){if(j===T){yield[key(out),qs.slice()];return}let i=(j+r)%T;qs[i]=q;for(let [k,y] of ts[j][q])if(R[j+1]&(1<<k)){out[i]=y;yield*walk(j+1,k)}}yield*walk(0,q0)}}
function search(a,z,positive,cap=20000){let F=new Map([[a,null]]),B=new Map([[z,null]]),f=[a],r=[z],edges=0,forward=0,backward=0,hit=null,cut=false;if(a===z)hit=a;
while(!hit&&f.length&&r.length&&!cut){let back=r.length<f.length,front=back?r:f,m=back?B:F,o=back?F:B,nx=[];for(let s of front){if(back)backward++;else forward++;for(let [n,q] of adj(s,back,positive&&!back&&s===a)){edges++;if(!m.has(n)){m.set(n,[s,q]);nx.push(n);if(o.has(n)){hit=n;break}}if(F.size+B.size>=cap||edges>=100000){cut=true;break}}if(hit||cut)break}if(back)r=nx;else f=nx}
let cols=null;if(hit){cols=[];let x=hit;while(F.get(x)){let [p,q]=F.get(x);cols.unshift(q);x=p}x=hit;while(B.get(x)){let [p,q]=B.get(x);cols.push(q);x=p}if(positive&&cols[0]?.some(q=>q===0))cols=null}return{forward,backward,edges,cut,F:F.size,B:B.size,cols}}
function norm(a,c){let d=[];for(let q of a){let x=q+c;d.push(x%10);c=+(x>=10)}return[d,c]}
function eq(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i])}
function control(){let h=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],orig=h.slice(),H=[];
for(let t=0;t<12;t++){H.push(h.concat(Array(53-h.length).fill(9)));let [d,p]=norm(h,0),[e,g]=norm(h.slice().reverse(),1-p);if(p!==P[t]||g!==G[t])throw Error("control port");e.reverse();if(g){d.push(9*(1-p));e.unshift(1)}h=d.map((x,i)=>x+e[i]);while(h.at(-1)===9)h.pop()}if(!eq(h,orig))throw Error("control lap");
let s=root(12);for(let i=0;i<53;i++){let a=un(s),out=[];for(let t=0;t<12;t++){let q=H[t][i],k=H[(t+1)%12][i],opts=tabs[0][G[t]][a[t]][q].filter(x=>x[0]===k); // exact high incoming carry from suffix
let tail=H[t].slice(i+1).reverse(),v=norm(tail,1-P[t])[1];let y=opts.find(x=>Math.floor(x[1]/11)%2===v);if(!y)throw Error("control edge "+i+" "+t);out.push(y[1])}let n=key(out);for(let t=0;t<12;t++){let q=H[t][i],k=H[(t+1)%12][i];if(!tabs[1][G[t]][out[t]][q].some(([kk,x])=>kk===k&&x===a[t]))throw Error("inverse")};s=n}if(s!==stock(P))throw Error("control endpoint");return 53*12}
function main(){let controlEdges=control();let results=cores.map(c=>{let T=c.period,p=Array.from({length:T},(_,t)=>P[t%12]);return{T,direct:search(root(T),stock(c.b),true),connector:search(stock(p),stock(c.b),false)}});return{controlEdges,results}}
function relation(s){let a=un(s),M=Array.from({length:19},(_,q)=>1<<q);for(let t=0;t<a.length;t++){let T=tabs[0][G[t%12]][a[t]],N=Array(19).fill(0);for(let q=0;q<19;q++)for(let v=0;v<19;v++)if(M[q]&(1<<v))for(let [k] of T[v])N[q]|=1<<k;M=N}return M}
function reach(M){let A=M.slice();for(let k=0;k<19;k++)for(let q=0;q<19;q++)if(A[q]&(1<<k))A[q]|=A[k];return A}
function verify(){let s=stock(P),R=relation(s),A=reach(R),cycles=A.flatMap((v,q)=>v&(1<<q)?[q]:[]),all=[...adj(s,false)],dead=all.filter(([x])=>x!==s),U=Array(19).fill(0);for(let [x] of dead){let M=relation(x);for(let q=0;q<19;q++)U[q]|=M[q]}let B=reach(U),deadCycles=B.flatMap((v,q)=>v&(1<<q)?[q]:[]);if(cycles.join()!=="6,9"||(A[6]&(1<<9))&&(A[9]&(1<<6))||all.length!==9||dead.length!==8||new Set(dead.map(([x])=>x)).size!==8||dead.some(([,q])=>q[0]!==6)||all.filter(([x,q])=>x===s&&q.every(v=>v===9)).length!==1||deadCycles.length)throw Error("certificate");return{R,cycles,dead:dead.length,U,deadCycles}}

console.log(JSON.stringify(verify(),null,2));
