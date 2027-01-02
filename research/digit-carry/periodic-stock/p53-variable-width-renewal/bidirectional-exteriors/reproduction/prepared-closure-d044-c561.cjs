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

console.log(JSON.stringify(main(),null,2));
/* Executed result:
{
  "controlEdges": 636,
  "results": [
    {
      "T": 48,
      "direct": {
        "forward": 1,
        "backward": 1,
        "edges": 19998,
        "cut": true,
        "F": 4097,
        "B": 15903,
        "cols": null
      },
      "connector": {
        "forward": 1,
        "backward": 1,
        "edges": 19999,
        "cut": true,
        "F": 4097,
        "B": 15903,
        "cols": null
      }
    },
    {
      "T": 24,
      "direct": {
        "forward": 65,
        "backward": 1077,
        "edges": 19999,
        "cut": true,
        "F": 4161,
        "B": 15839,
        "cols": null
      },
      "connector": {
        "forward": 65,
        "backward": 1,
        "edges": 4161,
        "cut": false,
        "F": 65,
        "B": 4096,
        "cols": null
      }
    },
    {
      "T": 24,
      "direct": {
        "forward": 65,
        "backward": 237,
        "edges": 19999,
        "cut": true,
        "F": 4161,
        "B": 15839,
        "cols": null
      },
      "connector": {
        "forward": 65,
        "backward": 1,
        "edges": 4161,
        "cut": false,
        "F": 65,
        "B": 4096,
        "cols": null
      }
    }
  ]
}
*/

function closure(T){let p=Array.from({length:T},(_,i)=>P[i%12]),a=stock(p),S=new Set([a]),Q=[a],edges=0;for(let i=0;i<Q.length;i++){for(let [n] of adj(Q[i],false)){edges++;if(!S.has(n)){S.add(n);Q.push(n)}if(S.size>=100000||edges>=200000)return{T,states:S.size,edges,complete:false}}}return{T,states:S.size,edges,complete:true,targets:cores.filter(c=>T%c.period===0).map(c=>({period:c.period,reached:S.has(stock(Array.from({length:T},(_,i)=>c.b[i%c.period])))}))}}
console.log(JSON.stringify([12,24,36,48].map(closure),null,2));
