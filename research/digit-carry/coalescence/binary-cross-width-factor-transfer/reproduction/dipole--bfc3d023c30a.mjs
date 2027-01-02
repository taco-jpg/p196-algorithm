const ck=(x,s)=>{if(!x)throw Error(s)},P=3,cap=6;
function pulse(base,word,g){let q=[...Array(P).fill(base),...word,...Array(P).fill(base)],m=q.length,c=base>=10?1:0,l=[c],h=Array(m+1);h[m]=c;for(let x of q)l.push((x+l.at(-1))/10|0);for(let i=m-1;i>=0;i--)h[i]=(q[i]+h[i+1])/10|0;
let lo=q.map((x,i)=>(x+l[i])%10),hi=q.map((x,i)=>(x+h[i+1])%10),a=(base+c)%10,b=2*a,r=lo.map((x,i)=>x+(g?(i?hi[i-1]:a):hi[i])),i=r.findIndex(x=>x!==b);if(i<0)return {empty:true,base:b};let j=r.length-1;while(r[j]===b)j--;ck(i>0&&j<r.length-1,"strict padding");return {base:b,word:r.slice(i,j+1),d:i-P}}
function head(x,q,h2){let h1=(q+h2)/10|0,g=(x+h1)/10|0,l1=x/10|0;return {g,x:g?1+x%10:x%10+(x+h1)%10,q:g?(x+h1)%10+(q+l1)%10:(q+l1)%10+(q+h2)%10}}
let states=[],ids=new Map(),adj=[],stats={edges:0,cut:0,empty:0};function get(base,word,x,q){let k=[base,word.join(","),x,q].join(":");if(ids.has(k))return ids.get(k);let i=states.length;ids.set(k,i);states.push({base,word,x,q});adj.push([]);return i}
get(2,[1,2,3],2,2);for(let i=0;i<states.length;i++){let s=states[i];for(let h2=0;h2<2;h2++){let a=head(s.x,s.q,h2),b=pulse(s.base,s.word,a.g);if(b.empty){stats.empty++;continue}if(b.word.length>cap){stats.cut++;continue}let j=get(b.base,b.word,a.x,a.q);adj[i].push({j,g:a.g,d:b.d,h2});stats.edges++}}
let rev=states.map(()=>[]),deg=adj.map(a=>a.length);for(let i=0;i<states.length;i++)for(let e of adj[i])rev[e.j].push(i);let dead=[];for(let i=0;i<deg.length;i++)if(!deg[i])dead.push(i);for(let i=0;i<dead.length;i++)for(let j of rev[dead[i]])if(!--deg[j])dead.push(j);
let live=states.length-dead.length,path=null;if(live){let i=deg.findIndex(x=>x>0),seen=new Map(),p=[];while(!seen.has(i)){seen.set(i,p.length);let e=adj[i].find(e=>deg[e.j]);p.push({state:states[i],...e});i=e.j}path=p.slice(seen.get(i))}
let returns=states.flatMap((s,i)=>s.base===2&&s.word.join(",")==="1,2,3"&&i!==0?[{i,s,live:!!deg[i]}]:[]);
console.log(JSON.stringify({states:states.length,...stats,live,path,returns}));
