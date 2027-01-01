// Exact h4 older GF^4 stack + variable current G alias of extreme pulse.
// All adjacent cuts physical; old source odd, alias source even.
const h=4,n=5,ALL=31,bit=(x,i)=>(x>>i)&1;
const P=[1,7,2,8,0,9],Q=[8,0,9,1,7,2],C=[1,7,2,8,-1,-1,1,7,2];
const assert=(x,m)=>{if(!x)throw Error(m)};
let states=[],ids=new Map(),ac=new Map(),wc=new Map(),work=0,maxwork=20000000,maxV=100000;
function intern(l,H,d,la,ha,m){let k=[l,H,d,la,ha,m].join(',');if(!ids.has(k)){if(states.length>=maxV)throw Error('state cap');ids.set(k,states.length);states.push({l,H,d,la,ha,m})}return ids.get(k)}
let start=intern(0,1,1,0,1,0);
let F=Array.from({length:19},(_,y)=>Array.from({length:4},(_,p)=>{let l=p&1,H=p>>1,R=[];for(let q=0;q<=18;q++)for(let hp=0;hp<=1;hp++){let lp=+(q+l>=10),a=(q+l)%10,b=(q+hp)%10;if(H===+(q+hp>=10)&&a+b===y)R.push({q,lp,hp,diff:a!==b})}return R}));
function opts(st,z){let R=[];for(let q=0;q<=18;q++)for(let hp=0;hp<=1;hp++){let lp=+(q+st.la>=10);if(st.ha===+(q+hp>=10)&&q-10*st.ha+lp===z)R.push({q,lp,hp})}return R}
function advance(i,z){
 let key=i+':'+z;if(ac.has(key))return ac.get(key);let st=states[i],R=new Map();
 function dfs(t,y,l,H,m,la,ha,Q){
  if(++work>maxwork)throw Error('work cap');let lo=bit(st.l,t),hi=bit(st.H,t);
  if(t===0){let a=y-st.d;if(a<0||a>9)return;
   for(let q=0;q<=18;q++)if((q+lo)%10===a)for(let hp=0;hp<=1;hp++)if(hi===+(q+hp>=10)){
    let lp=+(q+lo>=10),b=(q+hp)%10,j=intern(l|lp,H|hp,b,la,ha,m|(a!==st.d?1:0));if(!R.has(j))R.set(j,{j,q,Q})}
  }else for(let e of F[y][lo+2*hi])dfs(t-1,e.q,l|(e.lp<<t),H|(e.hp<<t),m|(e.diff?1<<t:0),la,ha,Q);
 }
 for(let q of opts(st,z))dfs(h,q.q,0,0,st.m,q.lp,q.hp,q.q);
 let r=[...R.values()];ac.set(key,r);return r;
}
function word(i,zs){let k=i+':'+zs.join(',');if(wc.has(k))return wc.get(k);let R=new Map([[i,{a:[],b:[]}]]);for(let z of zs){let T=new Map();for(let [v,path] of R)for(let e of advance(v,z))if(!T.has(e.j))T.set(e.j,{a:path.a.concat(e.q),b:path.b.concat(e.Q)});R=T;if(!R.size)break}wc.set(k,R);return R}
function final(i){
 let st=states[i],res=null;
 function dfs(t,y,l,H,m,Q){
  if(++work>maxwork)throw Error('work cap');let lo=bit(st.l,t),hi=bit(st.H,t);
  if(t===0){
   if((l&30)!==(H&30))return;
   for(let c=0;c<=18;c+=2){let a=(c+lo)%10;if(hi===+(c+lo>=10)&&a+st.d===y&&(m|(a!==st.d?1:0))===ALL){res={c,Q};return}}
  }else for(let e of F[y][lo+2*hi]){dfs(t-1,e.q,l|(e.lp<<t),H|(e.hp<<t),m|(e.diff?1<<t:0),Q);if(res)return}
 }
 for(let q of opts(st,9))if(q.lp===q.hp){dfs(h,q.q,0,0,st.m,q.q);if(res)return res}
 return null;
}
let R=word(start,[9,...P,...P]),initial=R.size;
let V=[],vi=new Map(),E=[],queue=[],terms=new Map(),prefix=new Map(R);
function node(i,p){let k=i+':'+p;if(!vi.has(k)){if(V.length>=maxV)throw Error('vertex cap');vi.set(k,V.length);V.push({i,p});E.push([]);queue.push(V.length-1)}return vi.get(k)}
let starts=[...R.keys()].map(i=>node(i,0));
function edge(v,j,p,s,path){let u=node(j,p);E[v].push({u,s,path})}
for(let qi=0;qi<queue.length;qi++){
 let v=queue[qi],{i,p}=V[v];
 if(p===0){for(let [j,x] of word(i,P))edge(v,j,0,'P',x);for(let [j,x] of word(i,C.concat(Q,Q)))edge(v,j,1,'CQQ',x)}
 else{
  for(let [j,x] of word(i,Q))edge(v,j,1,'Q',x);
  for(let [j,x] of word(i,[8,0])){let f=final(j);if(f){terms.set(v,{path:x,c:f.c,Q:f.Q});break}}
 }
}
let back=V.map(()=>[]);E.forEach((es,v)=>es.forEach(e=>back[e.u].push(v)));
let live=new Set(terms.keys()),todo=[...live];for(let i=0;i<todo.length;i++)for(let v of back[todo[i]])if(!live.has(v)){live.add(v);todo.push(v)}
let vis=new Set(),order=[];
for(let root of live)if(!vis.has(root)){let stack=[[root,0]];vis.add(root);while(stack.length){let top=stack[stack.length-1],v=top[0],es=E[v];if(top[1]<es.length){let u=es[top[1]++].u;if(live.has(u)&&!vis.has(u)){vis.add(u);stack.push([u,0])}}else{stack.pop();order.push(v)}}}
let comp=new Map(),groups=[];for(let v of order.reverse())if(!comp.has(v)){let group=[],stack=[v],id=groups.length;comp.set(v,id);while(stack.length){let x=stack.pop();group.push(x);for(let u of back[x])if(live.has(u)&&!comp.has(u)){comp.set(u,id);stack.push(u)}}groups.push(group)}
let cyc=new Set();for(let [i,g] of groups.entries())if(g.length>1||E[g[0]].some(e=>e.u===g[0]))cyc.add(i);
let prev=new Map(),todo2=[];
for(let v of starts)if(live.has(v)){let m=cyc.has(comp.get(v))?1<<V[v].p:0,k=v*4+m;prev.set(k,null);todo2.push([v,m])}
let goal=null;
for(let i=0;i<todo2.length;i++){let [v,m]=todo2[i];if(m===3&&terms.has(v)){goal=v*4+m;break}for(let e of E[v])if(live.has(e.u)){let x=m|(cyc.has(comp.get(e.u))?1<<V[e.u].p:0),k=e.u*4+x;if(!prev.has(k)){prev.set(k,{old:v*4+m,e});todo2.push([e.u,x])}}}
let summary={initial,cutStates:states.length,work,vertices:V.length,edges:E.reduce((n,e)=>n+e.length,0),terms:terms.size,live:live.size,groups:groups.length,cyclic:[0,1].map(p=>groups.filter((g,i)=>cyc.has(i)&&V[g[0]].p===p).map(g=>g.length)),cofinal:goal!==null};
console.log(JSON.stringify(summary));
if(goal!==null){
 let path=[],k=goal;while(prev.get(k)){let r=prev.get(k);path.push({from:Math.floor(r.old/4),to:Math.floor(k/4),e:r.e});k=r.old}
 path.reverse();let sv=Math.floor(k/4),ev=Math.floor(goal/4),vlist=[sv,...path.map(x=>x.to)],loops=[];
 for(let p=0;p<2;p++){let v=vlist.find(x=>V[x].p===p&&cyc.has(comp.get(x)));let ret=null,pr=new Map([[v,null]]),qq=[v];for(let i=0;i<qq.length&&ret===null;i++){let a=qq[i];for(let e of E[a])if(comp.get(e.u)===comp.get(v)){if(e.u===v){ret={a,e};break}if(!pr.has(e.u)){pr.set(e.u,{a,e});qq.push(e.u)}}}
  assert(ret,'cycle');let lp=[ret.e],x=ret.a;while(x!==v){let t=pr.get(x);lp.push(t.e);x=t.a}lp.reverse();loops.push({at:v,loop:lp})
 }
 console.log(JSON.stringify({start:sv,prefix:prefix.get(V[sv].i),path,loops,terminal:terms.get(ev),states:vlist.map(v=>({v,p:V[v].p,state:states[V[v].i]}))}));
}
