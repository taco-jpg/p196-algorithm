const G=[0,0,0,0,1,1,1,0,0,0,1],L=[0,0,1,1,1,0,1,0,0,1,1],T=11,F=L.map((x,i)=>x!==L[(i+1)%T]),p0=Array(T).fill(20);
function un(p){return [Math.floor(p/20),Math.floor(p/10)%2,p%10]}
function pk(e,c,p){return 20*e+10*c+p}
function local(port,s0){let nxt=Array(T),O=[];function go(t,s){if(t===T){O.push({p:[...nxt],s:s0,y:s});return}let[e,c,p]=un(port[t]),ee=Math.floor((s+e)/10),b=(s+e)%10;if(F[t])b=9-b;for(let d=0;d<2;d++)if(Math.floor((s+d)/10)===c){let a=(s+d)%10;if(F[t])a=9-a;nxt[t]=pk(ee,d,G[t]?a:0);go(t+1,(G[t]?p:a)+b)}}go(0,s0);return O}
function end(port){let O=[];for(let a=-1;a<=9;a++){let m=a<0?0:1,U=Math.max(a,0),ok=true;for(let t=0;t<T;t++){let[e,c,p]=un(port[t]),B=10**m,R=Number([...String(U).padStart(m,"0")].reverse().join("")||"0"),S=U+R+e;if(Math.floor(S/B)!==c){ok=false;break}U=S%B;if(F[t])U=B-1-U;if(G[t]){U+=p*B;m++}}if(!ok)continue;let st=String(U).padStart(m,"0"),ys=[];for(let i=0;i<Math.floor(m/2);i++)ys.push(+st[i]+ +st[m-1-i]);O.push({a:a<0?19:20+a,ys,c:m%2?20+ +st[Math.floor(m/2)]:19})}return O}

function noPeel(){let Q=[p0],ids=new Map([[String(p0),0]]),E=[],A=[],nE=0;for(let i=0;i<Q.length;i++){let p=Q[i],es=[];for(let s=0;s<19;s++)for(let z of local(p,s)){if((i===0&&s>8)||z.y!==s)continue;let key=String(z.p);if(!ids.has(key)){ids.set(key,Q.length);Q.push(z.p)}es.push([ids.get(key),s])}E.push(es);nE+=es.length;A.push(end(p));}return {n:Q.length,nE,term:A.reduce((a,b)=>a+b.length,0)}}
function helical(cap=Infinity){let key=(p,s)=>String.fromCharCode(s,...p),Q=[{p:p0,s:19}],I=new Map([[key(p0,19),0]]),E=[],A=[],parent=[null],nE=0;
for(let i=0;i<Q.length;i++){let{p,s}=Q[i],es=[],ts=[];if(i>0){for(let a of end(p))if(a.a===a.c&&a.ys[0]===s)ts.push(a)}A[i]=ts;
for(let x=0;x<(i===0?9:19);x++)for(let z of local(p,x)){if(z.y!==(i===0?9:s))continue;let k=key(z.p,x);if(!I.has(k)){I.set(k,Q.length);Q.push({p:z.p,s:x});parent.push([i,x])}es.push([I.get(k),x])}E.push(es);nE+=es.length;if(Q.length>=cap)return{unknown:true,n:Q.length,i,nE,term:A.reduce((s,x)=>s+x.length,0)};
}
let Z=[];for(let i=0;i<Q.length;i++)for(let a of A[i]){let x=a.ys[1];for(let [j,y]of E[i])if(x===y)for(let b of A[j])if(b.a===a.a&&b.ys[1]===x)Z.push({i,j,a,b})}return{n:Q.length,nE,term:A.reduce((s,x)=>s+x.length,0),Z,Q,E,A,parent}}
function zeroDebt(cap=Infinity){let key=(p,s,r)=>String.fromCharCode(s,r,...p),Q=[{p:p0,s:19,r:19}],I=new Map([[key(p0,19,19),0]]),E=[],parent=[null],A=[],nE=0;
for(let i=0;i<Q.length;i++){let{p,s,r}=Q[i],es=[],ts=[];for(let a of end(p))if(a.a===a.c&&a.ys[0]===(s===19?9:s)&&a.ys[1]===(r===19?9:r)){if(i!==0||a.a!==19)ts.push(a)}A[i]=ts;
if(ts.length){let u=i,word=[];while(parent[u]){let[j,x]=parent[u];word.push(x);u=j}word.reverse();return {positive:true,n:Q.length,i,nE,term:ts,word,p,s,r,parent,Q}}
for(let x=0;x<(i===0?9:19);x++)for(let z of local(p,x)){if(z.y!==(s===19?9:s))continue;let k=key(z.p,r,x);if(!I.has(k)){I.set(k,Q.length);Q.push({p:z.p,s:r,r:x});parent.push([i,x])}es.push([I.get(k),x])}E.push(es);nE+=es.length;if(Q.length>=cap)return{unknown:true,n:Q.length,i,nE};
}
return{positive:false,n:Q.length,nE,Q,E,A,parent}}

const r=[noPeel(),helical(),zeroDebt()].map(x=>({n:x.n,nE:x.nE,term:x.term??0,positive:x.positive??false,unknown:x.unknown??false}));if(JSON.stringify(r)!==JSON.stringify([{n:17,nE:16,term:0,positive:false,unknown:false},{n:409,nE:408,term:0,positive:false,unknown:false},{n:894,nE:893,term:0,positive:false,unknown:false}]))throw Error(JSON.stringify(r));console.log(r);
