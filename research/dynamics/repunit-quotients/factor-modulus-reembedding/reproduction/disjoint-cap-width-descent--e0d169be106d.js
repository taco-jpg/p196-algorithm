const entry=Array.from({length:4},()=>Array.from({length:10},()=>Array.from({length:10},()=>[])));
for(let p=0;p<4;p++){let l=-(p>>1),h=-(p&1);for(let e=-9;e<=9;e++){let a=e+l,lp=Math.floor(a/10),lo=a-10*lp;if(lp!==0&&lp!==-1)continue;for(let hp of [0,-1]){let b=-e+hp,hh=Math.floor(b/10),hi=b-10*hh;if(hh!==h)continue;entry[p][lo][hi].push({j:2*(-lp)-hp,e})}}}

const graph=(T,cap=200000)=>{
 let start=0;for(let t=0;t<T;t++)start|=2<<(2*t);
 let cache=new Map;function through(stack,a,b,target){
 let key=((stack*100+10*a+b)*2+target);if(cache.has(key))return cache.get(key);
 let R=[];function go(t,u,v,w){if(t===T){if(u-v===(target?5:0))R.push(w);return}
 let p=stack>>(2*t)&3,l=p>>1,h=p&1,x=v+9-u+l,lp=Math.floor(x/10),v1=x%10;
 for(let hp=0;hp<2;hp++){let y=u+9-v+hp;if(Math.floor(y/10)!==h)continue;let u1=y%10;go(t+1,u1,v1,w|((2*lp+hp)<<(2*t)))}
 }go(0,a,b,0);cache.set(key,R);return R
 }
 // node enc: stack, entryBorrow, previous b, firstTailPending, previous safety
 const Q=[],M=new Map(),G=[],P=[],A=[],roots=[],ends=[];
 function put(st,e,b,f,s,parent){let key=((((st*4+e)*10+b)*2+f)*2+s);if(M.has(key))return M.get(key);let i=Q.length;M.set(key,i);Q.push({st,e,b,f,s});P.push(parent);G.push([]);return i}
 for(let b=0;b<10;b++)for(let st of through(start,1,b,1)){let i=put(st,0,b,1,0,null);roots.push({i,a:1,b})}
 function centerOK(st){for(let t=0;t<T;t++){let p=(st>>(2*t))&3;if(p===1||p===2)return false}return true}
 for(let i=0;i<Q.length&&Q.length<cap;i++){
  let {st,e,b,f,s}=Q[i];
  if(!f&&centerOK(st)){
   if((e===0&&b===0)||(e===3&&b===9))ends.push({i,parity:0,center:null});
   for(let a=0;a<10;a++)for(let z of entry[e][b][a])if(z.j===0||z.j===3){if(s||Math.abs(z.e)<9)ends.push({i,parity:1,center:a,entry:z})}
  }
  for(let a=0;a<10;a++){let er=entry[e][b][a];if(!er.length)continue;for(let c=0;c<10;c++){let nr=through(st,a,c,0);if(!nr.length)continue;for(let z of er){if(f&&z.e===9)continue;let ss=+(s||Math.abs(z.e)<9);for(let ns of nr){let j=put(ns,z.j,c,0,ss,{i,a,b:c,entry:z});G[i].push({j,a,b:c,entry:z})}}}}
 }
 let rev=Q.map(()=>[]);for(let i=0;i<G.length;i++)for(let e of G[i])rev[e.j].push(i);
 let live=new Uint8Array(Q.length),QQ=[];for(let e of ends)if(!live[e.i]){live[e.i]=1;QQ.push(e.i)}for(let i=0;i<QQ.length;i++)for(let j of rev[QQ[i]])if(!live[j]){live[j]=1;QQ.push(j)}
 let E=G.reduce((a,b)=>a+b.length,0),res={T,N:Q.length,E,roots:roots.length,ends:ends.length,coacc:QQ.length,cap:Q.length>=cap};
 if(ends.length){let end=ends[0],j=end.i,path=[];while(P[j]){let z=P[j];path.push({a:z.a,b:z.b,entry:z.entry});j=z.i;}let root=roots.find(x=>x.i===j);res.witness={root,path:path.reverse(),end};}
 // detect recurrent coaccessible cycle via degree trim
 let indeg=new Int32Array(Q.length),outdeg=new Int32Array(Q.length);for(let i of QQ)for(let e of G[i])if(live[e.j]){indeg[e.j]++;outdeg[i]++}
 let trim=QQ.filter(i=>!outdeg[i]||!indeg[i]);for(let i=0;i<trim.length;i++){let j=trim[i];if(!live[j])continue;live[j]=0;for(let e of G[j])if(live[e.j]&&--indeg[e.j]===0)trim.push(e.j);for(let k of rev[j])if(live[k]&&--outdeg[k]===0)trim.push(k)}
 res.recurrent=live.reduce((a,b)=>a+b,0);return {res,Q,G,P,roots,ends,live}
};
const init=function init(q){let [x,y,z]=q,w=18-x,qs=[x,z,w],lo0=Math.max(0,x-9)+Math.max(0,z-9)+Math.max(0,w-9),hi0=Math.min(9,x-1)+Math.min(9,z)+Math.min(9,w),lo2=Math.max(1,x-9)+Math.max(0,z-9)+Math.max(0,w-9),hi2=Math.min(9,x)+Math.min(9,z)+Math.min(9,w),total=18+z,M=0;
 for(let c0=0;c0<=3;c0++)for(let c1=0;c1<=3;c1++)for(let c2=0;c2<=3;c2++)for(let cl=0;cl<=3;cl++){let a=10*c0-cl,b=10*c1-c0,c=10*c2-c1;if(a<lo0||a>hi0||b!==y+9||c<lo2||c>hi2||a+c!==total)continue;M|=1<<(4*c2+cl)}return M};
const shift=function shift(M,x,y){let z=18-y,lo=Math.max(0,x-9)+Math.max(0,z-9),hi=Math.min(9,x)+Math.min(9,z),tot=x+z,N=0;
 for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)if(M>>(4*a+b)&1)for(let c=0;c<=3;c++)for(let d=0;d<=3;d++){let u=10*c-a,v=10*b-d;if(u+v===tot&&u>=lo&&u<=hi&&v>=lo&&v<=hi)N|=1<<(4*c+d)}return N};
const push=function push(p,q){if(p.B.length<3){let B=[...p.B,q];if(B.length<3)return {B,M:0};let M=init(B);return M?{B:B.slice(1),M}:null;}else throw Error('ill state')};
const adv=function adv(p,q){if(p.M===0)return push(p,q);let M=shift(p.M,q,p.B[0]);return M?{B:[p.B[1],q],M}:null};
const end=function end(p,parity){
 if(p.M===0)return false;
 let [x,y]=p.B;
 if(parity===1){let M=shift(p.M,18-y,x);return [0,1,2,3].some(a=>M>>(5*a)&1)}
 let M=shift(p.M,9,x);for(let a=0;a<4;a++)for(let b=0;b<4;b++)if((M>>(4*a+b)&1)&&10*b-a===18-y)return true;return false
};
const product=function product(r){let Q=[],M=new Map(),G=[],P=[],roots=[],ends=[];
 const put=(i,p,pr)=>{let k=[i,p.M,...p.B].join(',');if(M.has(k))return M.get(k);let j=Q.length;M.set(k,j);Q.push({i,p});P.push(pr);G.push([]);return j}
 for(let rt of r.roots){let j=put(rt.i,{B:[],M:0},null);roots.push({...rt,j})}
 let endmap=new Map;for(let e of r.ends){if(!endmap.has(e.i))endmap.set(e.i,[]);endmap.get(e.i).push(e)}
 for(let j=0;j<Q.length;j++){let {i,p}=Q[j];for(let e of endmap.get(i)??[]){let v=e.parity?adv(p,9-e.entry.e):p;if(v&&end(v,e.parity))ends.push({j,e})}for(let e of r.G[i]){let v=adv(p,9-e.entry.e);if(!v)continue;let k=put(e.j,v,{j,e});G[j].push({k,e})}}
 let R=Q.map(()=>[]);for(let j=0;j<G.length;j++)for(let e of G[j])R[e.k].push(j);let live=new Uint8Array(Q.length),L=[];for(let {j}of ends)if(!live[j]){live[j]=1;L.push(j)}for(let i=0;i<L.length;i++)for(let j of R[L[i]])if(!live[j]){live[j]=1;L.push(j)}
 let indeg=new Int32Array(Q.length),outdeg=new Int32Array(Q.length);for(let j of L)for(let e of G[j])if(live[e.k]){outdeg[j]++;indeg[e.k]++}let trim=L.filter(j=>!indeg[j]||!outdeg[j]);for(let i=0;i<trim.length;i++){let j=trim[i];if(!live[j])continue;live[j]=0;for(let e of G[j])if(live[e.k]&&--indeg[e.k]===0)trim.push(e.k);for(let k of R[j])if(live[k]&&--outdeg[k]===0)trim.push(k)}
 return {Q,G,P,roots,ends,live,res:{N:Q.length,E:G.reduce((a,b)=>a+b.length,0),ends:ends.length,coacc:L.length,recurrent:live.reduce((a,b)=>a+b,0)}}
};

function F(n){return n+BigInt(String(n).split('').reverse().join(''))}
function verify(k){
 const m=4*k+4,P=10n**BigInt(m),Q=10n*P-1n;
 const D=[BigInt('3'+'90'.repeat(k)+'9'+'0'.repeat(2*k+2)),BigInt('13'+'90'.repeat(k)+'8'+'09'.repeat(k)+'07'),43n*(P/10n)-24n,75n*(P/10n)+52n,15n*P-5n];
 const N=D.map(d=>(d+1n)*Q);
 for(let i=0;i<5;i++){if(String(N[i])===String(N[i]).split('').reverse().join(''))throw Error('pal '+k+' '+i);if(i<4&&F(N[i])!==N[i+1])throw Error('step '+k+' '+i);}
 return {m,N:N.map(String),D:D.map(String)}
}
function replay(){
 let rows=[];for(let t=0;t<=9;t++){let r=graph(t),p=product(r);rows.push({T:t,base:r.res,product:p.res});}let literals=[];for(let k=0;k<=30;k++)literals.push(verify(k));return {rows,literalCount:literals.length*4};
}
if(typeof module!=="undefined")module.exports={graph,product,verify,replay};
