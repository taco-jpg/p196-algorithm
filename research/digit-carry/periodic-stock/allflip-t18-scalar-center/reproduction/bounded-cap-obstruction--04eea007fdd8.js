// Corrected scope: exact nonpeeling obstruction for w1.
// For padded normalized K, K'=P-2-K-R, plus G prepend0.
// s=a+b<9 gives outer F s'=17-2s-c, G s'=8-s.
// The first inner ordinary U receives no incoming units carry, because s+1<10.
// Its outer sum u and deeper carry d satisfy c=floor((u+d)/10),
// F u'=18-(u+d-10c)-u%10, G u'=p+9-u%10.
// The d here is the true carry from deeper U, INCLUDING any incoming
// units carry floor(u/10). It is allowed arbitrary0/1 in the w1 graph,
// so no deeper-layer incorrect simplification is used.
// General ordinary layers with incoming e require e_next=floor((u+e)/10)
// and low digit 9-(u+e)%10, not 9-u%10. Earlier w2 two-ordinary induction
// omitted e and is withdrawn. The corrected generalized scalar-sum6
// two-layer graph below has nonscalar recurrent states: no w2 no-go.
// This is a scoped exact graph result, not decimal existence proof.
function trim(N,E){
 let A=Array.from({length:N},()=>[]),R=Array.from({length:N},()=>[]);
 for(let[a,b]of E){A[a].push(b);R[b].push(a)}
 let l=new Uint8Array(N);l.fill(1);let Q=[],ind=R.map(x=>x.length),out=A.map(x=>x.length);
 for(let i=0;i<N;i++)if(!ind[i]||!out[i]){l[i]=0;Q.push(i)}
 for(let i of Q){for(let a of R[i])if(l[a]&&!--out[a]){l[a]=0;Q.push(a)}
 for(let a of A[i])if(l[a]&&!--ind[a]){l[a]=0;Q.push(a)}}
 let L=Array.from(l).flatMap((v,i)=>v?[i]:[]),es=E.filter(([a,b])=>l[a]&&l[b]);return{L,es}
}
function outer(w){let T=w.length,E=[];for(let t=0;t<T;t++)for(let s=0;s<=8;s++){let j=(t+1)%T,a=t*9+s;if(w[t]==="1")E.push([a,j*9+8-s]);else for(let c=0;c<=1;c++){let u=17-2*s-c;if(u>=0&&u<=8)E.push([a,j*9+u])}}
 let{L,es}=trim(T*9,E);let seq=Array.from({length:T},(_,t)=>L.filter(i=>Math.floor(i/9)===t).map(i=>i%9));
 if(seq.some(x=>x.length!==1)||es.length!==T)throw Error("outer cycle not unique");
 return{seq:seq.map(x=>x[0]),live:L.length,edges:es.length}}
function ordinary(w,t,s,d,pn){let c=Math.floor((s+d)/10);if(w[t]==="0")return [{u:18-(s+d-10*c)-s%10,c,p:-1}];if(pn!==null&&9-(s+d-10*c)!==pn)return[];let lo=9-s%10;return Array.from({length:10},(_,p)=>({u:lo+p,c,p}))}
function outerSecond(w,s0,scalar){let T=w.length,E=[];for(let t=0;t<T;t++)for(let s=0;s<=18;s++)for(let d of scalar?[0]:[0,1])for(let e of ordinary(w,t,s,d,scalar?3:null)){
 let j=(t+1)%T;if(w[t]==="0"){if(e.c!==17-2*s0[t]-s0[j])continue}else if(e.p!==9-s0[t]-e.c)continue;
 E.push([t*19+s,j*19+e.u])}let{L,es}=trim(T*19,E);return{all:E.length,n:L.length,e:es.length}}

function correctedTwo(w){let T=w.length,E=[],N=T*19*19,ix=(t,s,u)=>(t*19+s)*19+u;
for(let t=0;t<T;t++)for(let s=0;s<=18;s++)for(let u=0;u<=18;u++)for(let e0=0;e0<=1;e0++){
let e=Math.floor((u+e0)/10),ee=Math.floor((s+e)/10),c=Math.floor(s/10),
aa=9-s%10,bb=9-(s+e)%10,aaa=9-(u+c)%10,bbb=9-(u+e0)%10,j=(t+1)%T;
// A deeper scalar-sum6 payload always has outgoing carry0, and stays
// scalar-sum6 iff incoming e=0 at F, or prepend p=3+e at G.
if(w[t]==="0"){if(ee)continue;E.push([ix(t,s,u),ix(j,aa+bb,aaa+bbb)])}
else if(aa===3+ee)for(let p=0;p<=9;p++)E.push([ix(t,s,u),ix(j,aaa+bb,p+bbb)])}
let{L,es}=trim(N,E);return{all:E.length,n:L.length,e:es.length,nonscalar:L.filter(i=>Math.floor(i/19)%19!==6).length,innerSums:[...new Set(L.map(i=>Math.floor(i/19)%19))]}}
let w1="001001010101010101",w2="001010101",a=outer(w1),b=outer(w2),aa=outerSecond(w1,a.seq,false),cc=correctedTwo(w2);
console.log(JSON.stringify({a,b,aa,cc}));
if(a.live!==18||b.live!==9||aa.n!==0||cc.n!==22||cc.e!==40||cc.nonscalar!==6)throw Error("unexpected corrected graph");
console.log("PASS corrected w1 nonpeeling obstruction; no w2 conclusion");
