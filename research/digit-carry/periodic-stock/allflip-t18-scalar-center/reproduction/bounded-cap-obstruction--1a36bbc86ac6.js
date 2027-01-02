// Exact bounded-cap obstruction for the two surviving allflip T18 max-density calendars.
// 0=flat,1=growth; normalized padded K of width M, P=10^M:
// Knext=P-2-K-R_M(K), and growth prepends a zero to the old-width result.
// Physical guard K+R+1<P. This comes from the genuine opposite-port allflip cut.
// If outer digit sum s=9 and guard holds, Knext has outer 0,9 and inner
// Q-2-U-R(U) (Q=10^(M-2)); at growth that inner receives a prepended zero.
// Thus removing a pair of sum9 commutes with the exact evolution.
// If a uniform scalar3 middle remains after <=B outer pairs, at most B such
// peels can occur. After all peels, outer sum s<9 forever.
// For s<9, carry c=[U+R(U)>=Q], F s'=17-2s-c, G s'=8-s.
// The inner U update is Q-1-(U+R(U) mod Q), with G prepend 9-s-c.
// For any deeper ordinary layer with pair sum u, carry d from its interior:
// c=floor((u+d)/10), F u'=18-(u+d-10c)-(u mod10).
// G emits prepend 9-(u+d-10c) to deeper layer; from outer prepend p,
// u'=p+9-(u mod10). All local c,d are exact, no time periodicity imposed
// beyond the listed clock. A finite graph infinite path eventually stays in
// its recurrent trim (vertices with both predecessor and successor);
// trimming is only a necessary test, which suffices for each exclusion below.
// Pure scalar3 deeper payload is exactly c=0,p=3 on every growth.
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
function twoOrdinary(w){let T=w.length,E=[],ix=(t,s,u)=>(t*19+s)*19+u;for(let t=0;t<T;t++)for(let s=0;s<=18;s++)for(let u=0;u<=18;u++)for(let a of ordinary(w,t,s,0,3))for(let b of ordinary(w,t,u,a.c,a.p))
 E.push([ix(t,s,u),ix((t+1)%T,a.u,b.u)]);
 let{L,es}=trim(T*19*19,E);return{all:E.length,n:L.length,e:es.length,nonscalar:L.filter(i=>Math.floor(i/19)%19!==6).length}}
let w1="001001010101010101",w2="001010101",a=outer(w1),b=outer(w2),aa=outerSecond(w1,a.seq,false),bb=outerSecond(w2,b.seq,true),cc=twoOrdinary(w2);
console.log(JSON.stringify({a,b,aa,bb,cc}));
if(a.live!==18||b.live!==9||aa.n!==0||bb.n!==0||cc.n!==17||cc.e!==24||cc.nonscalar!==0||bb.all!==54)throw Error("unexpected graph");
// For w1 second-layer impossibility already excludes any indefinitely
// nonpeeling inner of width >=4 (hence any bounded cap on an increasing stock).
// For w2, two ordinary layers over scalar3 imply inner s=6 eventually, so
// carry=0 and growth prepend=3 eventually. Its actual two digits become 3
// at the next clock. Repeat this inward-stock extension until at most one
// ordinary layer remains underneath the special +1 outer layer.
// Then bb forbids it; no ordinary layer at all contradicts forced c=1 at
// some flats in b's unique outer cycle. The argument permits nonperiodic
// internal carries and all temporal multiples, with any fixed finite cap
// width bound. A cap whose width grows without bound is NOT excluded.
console.log("PASS exact bounded scalar3 cap obstruction");
