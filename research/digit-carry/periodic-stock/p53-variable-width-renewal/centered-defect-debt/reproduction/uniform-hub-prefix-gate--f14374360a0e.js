// Uniform prefix gate for ALL recurrent third-compatible P53 zero-debt hub controls.
// No fixed full-cap equality or individual temporal branch sweep.
// Requires at least six ordinary source cap pairs; small true centers handled separately.
const MAXV=100000,MAXW=20000000,T=24;
const c0=[1,0,0,1,0,1,0,1,1,0,1,0],g0=[1,0,0,0,1,0,0,0,1,0,0,0];
let C=Array.from({length:T},(_,t)=>c0[(11+t)%12]),G=Array.from({length:T},(_,t)=>g0[(11+t)%12]),gi=[],nG=0;for(let g of G)gi.push(g?nG++:-1);
const lead=t=>t<=8?0:t<=10?1:t<=23?2:3;
const AS=[[4,4,2],[4,4,3],[4,4,11],[4,4,12],[9,8,2],[9,8,3]],BS=[[0,1,9],[0,1,11],[0,1,12],[0,1,14],[1,2,16],[1,2,17]];
let tags=[];for(let A of AS)for(let [j,B] of BS.entries())if(([2,11].includes(A[2])&&j<4)||([3,12].includes(A[2])&&j>=4))tags.push({A,B});
if(tags.length!==18)throw Error('third SCC tag count');
const ALL=(1<<tags.length)-1;
function filter(mask,fn){let m=0;for(let j=0;j<tags.length;j++)if((mask>>j&1)&&fn(tags[j]))m|=1<<j;return m}
const bit=(x,t)=>(x>>t)&1,dig=(x,t)=>G[t]?Math.floor(x/10**gi[t])%10:0;
const key=(L,H,D,M)=>[L,H,D,M].join(','),decode=k=>k.split(',').map(Number);
let L0=0,H0=0,D0=0;for(let t=0;t<T;t++){L0+=C[t]*2**t;H0+=(1-C[t])*2**t;if(G[t])D0+=9*C[t]*10**gi[t]}
function allowed(i,t,q){
 if(t===T)return q===[9,9,9,13,9,3][i];
 let j=lead(t);
 if(i<j&&q!==9)return false;
 if(i===j&&(q===9||+(q>=10)!==1-C[t]))return false;
 if(t===0&&i<3&&q!==[13,9,3][i])return false;
 if(t===9&&i===1&&q!==4)return false;
 if(t===11&&i===2&&q!==6)return false;
 return true;
}
function qmask(i,t,q,M){
 if(t===9&&i===2)return filter(M,s=>s.A[0]+s.A[1]===q);
 if(t===9&&i===3)return filter(M,s=>s.A[2]===q);
 if(t===11&&i===3)return filter(M,s=>s.B[0]+s.B[1]===q);
 if(t===11&&i===4)return filter(M,s=>s.B[2]===q);
 return M;
}
function dmask(i,t,a,b,M){
 if(t===8&&i===2)return filter(M,s=>s.A[0]===b&&s.A[1]===a);
 if(t===10&&i===3)return filter(M,s=>s.B[0]===b&&s.B[1]===a);
 if(t===23&&i===4&&(a!==9||b!==0))return 0;
 return M;
}
let work=0;
function succ(k,i){
 let [L,H,D,M]=decode(k),viable=Array.from({length:T+1},()=>new Uint8Array(19)),res=new Map();
 for(let q=0;q<=18;q++)if(allowed(i,T,q))viable[T][q]=1;
 function step(q,t,j){let l=bit(L,t),h=bit(H,t);
  if(i<lead(t)&&(l!==C[t]||h!==1-C[t]||j!==1-C[t]))return null;
  if(i===lead(t)&&(l!==C[t]||h!==1-C[t]))return null;
  if(Math.floor((q+j)/10)!==h)return null;
  let ln=Math.floor((q+l)/10),a=(q+l)%10,b=(q+j)%10,y=a+(G[t]?dig(D,t):b);
  return {ln,a,b,y}
 }
 for(let t=T-1;t>=0;t--)for(let q=0;q<=18;q++){if(!allowed(i,t,q)||!qmask(i,t,q,M))continue;for(let j=0;j<=1;j++){if(++work>MAXW)throw Error('work cap');let r=step(q,t,j);if(r&&dmask(i,t,r.a,r.b,M)&&viable[t+1][r.y]){viable[t][q]=1;break}}}
 function dfs(t,q,m,L2,H2,D2){
  if(++work>MAXW)throw Error('work cap');
  if(t===T){if(!allowed(i,T,q))throw Error('terminal viability');let a=[L2,H2,D2].join(',');res.set(a,(res.get(a)||0)|m);return}
  m=qmask(i,t,q,m);if(!m)return;
  for(let j=0;j<=1;j++){let r=step(q,t,j);if(!r||!viable[t+1][r.y])continue;let n=dmask(i,t,r.a,r.b,m);if(!n)continue;dfs(t+1,r.y,n,L2+r.ln*2**t,H2+j*2**t,G[t]?D2+r.b*10**gi[t]:D2)}
 }
 for(let q=0;q<=18;q++)if(viable[0][q])dfs(0,q,M,0,0,0);
 return res;
}
let S=new Map([[key(L0,H0,D0,ALL),true]]),counts=[],error=null;
try{
 for(let i=0;i<6;i++){
  let out=new Map();for(let k of S.keys())for(let [a,m] of succ(k,i)){out.set(a,(out.get(a)||0)|m);if(out.size>MAXV)throw Error('vertex cap')}
  S=new Map([...out].map(([a,m])=>[a+','+m,true]));counts.push(S.size);if(!S.size)break;
 }
}catch(e){error=String(e)}
let tagUnion=0;for(let k of S.keys())tagUnion|=decode(k)[3];
console.log(JSON.stringify({status:error?'UNKNOWN':S.size?'PREFIX_LIVE':'COMPLETE_NO_LONG_HUB_RETURN',error,counts,work,remaining:S.size,tags:tags.filter((_,i)=>tagUnion>>i&1),scope:'all 18 tight third-compatible hub branches; at least six ordinary source cap pairs; no whole-cap equality assumption'}));
