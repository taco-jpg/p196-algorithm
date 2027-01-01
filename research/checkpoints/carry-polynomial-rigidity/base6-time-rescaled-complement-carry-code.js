// Time-rescaled base6 x-family carry code. Primary author source: https://hexagonmath.org/pdf/2612.02859v1
const M6='51205333311140120314023333455033454445045111143030303402105410435042415533433154131110322133335011';
let a=[...'133535'+'5'.repeat(200)+M6+'0'.repeat(200)+'003443'].reverse().map(Number),base=[];
for(let t=0;t<12;t++){let C=[],out=[],c=0;for(let i=0;i<a.length;i++){let x=a[i]+a[a.length-1-i]+c;out.push(x%6);c=+(x>=6);C.push(c);}if(c)out.push(1);base.push({t,C,g:c});a=out;}
if(a.slice().reverse().join('')!=='133535'+'5'.repeat(203)+M6+'0'.repeat(203)+'003443')throw Error('base6 exact macro');
const prime=1000003,L0=1020,T=24,d=12,p=2;
const mod=x=>(x%prime+prime)%prime;
function power(a,n){let r=1;for(;n;n=Math.floor(n/2),a=mod(a*a))if(n%2)r=mod(r*a);return r;}
let vars=[];for(let s=0;s<T;s++){if(s%2)vars.push([s,'v']);if(Math.floor(s/2)%2)vars.push([s,'extra']);}
let vid=new Map(vars.map((v,i)=>[v.join(),i+1])),all=Array.from({length:vars.length+1},()=>new Array(L0+d+p).fill(0));
for(let j=0;j<T;j++){let t=Math.floor(j/2),g=j%2,src=base[t].C,L=2*src.length+t%2,u=g^src[0],v0=g?0:1^src.at(-1),C0=new Array(L).fill(0),Cvar=new Map();
 if(g)Cvar.set(vid.get([j,'v'].join()),new Array(L).fill(0));if(t%2)Cvar.set(vid.get([j,'extra'].join()),new Array(L).fill(0));
 for(let i=0;i<src.length;i++){let bit=src[i],rev=i>=Math.ceil(src.length/2),pu=2*i+(rev?1:0),pv=2*i+(rev?0:1);if(t%2){if(pu>=src.length)pu++;if(pv>=src.length)pv++;}C0[pu]=u^bit;C0[pv]=v0^bit;if(g)Cvar.get(vid.get([j,'v'].join()))[pv]=bit?-1:1;}
 if(t%2)Cvar.get(vid.get([j,'extra'].join()))[src.length]=1;
 if(C0[0]!==g||C0[L-1]!==g||(!g&&C0[L-2]!==1))throw Error('head code '+j);
 let future=[1];for(let s=j+1;s<T;s++){if(s%2){let a=new Array(future.length+1).fill(0);future.forEach((x,i)=>{a[i]=mod(a[i]+x);a[i+1]=mod(a[i+1]+x);});future=a;}else future=future.map(x=>mod(2*x));}
 for(let [id,C] of [[0,C0],...Cvar]){
 let H=new Array(L+g).fill(0);for(let i=0;i<L;i++){H[i]=mod(H[i]-10*C[i]);if(i+1<H.length)H[i+1]=mod(H[i+1]+C[i]);else if(C[i])throw Error('bad overflow');}
 let E=H.map((x,i)=>mod(x+H[H.length-1-i]));let P=new Array(E.length+p).fill(0);for(let i=0;i<E.length;i++){P[i]=mod(P[i]+E[i]);P[i+p]=mod(P[i+p]-E[i]);}
 for(let i=0;i<P.length;i++)if(P[i])for(let k=0;k<future.length;k++)all[id][i+k]=mod(all[id][i+k]+P[i]*future[k]);
 }
}
let M=[1];for(let i=0;i<d;i++){let a=new Array(M.length+1).fill(0);M.forEach((x,j)=>{a[j]=mod(a[j]+x);a[j+1]=mod(a[j+1]+x);});M=a;}for(let i=0;i<T-d;i++)M=M.map(x=>mod(2*x));
let starts=[0,310,920],ends=[100,710,L0+d+p],rr=[];
for(let arr of all){let rec=[];for(let i=0;i<arr.length;i++)if(arr[i]&&!starts.some((s,j)=>i>=s&&i<ends[j]))throw Error('unclustered '+i);
for(let j=0;j<3;j++){let v=arr.slice(starts[j],ends[j]),div=M.slice();div[j*6]=mod(div[j*6]-1);let inv=power(div.at(-1),prime-2);if(!inv)throw Error('divisor lead');for(let i=v.length-1;i>=d;i--){let f=mod(v[i]*inv);for(let k=0;k<=d;k++)v[i-d+k]=mod(v[i-d+k]-f*div[k]);}rec.push(...v.slice(0,d));}rr.push(rec);}
let A=Array.from({length:3*d},(_,i)=>rr.slice(1).map(v=>v[i]).concat(mod(-rr[0][i]))),piv=[],rank=0,n=vars.length;
for(let j=0;j<n;j++){let i=A.findIndex((r,i)=>i>=rank&&r[j]);if(i<0)continue;[A[i],A[rank]]=[A[rank],A[i]];let inv=power(A[rank][j],prime-2);A[rank]=A[rank].map(x=>mod(x*inv));for(let k=0;k<A.length;k++)if(k!==rank&&A[k][j]){let f=A[k][j];A[k]=A[k].map((x,i)=>mod(x-f*A[rank][i]));}piv.push(j);rank++;}
let inconsistent=A.some(r=>r.slice(0,n).every(x=>!x)&&r[n]),free=vars.map((_,i)=>i).filter(i=>!piv.includes(i)),sol=[],tested=0;
if(!inconsistent&&free.length<=20){for(let mask=0;mask<2**free.length;mask++){let x=new Array(n).fill(0);free.forEach((j,i)=>x[j]=(mask>>i)&1);let ok=true;for(let i=0;i<rank;i++){let y=A[i][n];for(let j of free)y=mod(y-A[i][j]*x[j]);if(y!==0&&y!==1){ok=false;break;}x[piv[i]]=y;}tested++;if(ok)sol.push(x);}}
console.log(JSON.stringify({vars:vars.length,rank,inconsistent,free:free.length,tested,solutions:sol}));
