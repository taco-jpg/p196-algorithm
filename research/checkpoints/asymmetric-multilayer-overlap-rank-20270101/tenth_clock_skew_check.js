'use strict';
const assert=(p,s)=>{if(!p)throw Error(s)};
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){if(m===1n)return 0n;let r=m,s=mod(a,m),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}assert(r===1n,'inverse');return mod(x,m)}
function solve(a,b,m){if(m===1n)return 0n;const g=gcd(a,m);assert(b%g===0n,'solvability');return mod(b/g*inv(a/g,m/g),m/g)}
function layout(m,extra=false){
 const slots=[];let len=0;
 function append(w,label='',variant=''){slots.push({w,label,variant,p:len});len+=w.split('').reduce((s,c)=>s+({C:7,A:2,B:3,D:4,H:6})[c],0)}
 function pad(r){r=((r%m)+m)%m;if(r===1)r+=m;if(r%2){append('B');r-=3}assert(r>=0&&r%2===0,'pad');if(r)append('A'.repeat(r/2))}
 function slot(r,w,label,variant){pad(r-len);append(w,label,variant);append('B')}
 append('CB');
 slot(m-2,'AA','d','D');
 slot(m-3,'H','pairedH','BB');
 slot(m-3,'AAA','a','BB');
 slot(m-3,'H','h','BB');
 slot(0,'AB','ab','BA');
 slot(m-3,'H','crtH','BB');
 pad(-len-7);if(extra){assert(m===3,'selected extra');append('B')}append('C');
 assert(len%m===0,'block length');
 for(const s of slots.filter(s=>s.label))assert(s.p%m===(s.label==='d'?m-2:s.label==='ab'?0:m-3),'slot residue');
 return{slots,len};
}
const Xword={C:'8420095',c:'5900248',A:'77',B:'838',D:'8448',H:'845548'};
const vint={C:[5,4,4,1,9,9],c:[9,9,1,4,4,5],A:[1],B:[4,4],D:[5,9,5],H:[6,0,2,0,6]};
const mir=t=>t==='C'?'c':t==='c'?'C':t;
const boundary=(p,t)=>{let sum=Number(Xword[p].at(-1))+Number(Xword[t][0]),q=2*sum-18;return q-9*Number(q>=10)};
function tape(U){
 const types=[...U,...[...U].reverse().map(mir)],V=[];
 for(let j=0;j<types.length;j++){let t=types[j];V.push(j===0?8:boundary(types[j-1],t));V.push(...vint[t]);}
 V.push(8);V[1]=V[V.length-2]=4;
 const W=V.length-1,M=W+2,r=Array.from({length:M},(_,i)=>(V[i]||0)+(V[i-1]||0));
 const carry=q=>{let c=[],b=0;for(let x of q){b=Number(x+b>=10);c.push(b)}return c};
 const c=carry(r),s=r.map((x,i)=>2*x+(c[i-1]||0)+(c[M-2-i]||0)-10*(c[i]+c[M-1-i]));
 const g=carry(s),D=s.map((x,i)=>x-9*g[M-1-i]);
 return {W,V,r,c,s,g,D};
}

function bytes(s){const a=new Uint8Array(s.length);for(let i=0;i<s.length;i++)a[i]=s.charCodeAt(i);return a}
function str(a){const out=[];for(let i=0;i<a.length;i+=16000)out.push(String.fromCharCode(...a.subarray(i,Math.min(i+16000,a.length))));return out.join('')}
function add(s){const n=s.length,a=new Uint8Array(n+1);let c=0;for(let i=0;i<n;i++){let x=s.charCodeAt(i)+s.charCodeAt(n-1-i)-96+c;a[n-i]=48+x%10;c=Math.floor(x/10)}a[0]=48+c;return str(a.subarray(c?0:1))}
function prod11(a){const b=new Uint8Array(a.length+2);let c=0;for(let i=0;i<=a.length;i++){let z=(a[i]||0)+(a[i-1]||0)+c;b[a.length+1-i]=48+z%10;c=Math.floor(z/10)}b[0]=48+c;return str(b.subarray(c?0:1))}
function residue(a,e){const c=Array(e).fill(0);let n=a.length;for(let i=0;i<n;i++)c[(n-1-i)%e]+=a[i]-48;let x=0n;for(let j=e-1;j>=0;j--)x=10n*x+BigInt(c[j]);return mod(x,10n**BigInt(e)-1n)}

const chosen=[
 {m:3,N:999,k:55,lambda:0,alpha:0,beta:0,e:8,extra:true},
 {m:4,N:9999,k:50,lambda:5,alpha:0,beta:0,e:85,extra:false}
];
function make(p){
 const L=layout(p.m,p.extra),count={d:p.k,pairedH:p.k,a:10*p.lambda,h:91*p.lambda,ab:p.alpha,crtH:p.beta};
 let words=[];for(let j=0;j<p.N;j++){let w='';for(const t of L.slots)w+=t.label&&j<count[t.label]?t.variant:t.w;words.push(w)}
 const U=words.join(''),V=tape(U),M7=prod11(V.V),M9=prod11(V.D);
 assert(add(add(M7))===M9,'actual growth reset');
 if(p.extra){
   const blocks={C:['1219801','0980221'],A:['11','11'],B:['121','121'],D:['1221','1221'],H:['122221','122221']};
   const low=[],high=[];for(const t of U){low.push(blocks[t][0]);high.push(blocks[t][1])}
   const rev=s=>s.split('').reverse().join(''),Q=10**p.m-1;
   let n=rev(high.reverse().join(''))+rev(low.join(''));
   for(let i=0;i<=7;i++){let r=0;for(const d of n)r=(10*r+Number(d))%Q;assert(r===0,'extra baseline rank');if(i<7)n=add(n)}
   assert(n===M7,'original extra baseline M7');
 }
 return{L:L.len,M10:add(M9),W:V.W};
}
function modSmall(a,p){let x=0;for(const d of a)x=(10*x+d-48)%p;return x}
function modify(a,i,delta){const j=a.length-1-i;a[j]+=delta;a[i]-=delta;assert(a[j]>=48&&a[j]<=57&&a[i]>=48&&a[i]<=57,'split range')}
function midpoint(a,i){const j=a.length-1-i,q=a[i]+a[j]-96;assert(q===13,'M10 guard q13');a[j]=48+6;a[i]=48+7}
function rankCapRepair(n,L,N,e){
 const orig=bytes(n),a=orig.slice(),axis=(a.length-1)%e,Q=10n**BigInt(e)-1n,g=gcd(Q,99n),R=Q/g;
 assert(e>=7&&gcd(BigInt(e),BigInt(L))===1n&&48*e<=N-1,'capacity');
 const hi=[1,6,5,4,0,9,0],lo=[7,7,6,4,1,9,9];
 for(let i=0;i<=6;i++){let j=a.length-1-i;assert(a[i]+a[j]===96+hi[i]+lo[i],'outer sums');a[i]=48+hi[i];a[j]=48+lo[i]}
 const groups=Array.from({length:e},()=>[]);
 for(let j=1;j<N;j++){let p=j*L+3,r=p%e;if(groups[r].length<48){groups[r].push(p);midpoint(a,p)}}
 assert(groups.every(g=>g.length===48),'48 per phase');
 let correction=0;
 if(e%2===0){
   assert(axis%2===1,'adjacent axis');
   const j=(axis-1)/2,coef=(j%2===0?2:-2);let t=Number(mod(BigInt(-modSmall(a,11))*inv(BigInt(coef),11n),11n));if(t>5)t-=11;correction=t;
   for(const p of groups[j].slice(45)){let z=Math.max(-2,Math.min(2,t));modify(a,p,z);t-=z}assert(t===0&&modSmall(a,11)===0,'extra three correction');
 }
 const nmod=residue(a,e);assert(nmod%g===0n,'compatibility');
 const K=mod(-nmod/g*inv(99n/g,R),R),digits=K.toString().padStart(e,'0').split('').reverse().map(Number);
 for(let j=0;j<e;j++){let u=digits[(axis-j+e)%e]-10*digits[(axis-j-1+2*e)%e];assert(u>=-90&&u<=9,'digit coefficient');for(const p of groups[j].slice(0,45)){let z=Math.max(-2,Math.min(2,u));modify(a,p,z);u-=z}assert(u===0,'assigned')}
 assert(residue(a,e)===0n&&a[0]===49&&a.at(-1)===55,'rank/exterior');
 for(let i=0;i<a.length;i++)assert(a[i]+a[a.length-1-i]===orig[i]+orig[a.length-1-i],'samefold');
 const alias=str(a),next=add(n);assert(add(alias)===next&&next.length===n.length&&next[0]==='9'&&next.at(-1)==='8','literal shared safe next');
 const Plo=mod(-BigInt(alias.slice(-7)),10000000n).toString().padStart(7,'0');
 assert(Plo==='0085323','exact low quotient cap');
 const A=BigInt(alias.slice(0,e)),prefix=A.toString().slice(0,6);
 assert(prefix==='165409'&&(A+1n).toString().slice(0,6)===prefix,'both exact high-block possibilities');
 if(n.length<200000){let z=BigInt(alias)/(10n**BigInt(e)-1n);assert(z.toString().startsWith(prefix)&&z.toString().endsWith(Plo),'literal quotient cap check')}
 return{e,correction,rank:'0',low:Plo,high:prefix,width:n.length,nextWidth:next.length};
}
const result=[];
for(const p of chosen){let {L,M10,W}=make(p);result.push({m:p.m,N:p.N,L,W,extra:p.extra,...rankCapRepair(M10,L,p.N,p.e)})}
if(typeof console!=='undefined')console.log(JSON.stringify(result));
