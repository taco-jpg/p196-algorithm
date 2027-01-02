'use strict';
const assert=(p,s)=>{if(!p)throw Error(s)};
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){if(m===1n)return 0n;let r=m,s=mod(a,m),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}assert(r===1n,'inverse');return mod(x,m)}
function solve(a,b,m){if(m===1n)return 0n;const g=gcd(a,m);assert(b%g===0n,'solvability');return mod(b/g*inv(a/g,m/g),m/g)}
function layout(m){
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
 pad(-len-7);append('C');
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
 {m:3,N:999,k:55,lambda:0,alpha:0,beta:0,e:5},
 {m:4,N:9999,k:50,lambda:5,alpha:0,beta:0,e:85}
];
function make(p){
 const L=layout(p.m),n=p.N,count={d:p.k,pairedH:p.k,a:10*p.lambda,h:91*p.lambda,ab:p.alpha,crtH:p.beta};
 let words=[];for(let j=0;j<n;j++){let w='';for(const t of L.slots)w+=t.label&&j<count[t.label]?t.variant:t.w;words.push(w)}
 const V=tape(words.join('')),M7=prod11(V.V),M9=prod11(V.D);
 assert(add(add(M7))===M9,'actual growth reset');
 return{L:L.len,M9,W:V.W};
}
function midpoint(a,p){const i=a.length-1-p,j=p,q=a[i]+a[j]-96;assert(q===13||q===14,'join q');const b=Math.floor(q/2);a[i]=48+b;a[j]=48+q-b}
function shift(a,p,t){const i=a.length-1-p,j=p;a[i]+=t;a[j]-=t;assert(a[i]>=48&&a[i]<=57&&a[j]>=48&&a[j]<=57,'digit bounds')}
function equalRaw(a,b){assert(a.length===b.length,'equal widths');for(let i=0;i<a.length;i++)if(a[i]+a[a.length-1-i]!==b[i]+b[b.length-1-i])throw Error('raw mismatch');}
function checkAlias(orig,a,e,next){equalRaw(orig,a);assert(a[0]===orig[0]&&a.at(-1)===orig.at(-1)&&a[0]+a.at(-1)-96===17,'outer safe');assert(residue(a,e)===0n,'rank alias');assert(add(str(a))===next,'literal shared next');}
function highAlias(orig,L,N,e,next){
 assert(gcd(BigInt(e),BigInt(L))===1n&&45*e<=N-1,'rank bounds');
 const a=orig.slice(),groups=Array.from({length:e},()=>[]);
 for(let j=1;j<N;j++){let p=j*L,r=p%e;if(groups[r].length<45){groups[r].push(p);midpoint(a,p)}}
 assert(groups.every(g=>g.length===45),'45 disjoint per residue');
 const Q=10n**BigInt(e)-1n,g=gcd(Q,99n),R=Q/g,n=residue(a,e);
 assert(n%g===0n,'solvable rank');
 const K=mod(-n/g*inv(99n/g,R),R);
 const digits=K.toString().padStart(e,'0').split('').reverse().map(Number),axis=(a.length-1)%e;
 const co=Array.from({length:e},(_,j)=>digits[(axis-j+e)%e]-10*digits[(axis-j-1+2*e)%e]);
 for(let j=0;j<e;j++){let u=co[j];assert(u>=-90&&u<=9,'balanced coefficient');for(let p of groups[j]){let t=Math.max(-2,Math.min(2,u));shift(a,p,t);u-=t}assert(u===0,'assigned')}
 checkAlias(orig,a,e,next);return{e,joins:45*e,largestCoefficient:Math.max(...co.map(Math.abs)),rank:residue(a,e).toString()};
}
function oldAlias(orig,L,N,e,next){
 const a=orig.slice(),Q=10n**BigInt(e)-1n,g=gcd(Q,99n),R=Q/g;
 assert(L%e===0&&2n*BigInt(N-1)>=R-1n,'same phase enough');
 for(let j=1;j<N;j++)midpoint(a,j*L);
 const n=residue(a,e);assert(n%g===0n,'compatibility');
 let u=mod(n/g*inv(99n/g,R),R);
 for(let j=1;j<N&&u>0n;j++){let t=u>2n?2n:u;shift(a,j*L,Number(t));u-=t}
 assert(u===0n,'assigned');checkAlias(orig,a,e,next);return{e,rank:'0'};
}
const result=[];
for(const p of chosen){const {L,M9,W}=make(p),orig=bytes(M9),next=add(M9),n9=orig.length,n10=next.length;
 const raw=(s,i)=>s.charCodeAt(i)+s.charCodeAt(s.length-1-i)-96;
 assert([0,1,2,3,4,5].map(i=>raw(M9,i)).join(',')==='17,5,6,11,9,8','M9 head');
 assert([0,1,2,3,4].map(i=>raw(next,i)).join(',')==='8,13,11,8,1','M10 head');
 const h=(n9-1)/2;
 assert([h-3,h-2,h-1,h].map(i=>raw(M9,i)).join(',')==='8,1,7,18','M9 true center');
 assert([n10/2-3,n10/2-2,n10/2-1].map(i=>raw(next,i)).join(',')==='9,8,16','M10 tail');
 for(let j=1;j<p.N;j++){const i=j*L,head=raw(M9,i);
 assert((head===13||head===14)&&[1,2,3,4,5].map(k=>raw(M9,i+k)).join(',')==='10,15,16,0,8','join body marker');
 assert(raw(next,i+3)===13,'shared original G marker');}
 const ordinary=oldAlias(orig,L,p.N,p.m,next),higher=highAlias(orig,L,p.N,p.e,next);
 result.push({m:p.m,W,L,N:p.N,n9,n10,ordinary,higher,sourceResidue:residue(orig,p.m).toString(),M10head:'8,13,11,8,1',M10tail:'9,8,16'});
}
if(typeof console!=='undefined')console.log(JSON.stringify(result));
