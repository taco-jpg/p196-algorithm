// Exact even-plus rank-contact: finite 13-clock safety, no loop in time claimed.
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ins=(q,i,U)=>q.slice(0,i).concat(U,q.slice(i));
const rev=x=>BigInt([...String(x)].reverse().join(''));
function pairs(n){let a=[...String(n)].map(Number),m=a.length>>1;return a.slice(0,m).map((v,i)=>[v,a[a.length-1-i]])}
function run(j){
 let q=[];for(let i=0;i<j;i++)q.push(9,18,9,0);
 let d=q.length-1,M=q.length+1,D=BigInt(q.slice(0,d).map((x,i)=>i<(d-1)/2?Math.min(9,x):i===(d-1)/2?x/2:Math.max(0,x-9)).join('')),N=(10n**BigInt(M)+1n)*D;
 assert(eq(pairs(N).map(([a,b])=>a+b),q),'real source');
 let rows=[];
 for(let t=0;t<=13;t++){
 let a=[...String(N)].map(Number),m=a.length>>1,q=a.slice(0,m).map((v,i)=>v+a[a.length-1-i]),c=a.length%2?2*a[m]:null,l=[0],h=Array(m+1);for(let i=0;i<m;i++)l.push(+(q[i]+l[i]>=10));h[m]=c===null?l[m]:+(c+l[m]>=10);for(let i=m-1;i>=0;i--)h[i]=+(q[i]+h[i+1]>=10);
 let b=q.map((x,i)=>(x+h[i+1])%10),aa=q.map((x,i)=>(x+l[i])%10);
 let low=a.map((x,i)=>(x+a[a.length-1-i])).reverse(),digits=[],carry=0;
 for(let x of low){digits.push((x+carry)%10);carry=+(x+carry>=10)}if(carry)digits.push(carry);
 let NN=N+rev(N);
 assert(BigInt(digits.reverse().join(''))===NN&&h[0]===String(NN).length-String(N).length,'physical full carry');
 let yp=aa.map((v,i)=>[h[0]?(i===0?1:b[i-1]):b[i],v]),center=c===null?null:(c+l[m])%10;
 if(h[0]&&c!==null){yp.push([b[m-1],center]);center=null}
 else if(h[0]&&c===null)center=b[m-1];
 assert(eq(yp,pairs(NN)),'physical paired output');
 let outputCenter=String(NN).length%2?Number(String(NN)[String(NN).length>>1]):null;
 assert(center===outputCenter && N!==rev(N),'true center and positive safety');
 rows.push({q,c,l,h,b,a:aa,g:h[0],n:String(N),yp,center});
 N=NN;
 }
 let Q=10000n,S=(Q**BigInt(j)-1n)/(Q-1n),P=10n*Q**BigInt(j),Hs=[1089n,10890n,20691n,40293n,79497n];
 for(let t=1;t<=5;t++)assert(BigInt(rows[t].n)===(P+1n)*Hs[t-1]*S,'exact plus contact coefficient');
 let E5=120087n*S+38900n*Q**BigInt(j-1)+7n;
 assert(BigInt(rows[6].n)===(P+1n)*E5,'exact overlap');
 let s=4*j-10;
 assert(eq(rows[12].q,[2,8,10,5,9,9,11,...Array(s).fill(9),11,6,14,11,17])&&rows[12].c===8,'giant9 true row');
 for(let i=7;i<7+s;i++)assert(rows[12].l[i]===1&&rows[12].h[i]===1&&rows[12].l[i+1]===1&&rows[12].h[i+1]===1,'matched11 stock');
 assert(rows[13].n==='2906002'+'0'.repeat(s)+'17527982472'+'0'.repeat(s)+'1996082','exact three-cap output');
 assert(eq(rows[13].q,[4,17,0,12,9,9,3,...Array(s).fill(0),3,14,9,4,15])&&rows[13].c===18,'true terminal');
 return rows;
}
const R=run(4),S=run(5),small=run(3),cuts=[4,4,4,4,4,4,4,5,5,6,7,7,7];
let receipt=[];
for(let t=0;t<13;t++){
 let i=cuts[t],r=R[t],s=S[t],next=R[t+1],nexs=S[t+1],tile=r.q.slice(i,i+4);
 assert(tile.length===4&&eq(ins(r.q,i,tile),s.q)&&r.c===s.c,'source insertion');
 assert(r.l[i]===r.l[i+4]&&r.h[i]===r.h[i+4]&&r.g===s.g,'full carry loop');
 if(r.g)assert(r.b[i-1]===r.b[i+3],'growth delay loop');
 assert(eq(ins(next.q,i,next.q.slice(i,i+4)),nexs.q)&&next.c===nexs.c,'image insertion');
 assert(eq(ins(r.yp,i,r.yp.slice(i,i+4)),s.yp)&&r.center===s.center,'full paired image insertion');
 assert(r.yp.slice(0,i).some(([a,b])=>a!==b),'fixed safety witness before cut');
 receipt.push({t,cut:i,tile,port:[r.l[i],r.h[i],r.g?r.b[i-1]:null],g:r.g,center:r.c,nextCenter:next.c});
}
console.log(JSON.stringify({base:4,small:3,cuts,receipt,calendar:R.slice(0,13).map(r=>r.g).join(''),output:R[13].n}));
