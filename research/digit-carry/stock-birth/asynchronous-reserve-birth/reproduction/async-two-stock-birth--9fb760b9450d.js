(P,T)=>{
const CUT=[53,107,164,218,284,344,398],loop=[0,90,120,11,1,9,9],R=P.rows[9].q;
const ranges=[[53,74,9,1],[127,146,18,1],[200,224,0,3],[277,299,9,1],[352,392,18,19],[445,467,9,1],[520,542,0,1]];
function make9(ps){let q=[],starts=[],ends=[],j=0;for(let i=0;i<ranges.length;i++){let [a,b,x,n]=ranges[i];q.push(...R.slice(j,a));starts.push(q.length);q.push(...Array(n+ps[i]).fill(x));ends.push(q.length);j=b}q.push(...R.slice(j));return {q,c:0,starts,ends}}
function carry(q,c){let m=q.length,L=Array(m+1).fill(0),H=Array(m+1).fill(0),lo=Array(m),hi=Array(m);for(let i=0;i<m;i++){let z=q[i]+L[i];L[i+1]=Math.floor(z/10);lo[i]=z%10}let cd=c==null?null:(c+L[m])%10;H[m]=c==null?L[m]:Math.floor((c+L[m])/10);for(let i=m-1;i>=0;i--){let z=q[i]+H[i+1];H[i]=Math.floor(z/10);hi[i]=z%10}let g=H[0],y=q.map((_,i)=>lo[i]+(g?(i?hi[i-1]:1):hi[i]));let z;if(c==null){z=g?2*hi[m-1]:null}else if(g){z=null;y.push(cd+hi[m-1])}else z=2*cd;return {q:y,c:z,g,L,H,lo,hi}}
function runs(q,n=4){let a=[];for(let i=0;i<q.length;){let j=i+1;while(j<q.length&&q[j]===q[i])j++;if(j-i>=n&&[0,9,18].includes(q[i]))a.push([i,j,q[i],j-i]);i=j}return a}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b)}
function assert(x,s){if(!x)throw Error(s)}
function dig(q,c){return q.map(x=>Math.min(9,x)).join("")+(c==null?"":String(c/2))+q.slice().reverse().map(x=>Math.max(0,x-9)).join("")}
function fold(n){let s=String(n),m=Math.floor(s.length/2);return {q:Array.from({length:m},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?2*+s[m]:null}}
function insert(row,ps,t){let q=[],j=0,starts=[];for(let i=0;i<CUT.length;i++){let k=CUT[i];q.push(...row.q.slice(j,k));starts.push(q.length);q.push(...Array(ps[i]).fill(T.removed[i].loop[t][0]));j=k}q.push(...row.q.slice(j));return {q,c:row.c,starts}}
assert(eq(make9([0,0,0,0,0,0,0]).q,T.rows[9].q),"trim shape");
let S=make9(loop),q=S.q,c=S.c,rows=[],surface;
for(let t=0;t<=442;t++){let s=carry(q,c);if(t<441)assert(s.g===+((t+5)%4===0),"old clock "+t);if(t===316)surface=runs(q).filter(x=>x[2]!==9);rows.push({q,c,g:s.g,L:s.L,H:s.H});q=s.q;c=s.c}
assert(eq(surface,[[186,190,18,4],[371,375,0,4],[470,474,18,4],[609,613,0,4]]),"all4");
assert(rows[441].L[54]===0&&rows[441].H[54]===0,"release");
assert(runs(rows[442].q).some(x=>x[0]===52&&x[1]===163&&x[2]===18),"birth");
let k=164,cone=[{t:441,k}];for(let t=440;t>=0;t--){let r=rows[t],i=r.g?k-1:k;while(i<r.q.length&&r.q[i]===9)i++;assert(i<r.q.length,"center cone");k=i+1;cone.push({t,k})}
assert(k===594&&k<S.starts[6],"cone bound");
let base=loop.slice();base[0]=20;base[6]+=1000;let I=insert(T.rows[0],base,0),p0=I.starts[0]+7,p1=I.starts[6]+700;
let n=BigInt(dig(I.q,I.c)),seed=String(n),Rfull=[],max=451,checks=[],last;
q=I.q;c=I.c;
for(let t=0;t<=max;t++){
  let f=fold(n);assert(eq(f.q,q)&&f.c===c,"actual folded "+t);let st=String(n);assert(st!==st.split("").reverse().join(""),"actual palindrome "+t);
  let s=carry(q,c);
  let b=[p0,p1].map(i=>{let z=q[i],D=s.g?(i?s.hi[i-1]:1):0,E=s.g?s.hi[i]:0;assert(s.L[i]===s.L[i+1]&&s.H[i]===s.H[i+1]&&D===E,"loop "+t+"/"+i);return [z,s.L[i],s.H[i],D,s.q[i]]});
  if(t<=9)assert(eq(q,insert(T.rows[t],base,t).q)&&c===T.rows[t].c,"nine birth "+t);
  if(t===450)assert(q[p0]===9&&s.L[p0]===0&&s.H[p0]===0,"pumped release");
  if(t===451)assert(q[p0]===18&&q[p1]===0,"pumped birth");
  if(t===451)last={q,c,runs:runs(q),p0,p1,n:st};
  checks.push({t,g:s.g,c,b});
  n+=BigInt(st.split("").reverse().join(""));q=s.q;c=s.c
}
return {scope:"Exact original integer replay through 451 clocks and both independent singleton full-port loops at every clock. The two pump cuts persist across the leading matched00 release and terminal-zero reservoir. Finite only.",surface,cone,sourceParams:loop,baseParams:base,cuts:[p0,p1],seed,checks,last,release:{t:441,q:rows[441].q,c:rows[441].c},birth:{t:442,q:rows[442].q,c:rows[442].c}}
}