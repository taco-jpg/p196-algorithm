console.log(JSON.stringify((()=>{
const rev=n=>BigInt(String(n).split("").reverse().join(""));
function raw(n){let s=String(n),q=[...s.slice(0,s.length>>1)].map((x,i)=>+x+ +s.at(-1-i));return{q,c:s.length%2?2*+s[s.length>>1]:null,width:s.length,g:+(String(n+rev(n)).length>s.length)}}
function antiStep(q){let n=q.length,L=[0],H=Array(n+1).fill(0);H[n]=1;for(let i=0;i<n;i++)L.push((q[i]+L[i])/10|0);for(let i=n-1;i>=0;i--)H[i]=(q[i]+H[i+1])/10|0;let lo=q.map((x,i)=>(x+L[i])%10),hi=q.map((x,i)=>(x+H[i+1])%10),g=H[0],z=g?[1+lo[0],...hi.slice(0,-1).map((x,i)=>x+lo[i+1]),8+hi[n-1]]:lo.map((x,i)=>x+hi[i]);if(z.some((x,i)=>x+z[z.length-1-i]!=18)||g!==1-L[n])throw Error("anti");return {z,g}}
let k=4,r=27,Q=10n**BigInt(k),B=1234n,C=Q-1n-rev(B),A=B*10n**BigInt(r)+(10n**BigInt(r)-Q)+C,N=(Q+1n)*A;
let q= [...Array(k-1).fill(9),10,8,...Array(k-1).fill(9),...Array(Math.floor((r-2*k)/2)).fill(18)];
if(String(raw(N).q)!==String(q))throw Error("source raw");
let core=[4,2,...Array(k-3).fill(18),2,3,15,16,...Array(k-3).fill(0),16,14],D=r-2*k-2,trace=[],end=null,contactL0;
for(let t=0;t<=47;t++){let x=raw(N);if(N===rev(N))throw Error("pal");if(t>=4&&t<=45){let expected=[...core,...Array(D>>1).fill(18)];if(String(x.q)!==String(expected)||x.c!==(D%2?18:null))throw Error("core literal "+t);if(t<45){let z=antiStep(core);if(z.g!=x.g)throw Error("clock");trace.push({t,D,core:core.length,g:z.g});core=z.z;D-=z.g}else{if(D!==0||x.g!=1)throw Error("not contact");let L=0;while(x.q[L]===9)L++;contactL0=L;end=x}}
if(t>=45)trace.push({t,N:String(N),...x});if(t===46){let w=x.q.slice(1);w[w.length-1]++;if(w.some((v,i)=>v+w[w.length-1-i]!=18)||x.c!==18||contactL0!==1)throw Error("edge defect")}
if(t===47){let w=x.q.slice(1);w[w.length-2]++;if(w.some((v,i)=>v+w[w.length-1-i]!=18)||x.c!==null)throw Error("shifted defect")}
N+=rev(N)}
function step(q,h){let l1=q[0]/10|0,h1=(q[1]+h)/10|0,g=(q[0]+h1)/10|0,lo=[q[0]%10,(q[1]+l1)%10],hi=[(q[0]+h1)%10,(q[1]+h)%10];return{q:g?[1+lo[0],hi[0]+lo[1]]:[lo[0]+hi[0],lo[1]+hi[1]],g}}
let st=[{q:[10,9],cal:"",hs:""}],first=null;
for(let t=1;t<=11;t++){st=st.flatMap(x=>[0,1].map(h=>{let z=step(x.q,h);return{q:z.q,cal:x.cal+z.g,hs:x.hs+h}}));let hit=st.filter(x=>String(x.q)=="9,9");if(hit.length){first={t,count:hit.length,cals:[...new Set(hit.map(x=>x.cal))]};break}}
function opp(P){let q=[...P,...Array(4).fill(9)],n=q.length,L=[0],H=Array(n+1).fill(0);for(let i=0;i<n;i++)L.push((q[i]+L[i])/10|0);H[n]=1-L[n];for(let i=n-1;i>=0;i--)H[i]=(q[i]+H[i+1])/10|0;let lo=q.map((x,i)=>(x+L[i])%10),hi=q.map((x,i)=>(x+H[i+1])%10);let z=H[0]?[1+lo[0],...hi.slice(0,-1).map((x,i)=>x+lo[i+1])]:lo.map((x,i)=>x+hi[i]);if(z.slice(-2).some(x=>x!=9))throw Error("stock");while(z.at(-1)==9)z.pop();return{P:z,g:H[0]}}
let p=[10],cal="",caps=[];for(let t=0;t<11;t++){let x=opp(p);cal+=x.g;caps.push(x.P);p=x.P}
return{trace,contactL:contactL0,head:first,protected:{cal,caps}};
})(),null,2));
