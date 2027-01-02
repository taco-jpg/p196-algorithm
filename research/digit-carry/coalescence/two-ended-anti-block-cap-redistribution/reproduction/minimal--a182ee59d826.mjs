const ten=k=>10n**BigInt(k),rev=(n,w=0)=>BigInt(String(n).padStart(w,"0").split("").reverse().join("")),rv=(n,w)=>Number(rev(BigInt(n),w)),ck=(p,s)=>{if(!p)throw Error(s)};
function make(H,W,d,p,A,w=1){let h=String(H).length,u=h-w,U=ten(u),B=ten(p),L=ten(w),D=A*U+BigInt(d);ck(D>=0n&&D<B,"block");return BigInt(H)*L*B*B+(B-1n-D)*L*B+D*L+BigInt(W)}
function fold(n){let a=String(n).split("").map(Number),m=a.length>>1;return {q:a.slice(0,m).map((x,i)=>x+a[a.length-1-i]),c:a.length%2?2*a[m]:null}}
function map(H,W,d){let h=String(H).length,u=h-1,U=10**u,T=10**h,Rd=rv(d,u),RH=rv(H,h),RW=W,v=d+Rd-U,delta=W+RH-10*Rd,H1=H+Rd+U*RW,W1=delta,j;
 if(v>=0&&delta>=0&&delta<10){j=0}else if(v<=-2&&delta>=10&&delta<20){j=1;H1++;W1-=10}else return null;
 let h1=String(H1).length,u1=h1-1,U1=10**u1;ck(h1===h||h1===h+1,"width");let d1=j?U1+v+1:v;ck(d1>=0&&d1<U1,"new d");return {H:H1,W:W1,d:d1,g:h1-h,j,v}}
function gate(H,W,d){if(String(H).length!==4)return null;let last=d%10,mid=Math.floor(d/10)%10,lead=Math.floor(d/100);if(H%10!==last||lead+last!==9)return null;
 let Htil=Math.floor(H/10),Wtil=10*last+W;if(Htil%10+mid!==9)return null;
 let first=Math.floor(Htil/100),second=Math.floor(Htil/10)%10+last-mid;if(second<0||second>9)return null;
 return {H:10*first+second,W,d:mid,Htil,Wtil,last,mid}}
const id=(H,W,d)=>(H-10)*100+W*10+d,dec=i=>({H:10+Math.floor(i/100),W:Math.floor(i/10)%10,d:i%10}),N=9000;
let edges=[],adj=Array.from({length:N},()=>[]),incoming=Array.from({length:N},()=>[]),stats={states:N,edges:0,immediate:0,delayed:0,invalid:0,thirdGrowth:0,maxT:0,validSteps:0,maxG:0,firstValid:0,at2G:0,first2G:0,gaugeGate:0,pairGate:0},checks=0;
function audit(start,hist,target,p){let A=(ten(p-1)-1n)/9n*2n,n=make(start.H,start.W,start.d,p,A),n0=n;ck(n!==rev(n),"source safe");for(let z of hist){let nn=n+rev(n),u=String(z.H).length-1,U=ten(u),A1=z.j?(ten(p)-U)/U:0n;ck(nn===make(z.H,z.W,z.d,p,A1),"actual step");ck(nn!==rev(nn),"step safe");ck((String(nn).length-String(n).length)===z.g,"actual g");n=nn;checks++}
 let last=hist.at(-1),B=ten(p),U=1000n,D=last.j?B+BigInt(last.v)+1n:BigInt(last.v),Dtil=BigInt(9-target.last)*(B/10n)+D/10n,At=Dtil/10n;
 ck(Dtil%10n===BigInt(target.mid),"gauge d");let ng=make(target.Htil,target.Wtil,target.mid,p,At,2);ck(ng===n,"literal cap redistribution");let p1=p+1,Anew=(ten(p1-1)-1n)/9n*3n,nn=make(target.H,target.W,target.d,p1,Anew);ck(JSON.stringify(fold(ng))===JSON.stringify(fold(nn)),"rank alias raw/center");ck(ng+rev(ng)===nn+rev(nn),"rank alias common next");ck(nn!==rev(nn),"target safe");checks+=2;return {seed:String(n0),out:String(n),alias:String(nn),next:String(nn+rev(nn))}}
for(let i=0;i<N;i++){let start=dec(i),z=start,gs=0,hist=[],p=6,A=(ten(p-1)-1n)/9n*2n,n=make(start.H,start.W,start.d,p,A);ck(n!==rev(n),"initial safe");for(let t=1;t<=14;t++){let nxt=map(z.H,z.W,z.d);if(!nxt){stats.invalid++;break}if(gs+nxt.g>2){stats.thirdGrowth++;break}gs+=nxt.g;z=nxt;hist.push(nxt);stats.validSteps++;if(t===1)stats.firstValid++;stats.maxG=Math.max(stats.maxG,gs);let U=ten(String(z.H).length-1),A1=z.j?(ten(p)-U)/U:0n,nn=n+rev(n);ck(nn===make(z.H,z.W,z.d,p,A1),"literal valid cap step");ck(nn!==rev(nn)&&(String(nn).length-String(n).length)===z.g,"literal safe clock");n=nn;checks++;
 if(gs===2){stats.at2G++;if(nxt.g)stats.first2G++;if(z.H%10===z.d%10&&Math.floor(z.d/100)+z.d%10===9){stats.gaugeGate++;if(Math.floor(z.H/10)%10+Math.floor(z.d/10)%10===9)stats.pairGate++}let g=gate(z.H,z.W,z.d);if(g){let j=id(g.H,g.W,g.d),edge={i,j,t,G:hist.map(x=>x.g).join(""),hist:hist.slice(),gate:g,example:audit(start,hist,g,6)};edges.push(edge);adj[i].push(j);incoming[j].push(i);stats.edges++;if(nxt.g)stats.immediate++;else stats.delayed++}}
 stats.maxT=Math.max(stats.maxT,t)}}
let deg=adj.map(a=>a.length),dead=[];for(let i=0;i<N;i++)if(!deg[i])dead.push(i);for(let i=0;i<dead.length;i++)for(let j of incoming[dead[i]])if(!--deg[j])dead.push(j);let live=N-dead.length,cy=null;
if(live){let i=deg.findIndex(x=>x>0),seen=new Map(),path=[];while(!seen.has(i)){seen.set(i,path.length);let e=edges.find(e=>e.i===i&&deg[e.j]);path.push(e);i=e.j}cy=path.slice(seen.get(i));}
console.log(JSON.stringify({stats,checks,live,edges,cy}));
