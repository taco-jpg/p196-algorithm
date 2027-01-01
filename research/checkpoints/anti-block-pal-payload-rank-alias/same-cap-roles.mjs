const ten=k=>10n**BigInt(k),len=x=>String(x<0n?-x:x).length,rv=x=>BigInt(String(x).split("").reverse().join("")),ck=(p,s)=>{if(!p)throw Error(s)};
function norm(c,d){while(d>0&&c.every(x=>x%10n===0n)){c=c.map(x=>x/10n);d--}return {c,d}}
function eq(a,b){let d=Math.max(a.d,b.d);return a.c.every((x,i)=>x*ten(d-a.d)===b.c[i]*ten(d-b.d))}
function rep(x,e){return e>=0?{n:x*ten(e),d:0}:{n:x,d:-e}}
function plus(x,y){let d=Math.max(x.d,y.d);return {n:x.n*ten(d-x.d)+y.n*ten(d-y.d),d}}
function reverse(P){let [C,B,A]=P.c,cneg=C<0n,b=B-(cneg?1n:0n),bneg=b<0n,E=A-(bneg?1n:0n);ck(E>0n,"leading");
 let w=len(E),M=ten(w);
 function block(x){let neg=x<0n,z=neg?-x-1n:x,v=rep(rv(z),w-len(z));return neg?[plus({n:M,d:0},{n:-v.n,d:v.d}),-M]:[v,0n]}
 let [r0,k0]=block(C),[r1,k1]=block(b),x0={n:k1+rv(E),d:0},x1=plus(r1,{n:k0,d:0}),x2=r0,d=Math.max(x0.d,x1.d,x2.d);
 return norm([x0.n*ten(d-x0.d),x1.n*ten(d-x1.d),x2.n*ten(d-x2.d)],d)
}
function next(P,R){let d=Math.max(P.d,R.d);return norm(P.c.map((x,i)=>x*ten(d-P.d)+R.c[i]*ten(d-R.d)),d)}
function bound(P){return Math.max(P.d+1,...P.c.map(len))+3}
function val(P,p){let Q=ten(p),n=P.c[0]+P.c[1]*Q+P.c[2]*Q*Q;ck(n%ten(P.d)===0n,"integer");return n/ten(P.d)}
function ser(P){return {c:P.c.map(String),d:P.d}}
function key(P){return P.d+":"+P.c.join(",")}const fam=[];for(let h=1;h<=9;h++)for(let a=0;a<=9;a++)fam.push({h,a,P:norm([BigInt(h+a-10),BigInt(9-2*a),BigInt(h+a+1)],0)});
let tar=new Map();for(let i=0;i<fam.length;i++)for(let r=0;r<=1;r++){let [C,B,A]=fam[i].P.c,k=key(norm([C,B*ten(r),A*ten(2*r)],0));if(!tar.has(k))tar.set(k,[]);tar.get(k).push([i,r])}
let log=[],edges=[],checks=0,unknown=0,unsafe=0,maxT=0;for(let i=0;i<fam.length;i++){let P=fam[i].P,t=0,reason="",hist=[P],minP=10;while(true){let R=reverse(P),d=Math.max(P.d,R.d),dif=P.c.map((x,j)=>x*ten(d-P.d)-R.c[j]*ten(d-R.d));minP=Math.max(minP,bound(P),bound(R),...dif.map(x=>len(x)+2));if(eq(P,R)){reason="pal";unsafe++;break}if(t&&tar.has(key(P)))for(let [j,r] of tar.get(key(P)))edges.push({i,j,r,t,minP,hist:hist.map(ser)});if(P.c[2]>1900n*ten(P.d)){reason="cross";break}if(t>=100){reason="cap";unknown++;break}P=next(P,R);hist.push(P);t++}
 maxT=Math.max(maxT,t);let p=minP+3,n=val(hist[0],p);for(let i=0;i<hist.length;i++){ck(n===val(hist[i],p),"literal recurrence");ck(rv(n)===val(reverse(hist[i]),p),"literal reverse");n+=rv(n);checks++}log.push({i,t,reason,minP})}
let adj=fam.map(()=>[]),rev=fam.map(()=>[]);for(let e of edges){adj[e.i].push(e.j);rev[e.j].push(e.i)}let live=new Set(fam.map((_,i)=>i));while(true){let a=[...live].filter(i=>adj[i].some(j=>live.has(j)));if(a.length===live.size)break;live=new Set(a)}
console.log(JSON.stringify({edges:edges.map(e=>({...e,from:[fam[e.i].h,fam[e.i].a],to:[fam[e.j].h,fam[e.j].a]})),live:[...live],checks,unknown,unsafe,maxT,reasons:log.reduce((a,x)=>(a[x.reason]=(a[x.reason]??0)+1,a),{}),log}));