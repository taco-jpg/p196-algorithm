// Exact normalized allflip pair-sum arithmetic with BOTH e (incoming units)
// and c (outgoing leading) carries. Ring F/G map and true even/odd center.
// A centered body (integer U padded width M) receives e, computes sum=U+R+e,
// carry c, complement U'=10^M-1-(sum mod10^M); at G prepend the prescribed
// digit. The periodic ring transition is exact in every ordinary pair, and
// centered() verifies both parity terminal cases including the newborn pair.
// Literal BigInt checks validate both parities and three body repeat counts.
// One-peel T18 helical cap: after the macro, remove the leading sum9 pair.
// Every old layer j>=1 must have end pair sum equal to initial layer j-1.
// Thus a spatial type consists of temporal e,c,G prepend plus end pair sum;
// processing one ordinary layer passes e_next, c_next, next prepend, and
// its initial sum as the deeper end requirement. Root special e=1,c=0,p=0,
// normalized s<9 until final sum9 (rotate clock so unique peel is final).
// phases() is necessary exact first-two-layer gate for possible single peel
// placements, allowing arbitrary deeper carry and postpeel next inner sum.
// All reachable type paths terminate; no arbitrary spatial cap cutoff.
// This excludes only the stationary T18 one-peel shifted-prefix recurrence;
// true centered ring bodies alone are conditional until an exterior is found.
function carry(q,dir){let n=q.length,out=[];for(let start=0;start<2;start++){let a=Array(n),b=start;if(dir===1){for(let i=0;i<n;i++){a[i]=b;b=Math.floor((q[i]+b)/10)}}else{for(let i=n-1;i>=0;i--){a[(i+1)%n]=b;b=Math.floor((q[i]+b)/10)}}if(b===start)out.push(a)}return out}
function ring(q,g){let n=q.length,es=carry(q,1),cs=carry(q,-1),O=[];for(let e of es)for(let c of cs){let aa=q.map((s,i)=>9-(s+c[(i+1)%n])%10),bb=q.map((s,i)=>9-(s+e[i])%10),u=q.map((s,i)=>(g?aa[(i+n-1)%n]:aa[i])+bb[i]);O.push({q:u,e,c,aa,bb})}return O}
function centered(q,t,k,r,g){let n=q.length,O=[];for(let a of ring(q,g)){let j=(k+1)%n,e=a.e[j],c=a.c[j],rr=r<0?-1:9-(2*r+e)%10;if(r<0?e!==c:Math.floor((2*r+e)/10)!==c)continue;let kk=k;if(g){if(r<0)rr=a.aa[k];else{if(a.q[j]!==a.aa[k]+rr)continue;kk=j;rr=-1}}O.push({q:a.q,k:kk,r:rr,e:a.e,c:a.c})}return O}
function search(w,p=3,shift=1){let rings=0,good=[],centers=[],N=19**p;for(let z=0;z<N;z++){let q=Array.from({length:p},(_,i)=>Math.floor(z/19**i)%19);if(q.every(x=>x===q[0]))continue;let u=[...q],rows=[],ok=true;for(let t=0;t<w.length;t++){let v=ring(u,Number(w[t]));if(v.length!==1||v[0].q.every(x=>x===v[0].q[0])){ok=false;break}u=v[0].q;rows.push(v[0])}if(!ok||u.some((x,i)=>x!==q[(i+p-shift)%p]))continue;rings++;good.push(q);
for(let k=0;k<p;k++)for(let r=-1;r<=9;r++){let a={q,k,r},trace=[a];for(let t=0;t<w.length;t++){let v=centered(a.q,t,a.k,a.r,Number(w[t]));if(v.length!==1){a=null;break}a=v[0];trace.push(a)}if(a&&a.r===r&&(a.k+p-shift)%p===k)centers.push({q,k,r,trace})}}
return{w,p,shift,rings,good:good.slice(0,30),centersN:centers.length,centers}}
function phases(w){let T=w.length,N=171,sets=[];for(let peel=0;peel<T;peel++){if(w[peel]!=="0")continue;let E=Array.from({length:T},()=>Array.from({length:N},()=>[]));for(let t=0;t<T;t++)for(let a=0;a<=8;a++)for(let u=0;u<=18;u++)for(let d=0;d<=1;d++){let c=Math.floor((u+d)/10),g=Number(w[t]),a1=g?8-a:17-2*a-c,u1=g?18-a-c-u%10:18-(u+d-10*c)-u%10;if(a1<0||a1>9||u1<0||u1>18)continue;if(t!==peel&&a1<9)E[t][a*19+u].push(a1*19+u1);if(t===peel&&a1===9&&u1<9)for(let v=0;v<=18;v++)E[t][a*19+u].push(u1*19+v)}let count=0;for(let i=0;i<N;i++){let S=new Set([i]);for(let t=0;t<T;t++)S=new Set([...S].flatMap(x=>E[t][x]));if(S.has(i))count++}if(count)sets.push([peel,count])}return sets}
function helical(base,peel,limit=Infinity){const w=base.slice(peel+1)+base.slice(0,peel+1),T=w.length,G=[...w].flatMap((x,i)=>x==="1"?[i]:[]),gi=new Map(G.map((x,i)=>[x,i]));
function enc(e,c,p,z){return e+"|"+c+"|"+p.join("")+"|"+z}
function dec(k){let[e,c,p,z]=k.split("|");return{e:+e,c:+c,p:[...p].map(Number),z:+z}}
function roots(){let R=new Map,p=Array(G.length);function go(t,s,cm,start){if(t===T){if(s===9){let k=enc(0,cm,p,start);R.set(k,start)}return}if(s>8)return;for(let d=0;d<2;d++){let aa=9-s-d,bb=8-s;if(w[t]==="0")go(t+1,aa+bb,cm|(d<<t),start);else{p[gi.get(t)]=aa;go(t+1,bb,cm|(d<<t),start)}}}for(let s=0;s<9;s++)go(0,s,0,s);return R}
function goals(){let R=new Map,body=search(w,3,1);for(let X of body.centers)for(let i=0;i<3;i++){let q=X.q,em=0,cm=0,p=[];for(let t=0;t<T;t++){let a=ring(q,Number(w[t]))[0];em|=a.e[i]<<t;cm|=a.c[i]<<t;if(w[t]==="1")p.push(a.aa[(i+2)%3]);q=a.q}let k=enc(em,cm,p,q[i]);R.set(k,{q:X.q,k:X.k,r:X.r,i})}return R}
function children(key){let {e:em,c:cm,p:pi,z}=dec(key),O=new Map,pn=Array(G.length),S=Array(T);
function go(t,s,en,dn,start){if(t===T){if(s===z){let k=enc(en,dn,pn,start);if(!O.has(k))O.set(k,{k,s:[...S]})}return}let e=(em>>t)&1,c=(cm>>t)&1,ee=Math.floor((s+e)/10),bb=9-(s+e)%10;S[t]=s;for(let d=0;d<2;d++)if(Math.floor((s+d)/10)===c){let aa=9-(s+d)%10;if(w[t]==="0")go(t+1,aa+bb,en|(ee<<t),dn|(d<<t),start);else{pn[gi.get(t)]=aa;go(t+1,pi[gi.get(t)]+bb,en|(ee<<t),dn|(d<<t),start)}}}
for(let s=0;s<=18;s++)go(0,s,0,0,s);return [...O.values()]}
let R=roots(),Z=goals(),Fg=new Map([...R.keys()].map(k=>[k,null])),Bg=new Map([...Z.keys()].map(k=>[k,null])),F=[...R.keys()],B=[...Z.keys()],fc=0,bc=0,hit=F.find(k=>Bg.has(k))||null,rounds=[];
while(!hit&&F.length&&B.length){let side=true,front=side?F:B,own=side?Fg:Bg,other=side?Bg:Fg,next=[];for(let k of front){let es=side?children(k):parents(k);if(side)fc+=es.length;else bc+=es.length;for(let e of es){if(!own.has(e.k)){own.set(e.k,{k,s:e.s});next.push(e.k)}if(other.has(e.k)){hit=e.k;break}}if(hit)break;if(own.size>=limit)return{cap:true,side,F:Fg.size,B:Bg.size,fc,bc,rounds,roots:R.size,goals:Z.size,peel}}if(side)F=next;else B=next;rounds.push([side?1:0,Fg.size,Bg.size,F.length,B.length]);}
let f=[],b=[],body=null,cap=null;if(hit){for(let k=hit;k!==null;){let p=Fg.get(k);f.push({k,...dec(k),s:p?.s||null});k=p?.k??null}for(let k=hit;k!==null;){let p=Bg.get(k);b.push({k,...dec(k),s:p?.s||null});k=p?.k??null}f.reverse();body=Z.get(b.at(-1).k);cap=[R.get(f[0].k),...f.slice(1).map(x=>x.s[0]),...b.slice(0,-1).map(x=>x.s[0])]}
return{peel,w,roots:R.size,goals:Z.size,hit,F:Fg.size,B:Bg.size,fc,bc,rounds,f,b,cap,body}}
function verifyBody(w){let S=search(w,3,1),cases=0,clocks=0;for(let X of S.centers)for(let i=0;i<3;i++)for(let n0 of [1,2,5]){
let n=3*n0+((X.k-i+3)%3)+1,qs=Array.from({length:n},(_,j)=>X.q[(i+j)%3]),hi=qs.map(s=>Math.min(s,9)),lo=qs.map((s,j)=>s-hi[j]).reverse(),st=[...hi,...(X.r<0?[]:[X.r]),...lo].join(""),M=st.length,U=BigInt(st),q=X.q,k=X.k,r=X.r;cases++;
for(let t=0;t<w.length;t++){let g=Number(w[t]),a=ring(q,g)[0],z=centered(q,t,k,r,g)[0],P=10n**BigInt(M),str=U.toString().padStart(M,"0"),R=BigInt([...str].reverse().join("")),e=a.e[i],c=a.c[i],sum=U+R+BigInt(e);if(sum/P!==BigInt(c))throw Error("literal carry");U=P-1n-sum%P;if(g){U+=BigInt(a.aa[(i+2)%3])*P;M++}q=z.q;k=z.k;r=z.r;str=U.toString().padStart(M,"0");for(let j=0;j<Math.floor(M/2);j++)if(+str[j]+ +str[M-1-j]!==q[(i+j)%3])throw Error("literal body pair");if((M%2?+str[Math.floor(M/2)]:-1)!==r)throw Error("literal center");clocks++}
let str=U.toString().padStart(M,"0").slice(1,-1),m=M-2;if(m!==st.length+6)throw Error("width");for(let j=0;j<Math.floor(m/2);j++)if(+str[j]+ +str[m-1-j]!==X.q[(i+j)%3])throw Error("macro shifted body");if((m%2?+str[Math.floor(m/2)]:-1)!==X.r)throw Error("macro center")}
return{cases,clocks,rings:S.rings,centerClosures:S.centersN}}
let W=["001001010101010101","001010101001010101"],expected=[[0,14,16],[0,1,9,10]],counts=[[5872,672,4336],[1024,640,1024,640]],results=[];
for(let i=0;i<W.length;i++){let w=W[i],b=verifyBody(w),ps=phases(w).map(x=>x[0]),xs=ps.map(p=>helical(w,p));if(ps.join()!==expected[i].join()||xs.some((x,j)=>x.cap||x.hit!==null||x.F!==counts[i][j]||x.fc!==x.F-x.roots))throw Error("helical exact closure");results.push({body:b,phases:ps,types:xs.map(x=>[x.F,x.fc,x.goals,x.rounds])})}
console.log(JSON.stringify(results));console.log("PASS true centered period3 bodies; no stationary one-peel helical cap");
