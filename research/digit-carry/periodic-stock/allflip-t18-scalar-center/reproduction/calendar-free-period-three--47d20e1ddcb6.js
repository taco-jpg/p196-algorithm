// Corrected calendar-free normalized period3 body and two-pair cap gate.
// Both units e and high c are the unique periodic carries of each nonconstant
// ring (only all-nine ring would be ambiguous). centered() checks the actual
// high/low terminal carry, odd center complement, G newborn pair, and phase.
// Greatest both-F/G closed subset retains exact body paths for ANY clock word,
// provided the actual entering e/c/prepend agree with the ring. This is a
// conditional body, not an actual decimal Lychrel seed.
// robustCap() attaches a special K outer pair (incoming e=1, high c_out=0,
// G prepend0) and at most one additional ordinary pair, uses full actual
// units/high propagation into one complete periodic padding, then greedily
// peels every outer sum9 pair (which commutes with normalized K dynamics).
// True center phase is shifted with peel; center arithmetic remains literal.
// The complete finite cap graph has no recurrent path, regardless of head.
// Exclusion only for cap bound two and this robust period3 body family;
// growing or other-body caps not excluded. No temporal horizon.
function carry(q,dir){let n=q.length,out=[];for(let start=0;start<2;start++){let a=Array(n),b=start;if(dir===1){for(let i=0;i<n;i++){a[i]=b;b=Math.floor((q[i]+b)/10)}}else{for(let i=n-1;i>=0;i--){a[(i+1)%n]=b;b=Math.floor((q[i]+b)/10)}}if(b===start)out.push(a)}return out}
function ring(q,g){let n=q.length,es=carry(q,1),cs=carry(q,-1),O=[];for(let e of es)for(let c of cs){let aa=q.map((s,i)=>9-(s+c[(i+1)%n])%10),bb=q.map((s,i)=>9-(s+e[i])%10),u=q.map((s,i)=>(g?aa[(i+n-1)%n]:aa[i])+bb[i]);O.push({q:u,e,c,aa,bb})}return O}
function centered(q,t,k,r,g){let n=q.length,O=[];for(let a of ring(q,g)){let j=(k+1)%n,e=a.e[j],c=a.c[j],rr=r<0?-1:9-(2*r+e)%10;if(r<0?e!==c:Math.floor((2*r+e)/10)!==c)continue;let kk=k;if(g){if(r<0)rr=a.aa[k];else{if(a.q[j]!==a.aa[k]+rr)continue;kk=j;rr=-1}}O.push({q:a.q,k:kk,r:rr,e:a.e,c:a.c})}return O}
function search(w,p=3,shift=1){let rings=0,good=[],centers=[],N=19**p;for(let z=0;z<N;z++){let q=Array.from({length:p},(_,i)=>Math.floor(z/19**i)%19);if(q.every(x=>x===q[0]))continue;let u=[...q],rows=[],ok=true;for(let t=0;t<w.length;t++){let v=ring(u,Number(w[t]));if(v.length!==1||v[0].q.every(x=>x===v[0].q[0])){ok=false;break}u=v[0].q;rows.push(v[0])}if(!ok||u.some((x,i)=>x!==q[(i+p-shift)%p]))continue;rings++;good.push(q);
for(let k=0;k<p;k++)for(let r=-1;r<=9;r++){let a={q,k,r},trace=[a];for(let t=0;t<w.length;t++){let v=centered(a.q,t,a.k,a.r,Number(w[t]));if(v.length!==1){a=null;break}a=v[0];trace.push(a)}if(a&&a.r===r&&(a.k+p-shift)%p===k)centers.push({q,k,r,trace})}}
return{w,p,shift,rings,good:good.slice(0,30),centersN:centers.length,centers:centers.slice(0,5)}}
function robust(p=3){let nodes=[],id=new Map,key=(q,k,r)=>q.join(",")+"|"+k+"|"+r;for(let z=0;z<19**p;z++){let q=Array.from({length:p},(_,i)=>Math.floor(z/19**i)%19);if(q.every(x=>x===q[0]))continue;for(let k=0;k<p;k++)for(let r=-1;r<=9;r++){id.set(key(q,k,r),nodes.length);nodes.push({q,k,r})}}let A=Array.from({length:nodes.length},()=>[[],[]]),R=Array.from({length:nodes.length},()=>[]),E=0;
for(let i=0;i<nodes.length;i++){let x=nodes[i];for(let g=0;g<2;g++)for(let z of centered(x.q,0,x.k,x.r,g)){let j=id.get(key(z.q,z.k,z.r));if(j!==undefined&&!A[i][g].includes(j)){A[i][g].push(j);R[j].push([i,g]);E++}}}
let l=new Uint8Array(nodes.length);l.fill(1);let Q=[],cnt=A.map(x=>x.map(y=>y.length));for(let i=0;i<nodes.length;i++)if(!cnt[i][0]||!cnt[i][1]){l[i]=0;Q.push(i)}for(let i of Q)for(let [a,g]of R[i])if(l[a]&&!--cnt[a][g]){l[a]=0;Q.push(a)}
return{p,n:nodes.length,E,live:nodes.filter((x,i)=>l[i]).length,examples:nodes.filter((x,i)=>l[i])}}
function robustCap(){let B=robust(3).examples,p=3,key=(q,k,r)=>q.join(",")+"|"+k+"|"+r,BI=new Map(B.map((x,i)=>[key(x.q,x.k,x.r),i])),nodes=[],id=new Map,rot=(q,j)=>q.slice(j).concat(q.slice(0,j)),kkey=(b,a)=>b+"|"+a.join(",");
for(let b=0;b<B.length;b++)for(let a=0;a<9;a++)for(let v=-1;v<=18;v++){if(v===B[b].q[1])continue;let A=v<0?[a]:[a,v];id.set(kkey(b,A),nodes.length);nodes.push({b,a:A})}
let pre=B.map(x=>[0,1].map(g=>({ring:ring(x.q,g)[0],center:centered(x.q,0,x.k,x.r,g)[0]})));
function stepNode(x,g){let {b,a}=x,{q,k,r}=B[b],{ring:r0,center:z}=pre[b][g],u=[...a];for(let j=0;j<p+1;j++)u.push(q[(a.length+j)%p]);let n=u.length,c=Array(n+1);c[n]=r0.c[n%p];for(let i=n-1;i>=0;i--)c[i]=Math.floor((u[i]+c[i+1])/10);if(c[0]!==0||u[0]>8)return null;let e=1,P=0,v=[];for(let i=0;i<n;i++){let aa=9-(u[i]+c[i+1])%10,bb=9-(u[i]+e)%10;v.push((g?P:aa)+bb);P=aa;e=Math.floor((u[i]+e)/10)}if(v.at(-1)!==r0.q[(n-1)%p])throw Error("padding");let peel=0;while(v[0]===9){v.shift();peel++}if(!v.length||v[0]>8)return null;let qq=rot(r0.q,peel%p),kk=(z.k+p-peel%p)%p;while(v.length>1&&v.at(-1)===qq[(v.length-1)%p])v.pop();if(v.length>2)return null;let bb=BI.get(key(qq,kk,z.r));if(bb===undefined)throw Error("robust closure");return{b:bb,a:v,w:g-2*peel,p:peel}}
let E=[],A=Array.from({length:nodes.length},()=>[]),R=Array.from({length:nodes.length},()=>[]);
for(let i=0;i<nodes.length;i++)for(let g=0;g<2;g++){let z=stepNode(nodes[i],g);if(!z)continue;let j=id.get(kkey(z.b,z.a));if(j===undefined)throw Error("cap canonical");let e={i,j,g,w:z.w,p:z.p};E.push(e);A[i].push(e);R[j].push(e)}
let l=new Uint8Array(nodes.length);l.fill(1);let P=[],ind=R.map(x=>x.length),out=A.map(x=>x.length);for(let i=0;i<nodes.length;i++)if(!ind[i]||!out[i]){l[i]=0;P.push(i)}for(let i of P){for(let e of R[i])if(l[e.i]&&!--out[e.i]){l[e.i]=0;P.push(e.i)}for(let e of A[i])if(l[e.j]&&!--ind[e.j]){l[e.j]=0;P.push(e.j)}}let L=nodes.flatMap((x,i)=>l[i]?[i]:[]),es=E.filter(e=>l[e.i]&&l[e.j]);
return{B,nodes,E,A,R,l,L,es,stepNode}}
function cycleCap(headed=false){let C=robustCap(),N=C.L.length,idx=new Map(C.L.map((x,i)=>[x,i])),nodes=[],E=[];
if(!headed){nodes=C.L.map(i=>({...C.B[C.nodes[i].b],a:C.nodes[i].a,q0:0}));E=C.es.map(e=>({...e,i:idx.get(e.i),j:idx.get(e.j)}))}
else {for(let i of C.L)for(let q0=1;q0<=18;q0++)nodes.push({...C.B[C.nodes[i].b],a:C.nodes[i].a,q0});for(let e of C.es)for(let q=1;q<=18;q++)for(let h=0;h<2;h++)if(Math.floor((q+h)/10)===e.g){let qq=e.g?q%10+1:q+(q+h)%10;E.push({...e,i:18*idx.get(e.i)+q-1,j:18*idx.get(e.j)+qq-1})}}
let D=new Float64Array(nodes.length),pre=Array(nodes.length).fill(null),u=-1,V=nodes.length;for(let t=0;t<V;t++){u=-1;for(let e of E){let w=e.w*V+1;if(D[e.j]<D[e.i]+w){D[e.j]=D[e.i]+w;pre[e.j]=e;u=e.j}}if(u<0)break}let cy=[];if(u>=0){for(let t=0;t<V;t++)u=pre[u].i;let x=u;do{let e=pre[x];cy.push(e);x=e.i}while(x!==u&&cy.length<=V);cy.reverse()}
return{robust:C.B.length,n:C.nodes.length,e:C.E.length,live:N,liveE:C.es.length,head:headed,headN:V,headE:E.length,cycle:cy.map(e=>[nodes[e.i],e.g,e.p,e.w]),weight:cy.reduce((s,e)=>s+e.w,0)}}

let r=cycleCap(false);console.log(JSON.stringify(r));if(r.robust!==1098||r.n!==187758||r.e!==70166||r.live!==0)throw Error("robust cap graph");console.log("PASS positive calendar-free centered body, no two-pair cap recurrence");
