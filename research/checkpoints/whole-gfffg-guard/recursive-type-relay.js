function key(t){return t.join(",")}
function edges(t){let[c,d,em,wm]=t,O=[];let eps=i=>em>>i&1,wrap=i=>wm>>(i-1)&1;
for(let a=0;a<10;a++)for(let b=0;b<10;b++)for(let mask=0;mask<32;mask++){let e=i=>mask>>i&1,s=a+b,p=c+e(0),q=(s+eps(0))%10,cc=s-10*e(0),ee=Math.floor((s+eps(0))/10),ww=0;if(p<0||p>9||cc< -1||cc>9)continue;let ok=true,safe=false;for(let i=1;i<=3;i++){s=p+q;ee|=Math.floor((s+eps(i))/10)<<i;ww|=e(i)<<(i-1);p=s-10*wrap(i)+e(i);q=(s+eps(i))%10;if(i===1)safe=p!==q;if(p<0||p>9){ok=false;break}}if(!ok)continue;s=p+q;let dd=s-10*e(4),aa=d+e(4),bb=(s+eps(4))%10;if(dd< -1||dd>9||aa<0||aa>9)continue;ee|=Math.floor((s+eps(4))/10)<<4;O.push([a*10+b,aa*10+bb,[cc,dd,ee,ww],safe])}return O}
function R(x,n){return n?+String(x).padStart(n,"0").split("").reverse().join(""):0}
function step(t,x,n){let[c,d,em,wm]=t,P=10**n,Q=10*P,eps=i=>em>>i&1,wrap=i=>wm>>(i-1)&1;let L=c*P+x+R(x,n)+eps(0);if(L<0||L>=Q)return -1;for(let i=1;i<=3;i++){L=L+R(L,n+1)+eps(i)-wrap(i)*Q;if(L<0||L>=Q)return -1}let y=d*Q+L+R(L,n+1)+eps(4);return y>=0&&y<10*Q?y:-1}
function livePairs(E,safeOnly=false){let deg=new Uint16Array(100),back=Array.from({length:100},()=>[]),Q=[];for(let e of E)if(!safeOnly||e[2]){deg[e[0]]++;back[e[1]].push(e[0])}for(let i=0;i<100;i++)if(!deg[i])Q.push(i);for(let i=0;i<Q.length;i++)for(let j of back[Q[i]])if(--deg[j]===0)Q.push(j);return Array.from({length:100},(_,i)=>i).filter(i=>deg[i]>0)}
function buildLive(root=[8,3,6,5],cap=40000){let T=[root],I=new Map([[key(root),0]]),E=[],P=[null];for(let i=0;i<T.length;i++){let G=new Map;for(let [a,b,u,s] of edges(T[i])){let k=key(u),z=G.get(k);if(!z){z={u,e:[]};G.set(k,z)}z.e.push([a,b,s])}let A=[];for(let [k,z] of G){let l=livePairs(z.e);if(!l.length)continue;let j=I.get(k);if(j===undefined){j=T.length;T.push(z.u);I.set(k,j);P.push([i,l[0]])}let ls=livePairs(z.e,true);A.push({j,l,ls,e:z.e})}E.push(A);if(T.length>cap)return{cap:T.length,done:i};}return{T,E,P}}
function solve(B){let{T,E}=B,N=T.length*11,BE=Array.from({length:N},()=>[]),BPE=Array.from({length:N},()=>[]),d=new Uint16Array(N);for(let i=0;i<T.length;i++)for(let z=0;z<11;z++){let n=+(z>0),x=n?z-1:0,y=step(T[i],x,n);if(y<0)continue;let a=Math.floor(y/10**(n+1)),b=y%10,p=10*a+b,zn=n?Math.floor(y/10)%10+1:0;for(let e of E[i])if(e.l.includes(p)){let j=e.j*11+zn;BE[i*11+z].push([j,p]);BPE[j].push(i*11+z);d[i*11+z]++}}let Q=[];for(let i=0;i<N;i++)if(!d[i])Q.push(i);for(let i=0;i<Q.length;i++)for(let j of BPE[Q[i]])if(--d[j]===0)Q.push(j);let born=[];for(let i=0;i<N;i++)if(d[i])born.push(i);let P=new Map([["0,0",null]]),F=[[0,0]],hit=null;for(let t=0;t<F.length;t++){let[i,s]=F[t];if(s&&born.some(z=>Math.floor(z/11)===i)){hit=[i,s];break}for(let e of E[i])for(let u of [0,1])if(u?e.ls.length:e.l.length){let s2=s||u,k=e.j+","+s2;if(!P.has(k)){P.set(k,[i,s,u?(e.ls[0]):e.l[0],u]);F.push([e.j,s2])}}}let path=[];if(hit){let h=hit;while(P.get(h.join(","))){let [i,s,p,u]=P.get(h.join(","));path.unshift({type:T[i],pair:p,safe:u,next:T[h[0]]});h=[i,s]}}let birth=[];if(hit){let z=born.find(z=>Math.floor(z/11)===hit[0]),I=new Map;while(!I.has(z)){I.set(z,birth.length);let e=BE[z].find(e=>d[e[0]]);birth.push({type:T[Math.floor(z/11)],center:z%11,pair:e[1],next:T[Math.floor(e[0]/11)],centerNext:e[0]%11});z=e[0]}return{born:born.length,path,birth,cycle:I.get(z)}}return{born:born.length,reachable:F.length,path,firstBorn:born.slice(0,10).map(z=>[T[Math.floor(z/11)],z%11])}}
function future(root=[8,3,6,5],safeHead=false){
 let E=edges(root),H=[],TI=new Map,T=[],seen=new Set;for(let [a,b,t,safe] of E){if(safeHead&&!safe)continue;let k=key(t),j=TI.get(k);if(j===undefined){j=T.length;T.push(t);TI.set(k,j)}let z=[a,b,j,safe].join(",");if(!seen.has(z)){seen.add(z);H.push({a,b,j,safe})}}
 let HE=Array.from({length:100},()=>[]),HP=Array.from({length:100},()=>new Set);for(let i=0;i<H.length;i++){HE[H[i].a].push(i);HP[H[i].b].add(H[i].j)}
 let C=T.map(t=>{let A=new Map;for(let [a,b,u,safe] of edges(t)){let j=TI.get(key(u));if(j===undefined)continue;let k=j*100+a,z=A.get(k);if(!z){z=new Set;A.set(k,z)}z.add(b*2+ +safe)}return A});
 let Q=[],I=new Map,E2=[];function put(s){let k=s.join(",");if(!I.has(k)){I.set(k,Q.length);Q.push(s)}return I.get(k)}
 for(let j=0;j<H.length;j++){let h=H[j];for(let pp of HP[h.a])for(let p=0;p<100;p++)if(C[h.j].has(pp*100+p))put([pp,j,p])}
 for(let i=0;i<Q.length;i++){let[pp,j,p]=Q[i],h=H[j],A=[];for(let z of C[h.j].get(pp*100+p)??[]){let q=z>>1,safe=z&1;for(let jj of HE[h.b])if(C[H[jj].j].has(h.j*100+q))A.push([put([h.j,jj,q]),safe])}E2[i]=A}
 let back=Q.map(()=>[]),d=E2.map(x=>x.length),dead=[];for(let i=0;i<Q.length;i++){if(!d[i])dead.push(i);for(let j of E2[i])back[j[0]].push(i)}for(let i=0;i<dead.length;i++)for(let j of back[dead[i]])if(--d[j]===0)dead.push(j);return{T,H,Q,E2,d,live:Q.length-dead.length}}
function term(t,x,n){let[c,d,em,wm]=t,P=10**n,Q=10*P,eps=i=>em>>i&1,wrap=i=>wm>>(i-1)&1;let L=c*P+x+R(x,n)+eps(0),safe=false;if(L<0||L>=Q)return null;for(let i=1;i<=3;i++){L=L+R(L,n+1)+eps(i)-wrap(i)*Q;if(L<0||L>=Q)return null;if(i===1)safe=L!==R(L,n+1)}let y=d*Q+L+R(L,n+1)+eps(4);return y>=0&&y<10*Q?{y,safe}:null}
function prodSolve(cap=250000){let root=[8,3,6,5],T=[],I=new Map,cache=[],Q=[],P=[],QI=new Map;function putT(t){let k=key(t);if(!I.has(k)){I.set(k,T.length);T.push(t)}return I.get(k)}function put(i,j,f,p){let k=(i*20000+j)*4+f;if(!QI.has(k)){QI.set(k,Q.length);Q.push([i,j,f]);P.push(p)}return QI.get(k)}function get(i){if(!cache[i]){let out=[],by=Array.from({length:100},()=>[]),seen=new Set;for(let[a,b,u,s] of edges(T[i])){let j=putT(u),k=((a*100+b)*20000+j)*2+ +s;if(seen.has(k))continue;seen.add(k);let z=[a,b,j,+s];out.push(z);by[a].push(z)}cache[i]={out,by}}return cache[i]}
 let r=putT(root);put(r,r,0,null);for(let i=0;i<Q.length;i++){let[a,b,f]=Q[i];for(let n=0;n<=1;n++)for(let x=0;x<10**n;x++){let u=term(T[a],x,n);if(!u)continue;let v=term(T[b],u.y,n+2);if(!v||!(f&1||u.safe)||!(f&2||v.safe))continue;let z=i,A=[],B=[],C=[];while(P[z]){let [j,p,q,r]=P[z];A.unshift(p);B.unshift(q);C.unshift(r);z=j}let ds=(v,p)=>p?String(v).padStart(p,"0"):"";let word=(Z,w,n)=>Z.map(p=>Math.floor(p/10)).join("")+ds(w,n)+Z.slice().reverse().map(p=>p%10).join("");return{states:Q.length,done:i,types:T.length,K:word(A,x,n),K1:word(B,u.y,n+2),K2:word(C,v.y,n+4),path:A.length}}
 let A=get(a),B=get(b);for(let x of A.out)for(let y of B.by[x[1]])put(x[2],y[2],f|x[3]|(y[3]<<1),[i,x[0],x[1],y[1]]);
 if(Q.length>cap)return{cap:Q.length,done:i,types:T.length}}
 return{states:Q.length,types:T.length,empty:true}}

// Exact recursive decimal-sum macro type. The width n is arbitrary.
// P=10^n. L=c*P+x+R_n(x)+eps0, three normalized symmetric
// sums L=L+R_(n+1)(L)+eps_i-wrap_i*(10P), ending
// y=d*10P+L+R_(n+1)(L)+eps4. Every intermediate must be in
// [0,10P); y must be in [0,100P).
// If x=a*10^(n-1)+10*z+b, peel both endpoints. Low carry
// floor((a+b+eps0)/10) becomes child eps0; inner leading carry
// e0 gives child c=a+b-10e0. Apply the same identity at each
// flat sum, with inner carry e_i becoming child wrap_i.
// The final leading carry e4 gives child d=p3+q3-10e4.
// This characterizes exact all-width paired-digit paths by
// induction on n, including the n=0,1 terminal exhaustions.
// Fixed-type local recurrent pairs and age-wave are scoped
// restrictions, not general all-time exclusions.
function literal(K){let U="5"+K+"3",W="9"+U+"6";return BigInt("1"+[...W].map(x=>9-+x).join("")+"9")}
function assert(x){if(!x)throw Error("verification failed")}
let B=buildLive(),S=solve(B),F=future(),G=future([8,3,6,5],true),P=prodSolve();
assert(B.T.length===5&&B.E.reduce((s,x)=>s+x.length,0)===4&&S.born===0)
assert(F.T.length===46&&F.H.length===253&&F.Q.length===0)
assert(G.T.length===20&&G.H.length===110&&G.Q.length===0)
assert(P.K==="00693"&&P.K1==="3992299"&&P.K2==="395655549")
let N=literal(P.K),history=[],clock="";
for(let t=0;t<=15;t++){if(t===5)assert(N===literal(P.K1));if(t===10)assert(N===literal(P.K2));let s=String(N),r=BigInt([...s].reverse().join(""));assert(N!==r);history.push(s);if(t<15){let M=N+r;clock+=+(String(M).length>s.length);N=M}}
assert(clock==="10001".repeat(3));
console.log(JSON.stringify({fixedTypes:B.T.length,fixedEdges:B.E.reduce((s,x)=>s+x.length,0),birth:S.born,age:{types:F.T.length,head:F.H.length,states:F.Q.length},safeAge:{types:G.T.length,head:G.H.length,states:G.Q.length},product:P,clock,history,scope:"two safe exact K macros only; third actual calendar loses U guard"}));
