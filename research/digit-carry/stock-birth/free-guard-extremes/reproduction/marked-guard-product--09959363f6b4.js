(pastStarts,{cap=500000,minTail=16,neutral=false}={})=>{
let flags=[1,0,0,0],pow=[1,40,1600,64000],P=40**4,goal=29+40+4800,states=[];for(let a=0;a<40;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)states.push(a+40*b+1600*c+64000*d);
function dec(g,p){return g?{l:Math.floor(p/20),h:Math.floor(p/10)%2,d:p%10}:{l:p>>1,h:p&1,d:0}}
function enc(g,l,h,d){return g?20*l+10*h+d:2*l+h}
let local=[0,1].map(g=>Array.from({length:g?40:4},(_,p)=>{let {l,h,d}=dec(g,p),F=Array.from({length:19},()=>[]),I=Array.from({length:19},()=>[]);for(let x=0;x<=18;x++)for(let H=0;H<=1;H++){let L=+(x+l>=10),D=(x+H)%10;if(h===+(x+H>=10)){let y=(x+l)%10+(g?d:D),z=enc(g,L,H,D);F[x].push([y,z]);I[y].push([x,z])}}return {F,I}}));
let CF=new Map,CI=new Map;
function forward(k,x){let id=k*19+x,R=CF.get(id);if(R)return R;R=[];let p=pow.map(a=>Math.floor(k/a)%40);function go(i,y,z,Q){if(i===4){R.push({v:z,q:Q});return}for(let [x1,t] of local[flags[i]][p[i]].F[y])go(i+1,x1,z+t*pow[i],Q.concat(x1))}go(0,x,0,[x]);CF.set(id,R);return R}
function inverse(k,y){let id=k*19+y,R=CI.get(id);if(R)return R;R=[];let p=pow.map(a=>Math.floor(k/a)%40);function go(i,y,z,Q){if(i<0){R.push({v:z,q:Q.slice().reverse()});return}for(let [x,t] of local[flags[i]][p[i]].I[y])go(i-1,x,z+t*pow[i],Q.concat(x))}go(3,y,0,[]);CI.set(id,R);return R}
function terminal(k){let c=null,cs=[null];for(let i=0;i<4;i++){let g=flags[i],{l,h,d}=dec(g,Math.floor(k/pow[i])%40);if(c===null){if(l!==h)return null;c=g?2*d:null}else{if(h!==+(c+l>=10)||g)return null;c=2*((c+l)%10)}cs.push(c)}return c===4?cs:null}
let idx=new Map(states.map((p,i)=>[p,i])),n=states.length,goalI=idx.get(goal),N=n*n,RF=Array.from({length:n*19},()=>[]),RI=Array.from({length:n*19},()=>[]),FF=Array.from({length:n*19},()=>[]),II=Array.from({length:n*19},()=>[]);
for(let i=0;i<n;i++){let p=states[i];for(let x=0;x<19;x++){let F=[...new Set(forward(p,x).map(e=>idx.get(e.v)))],I=[...new Set(inverse(p,x).map(e=>idx.get(e.v)))];FF[i*19+x]=F;II[i*19+x]=I;for(let j of F)RF[j*19+x].push(i);for(let j of I)RI[j*19+x].push(i)}}
let QT=[],IT=new Map;for(let s of states){let cs=terminal(s);if(cs){let id=s*(minTail+1);IT.set(id,{next:-1,cs});QT.push(id)}}
for(let i=0;i<QT.length;i++){let id=QT[i],m=id%(minTail+1),s=Math.floor(id/(minTail+1)),k=Math.min(minTail,m+1);for(let v of RI[idx.get(s)*19+9]){let p=states[v],z=p*(minTail+1)+k;if(!IT.has(z)){let e=inverse(p,9).find(e=>e.v===s);IT.set(z,{next:id,q:e.q});QT.push(z)}}}
let T=new Set(states.filter(s=>IT.has(s*(minTail+1)+minTail)).map(s=>idx.get(s))),LA=new Int32Array(N).fill(-1),LB=new Int32Array(N).fill(-1),XA=new Uint8Array(N),XB=new Uint8Array(N),A=[],B=[];
for(let s of pastStarts){let u=idx.get(s)*n+idx.get(0);if(LA[u]<0){LA[u]=-2;A.push(u)}}
for(let s of T){let u=s*n+goalI;LB[u]=-2;B.push(u)}
let marked=new Map;let PF=[];for(let f of states)for(let a of forward(f,9))for(let b of forward(a.v,9))if(b.v===f&&a.q[4]===9&&b.q[4]===9){PF.push({f,a,b});break}
for(let p of states)for(let a of inverse(p,9))for(let b of inverse(a.v,9))if(b.v===p&&((a.q[0]===0&&b.q[0]===18)||(a.q[0]===18&&b.q[0]===0)))for(let F of PF){let k=idx.get(p)*n+idx.get(F.f);if(!marked.has(k))marked.set(k,{p,f:F.f,past:[a.q,b.q],future:[F.a.q,F.b.q],tile:[9,9]})}
let meet=A.find(u=>LB[u]!==-1&&marked.has(u))??-1,na=A.length,nb=B.length,da=0,db=0,logs=[];
while(meet<0&&A.length&&B.length){if(na+nb>cap)return{status:'cap',na,nb,da,db,front:[A.length,B.length],tail:T.size,logs};let back=B.length<A.length,Q=back?B:A,NY=[],L=back?LB:LA,M=back?LA:LB,X=back?XB:XA,F=back?RF:FF,I=back?RI:II;
outer:for(let u of Q){let p=Math.floor(u/n),f=u%n;for(let x=0;x<19;x++){let V=I[p*19+x],W=F[f*19+x];for(let v of V)for(let w of W){let z=v*n+w;if(L[z]!==-1)continue;L[z]=u;X[z]=x;NY.push(z);if(M[z]!==-1&&marked.has(z)){meet=z;break outer}}}}
if(back){B=NY;nb+=NY.length;db++}else{A=NY;na+=NY.length;da++}logs.push({back,na,nb,front:[A.length,B.length]})}
if(meet<0)return{status:'empty',na,nb,da,db,tail:T.size,logs};
let X=[],Aids=[meet],u=meet;while(LA[u]>=0){X.push(XA[u]);u=LA[u];Aids.push(u)}X.reverse();Aids.reverse();u=meet;while(LB[u]>=0){X.push(XB[u]);u=LB[u];Aids.push(u)}
let start=states[Math.floor(Aids[0]/n)],past=[],future=[];for(let i=0;i<X.length;i++){let a=Aids[i],b=Aids[i+1],p=states[Math.floor(a/n)],f=states[a%n],r=states[Math.floor(b/n)],s=states[b%n];past.push(inverse(p,X[i]).find(e=>e.v===r).q);future.push(forward(f,X[i]).find(e=>e.v===s).q)}
let p=states[Math.floor(Aids.at(-1)/n)],f=states[Aids.at(-1)%n],tail=[],t=p*(minTail+1)+minTail;while(IT.get(t).next>=0){tail.push(IT.get(t).q);t=IT.get(t).next}
return{status:'positive',na,nb,da,db,tailClasses:T.size,start,guard:X,past,future,tail,centers:IT.get(t).cs,found:{p,f},mark:{...marked.get(meet),i:Aids.indexOf(meet)},markedCount:marked.size,logs}
}