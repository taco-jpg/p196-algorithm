'use strict';
const assert=require('node:assert/strict');
// Source and target physical folded reader states are 2*l+h.
const edge=Array.from({length:4},()=>[]),byQ=Array.from({length:4},()=>Array.from({length:19},()=>[]));
for(let s=0;s<4;s++)for(let t=0;t<4;t++)for(let q=0;q<=18;q++){let d=q+(s>>1)-10*(t>>1),e=q+(t&1)-10*(s&1);if(d>=0&&d<=9&&e>=0&&e<=9){let x={s,t,q,d,e};edge[s].push(x);byQ[s][q].push(x)}}
const validTerm=(par,s,c)=>par===0?c===-1&&(s>>1)===(s&1):c>=0&&c<=18&&(c%2===0)&&Math.floor((c+(s>>1))/10)===(s&1);
const terms=(par,s)=>par===0?(validTerm(par,s,-1)?[-1]:[]):Array.from({length:10},(_,i)=>2*i).filter(c=>validTerm(par,s,c));
const X=(g,p,x,first)=>'X:'+g+','+p+','+(first?1:0)+','+x.s+','+x.q+','+x.t;
const T=(g,p,s,c)=>'T:'+g+','+p+','+s+','+c;
let ids=new Map,names=[''],R=[],rowLabels=new Set;
function id(s){if(!ids.has(s)){ids.set(s,names.length);names.push(s)}return ids.get(s)}
function add(...w){R.push(w)}
function rowX(g,p,x,first){let v=id(X(g,p,x,first));rowLabels.add(v);return v}
function rowT(g,p,s,c){let v=id(T(g,p,s,c));rowLabels.add(v);return v}
let stats=[];
for(let g=0;g<2;g++)for(let p=0;p<2;p++)for(let gp=0;gp<2;gp++){
 let pp=p^g,key=(s,t,d,f)=>[s,t,d,f?1:0].join(','),states=[],K=new Map,E=[],Ends=[];
 function get(s,t,d,f){let k=key(s,t,d,f);if(!K.has(k)){K.set(k,states.length);states.push({s,t,d,f,k})}return K.get(k)}
 let start=get(g,gp,g?1:-1,true);
 for(let i=0;i<states.length;i++){
  let {s,t,d,f}=states[i];
  for(let a of edge[s]){
   if(f&&a.q===0)continue;
   let y=a.d+(g?d:a.e);
   for(let b of byQ[t][y]){
    if(f&&b.q===0)continue;
    let j=get(a.t,b.t,g?a.e:-1,false);E.push({i,j,a,b});
   }
  }
  if(f)continue;
  for(let c of terms(p,s)){
   let z=p?c+(s>>1)-10*(s&1):-1;
   if(!g){let cp=p?2*z:-1;if(validTerm(pp,t,cp))Ends.push({i,c,cp,tt:t,b:null})}
   else if(!p){let cp=2*d;if(validTerm(pp,t,cp))Ends.push({i,c,cp,tt:t,b:null})}
   else for(let b of byQ[t][z+d])if(validTerm(pp,b.t,-1))Ends.push({i,c,cp:-1,tt:b.t,b});
  }
 }
 let live=new Set(Ends.map(x=>x.i));let change=true;while(change){change=false;for(let a of E)if(live.has(a.j)&&!live.has(a.i)){live.add(a.i);change=true}}
 if(!live.has(start)){stats.push({g,p,gp,live:0});continue}
 const V=i=>id('V:'+g+','+p+','+gp+','+states[i].k);
 add(V(start));let ecount=0;
 for(let a of E)if(live.has(a.i)&&live.has(a.j)){add(rowX(g,p,a.a,states[a.i].f),V(a.j),-rowX(gp,pp,a.b,states[a.i].f),-V(a.i));ecount++}
 for(let z of Ends)if(live.has(z.i)){let w=[rowT(g,p,states[z.i].s,z.c),-rowT(gp,pp,z.tt,z.cp)];if(z.b)w.push(-rowX(gp,pp,z.b,false));w.push(-V(z.i));add(...w)}
 stats.push({g,p,gp,live:live.size,edges:ecount,terms:Ends.length})
}
// All genuine Bad row words are set equal to the identity, via a potential
// on the backward-live path graph, with exact final center equality.
for(let g=0;g<2;g++)for(let p=0;p<2;p++){
 let S=[],K=new Map,E=[],Ends=[],key=(s,d,f)=>[s,d,f?1:0].join(',');
 function get(s,d,f){let k=key(s,d,f);if(!K.has(k)){K.set(k,S.length);S.push({s,d,f,k})}return K.get(k)}
 let st=get(g,g?1:-1,true);
 for(let i=0;i<S.length;i++){
  let {s,d,f}=S[i];
  for(let a of edge[s])if((!f||a.q!==0)&&(a.d===(g?d:a.e))){let j=get(a.t,g?a.e:-1,false);E.push({i,j,a})}
  if(!f)for(let c of terms(p,s))if(!g||!p||c+(s>>1)-10*(s&1)===d)Ends.push({i,c});
 }
 let live=new Set(Ends.map(x=>x.i)),change=true;while(change){change=false;for(let a of E)if(live.has(a.j)&&!live.has(a.i)){live.add(a.i);change=true}}
 if(!live.has(st))continue;
 const W=i=>id('W:'+g+','+p+','+S[i].k);
 add(W(st));for(let a of E)if(live.has(a.i)&&live.has(a.j))add(W(a.i),rowX(g,p,a.a,S[a.i].f),-W(a.j));
 for(let z of Ends)if(live.has(z.i))add(W(z.i),rowT(g,p,S[z.i].s,z.c));
}

// Noncancellative model: designated true heads are the global identity;
// every other generator maps to zero or a single matrix unit E_(a,b).
// This does not impose arbitrary dimension; endpoint equivalence classes
// determine the finite color set after the monotone chase.
const units=new Set(R.filter(w=>w.length===1).map(w=>w[0]));
const eqs=[];
for(let w of R){
 if(w.length===1)continue;
 let at=w.findIndex(x=>x<0);
 let lhs=(at<0?w:w.slice(0,at)).filter(x=>!units.has(x)),rhs=at<0?null:w.slice(at).reverse().map(x=>-x).filter(x=>!units.has(x));
 assert(lhs.length>0);assert(rhs===null||rhs.length>0);assert(lhs.every(x=>x>0));assert(rhs===null||rhs.every(x=>x>0));
 eqs.push([lhs,rhs]);
}
const N=names.length,cap=20000000,stateCap=10000;
let work=0,attempts=0;
// A previously closed state remains closed except where a mark or endpoint
// equality changes. Index every equation by its incident generator. On a
// union, every newly equal pair has one endpoint in the smaller old class;
// enqueueing incident equations of those members reaches every changed
// word-product predicate. The stored member arrays are immutable per copy.
const occ=Array.from({length:N},()=>[]);
for(let j=0;j<eqs.length;j++)for(let x of new Set(eqs[j][0].concat(eqs[j][1]||[])))occ[x].push(j);
function blank(){return {m:new Uint8Array(N),p:Int32Array.from({length:2*N},(_,i)=>i),members:Array.from({length:2*N},(_,i)=>[i]),dirty:new Set(),notify:null}}
function copy(A){return {m:A.m.slice(),p:A.p.slice(),members:A.members.slice(),dirty:new Set(),notify:null}}
function find(A,x){while(A.p[x]!==x){A.p[x]=A.p[A.p[x]];x=A.p[x]}return x}
function touch(A,x){if(A.notify)A.notify(x);else A.dirty.add(x)}
function join(A,x,y){x=find(A,x);y=find(A,y);if(x===y)return;
 let U=A.members[x],V=A.members[y],small=U.length<=V.length?U:V;
 for(let e of small)touch(A,e>>1);
 if(x>y)[x,y]=[y,x];A.p[y]=x;A.members[x]=U.concat(V);A.members[y]=null
}
function mark(A,x){assert(!units.has(x));if(!A.m[x]){A.m[x]=1;touch(A,x)}}
function force(A,w){for(let j=0;j<w.length;j++){mark(A,w[j]);if(j)join(A,2*w[j-1]+1,2*w[j])}}
function nz(A,w){if(w===null)return false;for(let j=0;j<w.length;j++)if(!A.m[w[j]]||j&&find(A,2*w[j-1]+1)!==find(A,2*w[j]))return false;return true}
function chase(A){
 attempts++;
 let Q=[],inQ=new Uint8Array(eqs.length);
 function enqueue(x){for(let j of occ[x])if(!inQ[j]){inQ[j]=1;Q.push(j)}}
 for(let x of A.dirty)enqueue(x);A.dirty.clear();A.notify=enqueue;
 for(let at=0;at<Q.length;at++){
  let j=Q[at];inQ[j]=0;let [l,r]=eqs[j];
  if(++work>cap){A.notify=null;return 'cap'}
  if(!nz(A,l)&&!nz(A,r))continue;
  if(r===null){A.notify=null;return 'dead'}
  force(A,l);force(A,r);
  join(A,2*l[0],2*r[0]);join(A,2*l.at(-1)+1,2*r.at(-1)+1)
 }
 A.notify=null;
 return 'live'
}
function verify(A){for(let [l,r] of eqs){let a=nz(A,l),b=nz(A,r);assert(a===b);if(a){assert(find(A,2*l[0])===find(A,2*r[0]));assert(find(A,2*l.at(-1)+1)===find(A,2*r.at(-1)+1))}}}
function sig(A){let out=[];for(let x=1;x<N;x++)if(A.m[x])out.push(x+':'+find(A,2*x)+':'+find(A,2*x+1));return out.join(';')}
const terminalStats={live:[],dead:[],cap:false},goodT=new Set;
for(let x of rowLabels)if(names[x].startsWith('T:')){
 let A=blank();force(A,[x]);let s=chase(A);
 if(s==='cap'){terminalStats.cap=true;break}
 terminalStats[s].push(names[x]);if(s==='live'){verify(A);goodT.add(x)}
}
let status=terminalStats.cap?'UNKNOWN terminal work cap':goodT.size===0?'complete no nonzero terminal':'search',witness=null,queue=[],seen=new Set,expanded=0,dead=0;
function mkWitness(st,x,c,A){
 verify(A);let qs=st.qs,hi=qs.map(q=>Math.min(q,9)),lo=qs.map((q,i)=>q-hi[i]).reverse(),digits=hi.concat(c<0?[]:[c/2],lo),n=BigInt(digits.join('')),rev=n=>BigInt(String(n).split('').reverse().join('')),next=n+rev(n);
 assert(next!==rev(next));return {g:st.g,p:st.p,qs,c,n:String(n),next:String(next),seed:String(n===rev(n)?next:n),model:names.flatMap((name,i)=>i&&units.has(i)?[[name,'I']]:i&&A.m[i]?[[name,find(A,2*i),find(A,2*i+1)]]:[]),terminal:names[x]};
}
if(status==='search'){
 for(let g=0;g<2;g++)for(let p=0;p<2;p++)if([...goodT].some(x=>names[x].startsWith('T:'+g+','+p+',')))queue.push({g,p,s:g,qs:[],last:0,A:blank()});
 for(let at=0;at<queue.length;at++){
  if(queue.length>stateCap){status='UNKNOWN row state cap';break}
  let st=queue[at];expanded++;
  if(st.qs.length)for(let c of terms(st.p,st.s)){
   let x=ids.get(T(st.g,st.p,st.s,c));assert(x!==undefined);if(!goodT.has(x))continue;
   let A=copy(st.A);force(A,[x]);join(A,2*st.last+1,2*x);let s=chase(A);
   if(s==='cap'){status='UNKNOWN row work cap';break}
   if(s==='live'){witness=mkWitness(st,x,c,A);status='positive actual row';break}
   dead++;
  }
  if(status!=='search')break;
  for(let a of edge[st.s]){
   if(!st.qs.length&&a.q===0)continue;
   let x=ids.get(X(st.g,st.p,a,!st.qs.length));if(x===undefined)continue;
   let A=copy(st.A);force(A,[x]);if(st.last)join(A,2*st.last+1,2*x);
   let s=chase(A);if(s==='cap'){status='UNKNOWN row work cap';break}
   if(s==='dead'){dead++;continue}
   let K=[st.g,st.p,a.t,x,sig(A)].join('|');if(seen.has(K))continue;seen.add(K);
   queue.push({g:st.g,p:st.p,s:a.t,qs:st.qs.concat([a.q]),last:x,A});
  }
  if(status!=='search')break;
 }
 if(status==='search')status='complete no nonzero row';
}
console.log(JSON.stringify({status,vars:N-1,relations:eqs.length,units:units.size,terminalStats,attempts,work,expanded,queued:queue.length,dead,witness}));
