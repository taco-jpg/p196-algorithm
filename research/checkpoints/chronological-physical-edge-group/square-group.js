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
// Free and cyclic reduction plus deterministic canonical relation rotation.
function reduce(w,cyclic=true){let a=[];for(let x of w){if(a.at(-1)===-x)a.pop();else a.push(x)}if(cyclic){while(a.length>1&&a[0]===-a.at(-1)){a.shift();a.pop()}}return a}
function canonical(w){w=reduce(w);if(!w.length)return '';let best=null;for(let x of [w,w.slice().reverse().map(a=>-a)])for(let j=0;j<x.length;j++){let k=x.slice(j).concat(x.slice(0,j)).join(',');if(best===null||k<best)best=k}return best}
let rels=new Map;for(let w of R){let k=canonical(w);if(k&&!rels.has(k))rels.set(k,k.split(',').map(Number))}
const initial={vars:names.length-1,relations:rels.size,rows:rowLabels.size,rawRelations:R.length,stats};
let defs=new Map,steps=0,work=0,status='complete',maxLen=0;
while(true){
 let occ=new Map;for(let [k,w] of rels)for(let x of new Set(w.map(Math.abs))){let a=occ.get(x)||[];a.push(k);occ.set(x,a)}
 let best=null;
 for(let [k,w] of rels){let counts=new Map;for(let x of w)counts.set(Math.abs(x),(counts.get(Math.abs(x))||0)+1);
  for(let i=0;i<w.length;i++){let x=Math.abs(w[i]);if(counts.get(x)!==1)continue;
   let cost=(w.length-2)*occ.get(x).length,rank=[Math.max(0,cost),w.length,occ.get(x).length,x];
   if(!best||rank.some((v,j)=>v<best.rank[j]&&rank.slice(0,j).every((z,h)=>z===best.rank[h])))best={k,w,i,x,rank}
  }
 }
 if(!best)break;
 let {k,w,i,x}=best,rest=w.slice(i+1).concat(w.slice(0,i)),rep=w[i]>0?rest.slice().reverse().map(v=>-v):rest;
 rep=reduce(rep,false);defs.set(x,rep);rels.delete(k);
 for(let kk of occ.get(x)){
  let a=rels.get(kk);if(!a)continue;rels.delete(kk);let out=[];
  for(let v of a)if(Math.abs(v)!==x)out.push(v);else out.push(...(v>0?rep:rep.slice().reverse().map(z=>-z)));
  work+=out.length;if(out.length>30000||work>15000000){status='UNKNOWN reduction cap';break}
  let nk=canonical(out);if(nk)rels.set(nk,nk.split(',').map(Number));maxLen=Math.max(maxLen,out.length);
 }
 steps++;if(status!=='complete')break;
}
let remaining=names.map((n,i)=>i).filter(i=>i&&!defs.has(i));

// The remaining group is free if no relations remain. Decide whether any
// genuine complete row has a nonidentity word, using actual row graph.
let rowResult={status:'not free or incomplete'};
if(status==='complete'&&rels.size===0){
 let memo=new Map;function exp(v){let x=Math.abs(v),a=memo.get(x);if(!a){a=defs.has(x)?reduce(defs.get(x).flatMap(exp),false):[x];memo.set(x,a)}return v>0?a:a.slice().reverse().map(z=>-z)}
 const xword=(g,p,a,f)=>{let k=X(g,p,a,f);assert(ids.has(k));return exp(ids.get(k))};
 const tword=(g,p,s,c)=>{let k=T(g,p,s,c);assert(ids.has(k));return exp(ids.get(k))};
 const equal=(a,b)=>a.length===b.length&&a.every((v,j)=>v===b[j]);
 let totals={states:0,edges:0,terminals:0},witness=null;
 for(let g=0;g<2;g++)for(let p=0;p<2;p++){
  let states=[],K=new Map,E=[],Ends=[],key=(s,f)=>s+','+(f?1:0);
  function get(s,f){let k=key(s,f);if(!K.has(k)){K.set(k,states.length);states.push({s,f})}return K.get(k)}
  let st=get(g,true);
  for(let i=0;i<states.length;i++){
   let {s,f}=states[i];
   for(let a of edge[s])if(!f||a.q!==0)E.push({i,j:get(a.t,false),a});
   if(!f)for(let c of terms(p,s))Ends.push({i,c})
  }
  let suffix=new Map;for(let t of Ends)if(!suffix.has(t.i))suffix.set(t.i,{es:[],c:t.c});
  let change=true;while(change){change=false;for(let a of E)if(suffix.has(a.j)&&!suffix.has(a.i)){let z=suffix.get(a.j);suffix.set(a.i,{es:[a,...z.es],c:z.c});change=true}}
  if(!suffix.has(st))continue;
  totals.states+=suffix.size;totals.edges+=E.filter(a=>suffix.has(a.i)&&suffix.has(a.j)).length;totals.terminals+=Ends.length;
  const append=(w,a)=>reduce(w.concat(xword(g,p,a.a,states[a.i].f)),false);
  function checkComplete(path,i,suf){
   let es=path.es.concat(suf.es),w=suf.es.reduce(append,path.w),j=suf.es.length?suf.es.at(-1).j:i;
   w=reduce(w.concat(tword(g,p,states[j].s,suf.c)),false);
   if(w.length&&!witness){
    let qs=es.map(a=>a.a.q),hi=qs.map(q=>Math.min(9,q)),lo=qs.map((q,i)=>q-hi[i]).reverse(),digits=hi.concat(suf.c<0?[]:[suf.c/2],lo),n=BigInt(digits.join('')),rev=n=>BigInt(String(n).split('').reverse().join('')),next=n+rev(n);
    witness={g,p,qs,c:suf.c,n:String(n),next:String(next),seed:String(n===rev(n)?next:n),word:w.map(v=>(v<0?'-':'')+names[Math.abs(v)])};
    assert(next!==rev(next));
   }
   return w.length===0;
  }
  let P=new Map([[st,{es:[],w:[]}]]),Q=[st];
  for(let i=0;i<Q.length;i++){
   let k=Q[i],v=P.get(k);
   for(let a of E)if(a.i===k&&suffix.has(a.j)){let next={es:v.es.concat([a]),w:append(v.w,a)};
    if(!P.has(a.j)){P.set(a.j,next);Q.push(a.j)}
    else if(!equal(P.get(a.j).w,next.w)){checkComplete(P.get(a.j),a.j,suffix.get(a.j));checkComplete(next,a.j,suffix.get(a.j));assert(witness!==null)}
   }
  }
  for(let z of Ends)if(P.has(z.i))checkComplete(P.get(z.i),z.i,{es:[],c:z.c});
 }
 rowResult={status:witness?'nonidentity actual row':'all genuine complete rows identity',...totals,witness}
}
console.log(JSON.stringify({initial,status,steps,work,maxLen,remaining:remaining.length,relations:rels.size,remainingNames:remaining.map(i=>names[i]).slice(0,60),relationSamples:[...rels.values()].slice(0,30).map(w=>w.map(v=>(v<0?'-':'')+names[Math.abs(v)])),rowResult}));
