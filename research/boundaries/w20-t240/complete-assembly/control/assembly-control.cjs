'use strict';
const fs=require('fs'),assert=require('assert'),crypto=require('crypto');
const path=require('path'),root=__dirname;
const fixture=JSON.parse(fs.readFileSync(path.join(root,'fixture.json'),'utf8'));
const rev=a=>a.slice().reverse(), cat=(...as)=>as.flat(), repeat=(a,n)=>Array.from({length:n},()=>a).flat();
function norm(a,c){const out=[];for(const x of a){const y=x+c;out.push(y%10);c=Math.floor(y/10);}return{d:out,c};}
const pairs=a=>a.map((x,i)=>x+a[a.length-1-i]);
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const cut=t=>Math.floor((t+3)/4),clock=t=>t%2===0?1:0,advance=t=>t%4===0?1:0;
const scalar=t=>fixture.scalar[t%6],stock=t=>fixture.stock[t%4];
const row=t=>fixture.bands[t%8],head=t=>fixture.heads[t%8];
const sc=t=>scalar(t)>=10?1:0,sd=t=>(scalar(t)+sc(t))%10;
function ports(t){const r=row(t),j=cut(t)%20;
 const lc=norm(cat(r,r),0).c,hc=norm(cat(rev(r),rev(r)),0).c;
 return{L:norm(r.slice(0,j),lc).c,H:norm(rev(r.slice(j)),hc).c,
 p:(r[(j+19)%20]+norm(rev(r.slice(((j+19)+1)%20)),hc).c)%10};
}
function edge(t,Q){
 const w=Q.length,nt=(t+1)%240,P=ports(t),u=norm(Q,P.L),h=norm(rev(Q),sc(t)),v=rev(h.d);
 if(!w||Q.some(x=>x<0||x>18)||u.c!==sc(t)||h.c!==P.H)return null;
 const r=Q.map((_,j)=>u.d[j]+(clock(t)?j?v[j-1]:P.p:v[j]));
 r.push(sd(t)+(clock(t)?v[w-1]:sd(t)));
 let dst;
 if(advance(t)){if(r[0]!==row(nt)[cut(t)%20])return null;dst=r.slice(1);}
 else {if(r[w]!==scalar(nt))return null;dst=r.slice(0,w);}
 if(dst.length!==w||dst.some(x=>x<0||x>18))return null;
 return{dst,raw:r,ports:P,low:u,high:h};
}
function small(t,Q){const a=row(t).slice(0,cut(t)%20);return cat(a,Q,Array(stock(t)).fill(scalar(t)),rev(Q),rev(a));}
function coreNext(t,C){
 const l=norm(head(t),0).c, low=norm(row(t),l).d, cn=norm(C,l);
 const high=norm(rev(row(t)),cn.c).d;
 const capHigh=norm(rev(head(t)),norm(rev(row(t)),0).c);
 const marker=capHigh.c===0?[]:[capHigh.d[0]];
 return pairs(cat(low,cn.d,high,marker));
}
function ordinaryWordStep(P){
 let n=0n;for(let i=P.length-1;i>=0;i--)n=10n*n+BigInt(P[i]);
 const ds=n.toString().split('').reverse().map(Number);
 return pairs(ds);
}
function template(t,q,C){return cat(head(t),repeat(row(t),q),C,repeat(rev(row(t)),q),rev(head(t)));}
function expectedCore(t,dst){
 const nt=(t+1)%240,wrap=cut(t)%20+advance(t)>=20?1:0;
 return cat(repeat(row(nt),1+wrap),small(nt,dst),repeat(rev(row(nt)),1+wrap));
}
let seed=494839;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
const samples=[],missing=[],attempts=[],faults=[];
for(const w of [4,23])for(let t=0;t<240;t++){
 let good=0,tries=0;
 for(;tries<20000 && good<4;tries++){
  const Q=Array.from({length:w},()=>rand(19)),e=edge(t,Q);if(!e)continue;
  const C=small(t,Q),want=expectedCore(t,e.dst),actual=coreNext(t,C);
  const nt=(t+1)%240,wrap=cut(t)%20+advance(t)>=20?1:0;
  const actualWord=ordinaryWordStep(template(t,1,C)),wantWord=template(nt,1+wrap,small(nt,e.dst));
  const record={t,width:w,source:Q,target:e.dst,stock:stock(t),nextStock:stock(nt),wrap};
  if(!same(actual,want)||!same(actualWord,wantWord)){
   faults.push({...record,kind:!same(actual,want)?'core':'ordinary-word',actual,want});break;
  }
  samples.push(record);good++;
 }
 attempts.push({t,width:w,trials:tries,accepted:good});
 if(good<4)missing.push({t,width:w,accepted:good});
 if(faults.length)break;
}
const hash=s=>crypto.createHash('sha256').update(s).digest('hex');
const result={status:!faults.length&&!missing.length?'PASS':'FAIL',kind:'single-edge-computational-control-only',source:fixture.source_commit,
 sampling:'Four deterministic accepted local edges at each of240 phases at widths4 and23; no temporal-cycle search',
 samples:samples.length,phases:240,widths:[4,23],tested_exact_nextCore:true,tested_independent_decimal_wordStep:true,
 missing,faults,attempts,totalTrials:attempts.reduce((s,x)=>s+x.trials,0),
 stock:fixture.stock,tileGainAt240:3,coreTilesAt240:243,
 no_cap_witness:true,no_Lean_status_claim:true,no_search_frontier_changed:true,
 files:{'fixture.json':hash(fs.readFileSync(path.join(root,'fixture.json'))),'assembly-control.cjs':hash(fs.readFileSync(__filename))}};
fs.writeFileSync(path.join(root,'samples.json'),JSON.stringify(samples)+'\n');
fs.writeFileSync(path.join(root,'receipt.json'),JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({status:result.status,samples:result.samples,totalTrials:result.totalTrials,missing,faults:faults.slice(0,1)}));

