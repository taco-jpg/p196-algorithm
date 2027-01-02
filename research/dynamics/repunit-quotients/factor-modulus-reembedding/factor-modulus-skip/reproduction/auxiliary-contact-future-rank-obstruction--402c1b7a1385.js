
const pow=n=>10n**BigInt(n),R=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,'0').split('').reverse().join('')),Phi=x=>pow(x.toString().length)+x-R(x),F=x=>x+R(x);
'use strict';
const assert=require('node:assert/strict');
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q.map(x=>x-9);
const d0=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join(''));
assert.equal(d0.toString().length,110);
const aux=[d0];for(let i=0;i<12;i++)aux.push(Phi(aux[i]));
let r=aux[12].toString();assert.equal(r.length,113);for(let i=0;i<q.length;i++)assert.equal(9+ +r[i]- +r[r.length-1-i],q[i]);for(let i=q.length;i<(r.length>>1);i++)assert.equal(+r[i],+r[r.length-1-i]);

const p=117,Q=pow(p),M=aux[11]+1n,T=M*(Q-1n),td=[...String(T)].map(Number),w=td.length,m=w/2,jj=d0.toString().length;
const dsall=ds.concat(ds.slice().reverse().map(x=>-x));
const req=i=>i<jj?9+dsall[i]:18;
function enc(cl,ch,kl,kh,ml,mh,h1,h2,l1,l2){return (((((cl*2+ch)*2+kl)*2+kh)*2+ml)*2+mh)*10000+h1*1000+h2*100+l1*10+l2}
function dec(s){const l2=s%10;s=s/10|0;const l1=s%10;s=s/10|0;const h2=s%10;s=s/10|0;const h1=s%10;s=s/10|0;const mh=s&1;s>>=1;const ml=s&1;s>>=1;const kh=s&1;s>>=1;const kl=s&1;s>>=1;const ch=s&1;return[s>>1,ch,kl,kh,ml,mh,h1,h2,l1,l2]}
function okPair(i,a,b){return a>=0&&a<=9&&b>=0&&b<=9&&a+b===req(i)&&(i!==0||a>0)&&(i<jj||a===9&&b===9)}

const ENC=(s,l,h)=>s*4+l*2+h;
const DEC=s=>[s>>2,(s>>1)&1,s&1];
function options(i,a,b,c,d,merge=false){
 let z=[];
 for(let cn=0;cn<2;cn++)for(let cm=0;cm<2;cm++){
  if(merge&&cn!==cm)continue;
  const u=a+cn-10*c,v=b+d-10*cm;
  if(okPair(i,u,v))z.push([cn,cm]);
 }
 return z;
}
assert.equal(w,230);assert.equal(jj,110);
function run(zeroCarry){let cur=new Set([0]),counts=[1],last=[];
for(let i=0;i<m;i++){
 const j=w-1-i,nxt=new Set(),ee=[];
 for(const key of cur){
  const [s,pl,pr]=DEC(key);
  const [cl,ch,kl,kh,ml,mh,h1,h2,l1,l2]=dec(s);
  for(let cn=0;cn<2;cn++)for(let cm=0;cm<2;cm++){
   if(i===m-1&&cn!==cm)continue;
   const vl=td[i]+10*cl-cn,vr=td[j]+10*cm-ch;
   if(vl<0||vl>18||vr<0||vr>18)continue;
   const al=Math.max(0,vl-9,i===0?1:0),ah=Math.min(9,vl);
   const bl=Math.max(0,vr-9),bh=Math.min(9,vr);
   for(let x=al+vr-bh;x<=ah+vr-bl;x++){
    const y=vl+vr-x;
    const ai=Math.max(al,x-vr+bl),aj=ai+vr-x;
    if(ai>ah||aj<bl||aj>bh)continue;
    const bi=vl-ai,bj=vr-aj;
    const rightH=y+kh,rightL=x+mh;
    const knR=rightH>=10?1:0,mnR=rightL>=10?1:0,Hright=rightH%10,Lright=rightL%10;
    if(i<2&&Hright!==0)continue;
    for(let knL=0;knL<2;knL++){
     const Hleft=x+knL-10*kl;if(Hleft<0||Hleft>9||i===0&&Hleft===0)continue;
     if(i===m-1&&knL!==knR)continue;
     for(let mnL=0;mnL<2;mnL++){
      const Lleft=y+mnL-10*ml;if(Lleft<0||Lleft>9||i<2&&Lleft!==0)continue;
      if(i===m-1&&mnL!==mnR)continue;
      let opts=i>=2?options(i-2,h2+Lleft,Hright+l2,pl,pr):[[pl,pr]];
      for(const [pn,pm] of opts){
       if(zeroCarry&&(pn||pm))continue;
       const final=i===m-1?options(m-2,h1+Lright,Hleft+l1,pn,pm,true):[[-1,-1]];
       for(const [fl,fr] of final){
        if(zeroCarry&&(fl>0||fr>0))continue;
        const ns=ENC(enc(cn,cm,knL,knR,mnL,mnR,Hleft,h1,Lright,l1),pn,pm);
        nxt.add(ns);ee.push([key,ns,pn,pm,fl,fr,ai,aj,bi,bj]);
       }
      }
     }
    }
   }
  }
 }

 last=ee;cur=nxt;counts.push(cur.size);
 if(!cur.size)break;
}
return {counts,last};
}
const zero=run(true),any=run(false);
assert.equal(zero.counts.length,63);assert.equal(zero.counts.at(-1),0);
assert.equal(any.counts.length,116);assert.equal(any.last.length,3);
assert(any.last.every(e=>e.slice(2,6).every(c=>c===0)));
console.log(JSON.stringify({width:w,targetCapWidth:w-2,rank:118,zeroCarryDeadPair:61,zeroCarryMax:Math.max(...zero.counts),unrestrictedMax:Math.max(...any.counts),unrestrictedFinalEdges:any.last.length,finalCuts113and114:any.last.map(e=>e.slice(2,6)),zeroCounts:zero.counts,anyCounts:any.counts}));
