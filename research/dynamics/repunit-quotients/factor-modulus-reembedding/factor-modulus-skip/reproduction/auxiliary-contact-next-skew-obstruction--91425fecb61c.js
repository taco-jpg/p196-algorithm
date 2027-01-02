'use strict';
const assert=require('node:assert/strict');
const mem=new Map,store=(k,v)=>mem.set(k,v),load=k=>mem.get(k);
{

const pow=n=>10n**BigInt(n),R=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,'0').split('').reverse().join('')),Phi=x=>pow(x.toString().length)+x-R(x),F=x=>x+R(x);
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
let cur=new Set([0]),layers=[cur],edges=[];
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
       const final=i===m-1?options(m-2,h1+Lright,Hleft+l1,pn,pm,true):[[-1,-1]];
       for(const [fl,fr] of final){
        const ns=ENC(enc(cn,cm,knL,knR,mnL,mnR,Hleft,h1,Lright,l1),pn,pm);
        nxt.add(ns);ee.push([key,ns,pn,pm,fl,fr,ai,aj,bi,bj]);
       }
      }
     }
    }
   }
  }
 }
 edges.push(ee);layers.push(nxt);cur=nxt;

 if(!cur.size)break;
}
store("futureGraph",{edges,layers:layers.map(x=>[...x])});

}
{

const {edges,layers}=load("futureGraph");
const pow=n=>10n**BigInt(n),R=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,'0').split('').reverse().join('')),Phi=x=>pow(x.toString().length)+x-R(x);
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q.map(x=>x-9);
const d0=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join(''));
function dec(s){const l2=s%10;s=s/10|0;const l1=s%10;s=s/10|0;const h2=s%10;s=s/10|0;const h1=s%10;s=s/10|0;const mh=s&1;s>>=1;const ml=s&1;s>>=1;const kh=s&1;s>>=1;const kl=s&1;s>>=1;const ch=s&1;return[s>>1,ch,kl,kh,ml,mh,h1,h2,l1,l2]}

function extEnc(a,b,c,d,pH,pJ,ac,ar){return ((((((a*2+b)*2+c)*2+d)*10+pH)*10+pJ)*2+ac)*2+ar}
function extDec(s){let ar=s&1;s>>=1;let ac=s&1;s>>=1;let pJ=s%10;s=s/10|0;let pH=s%10;s=s/10|0;let d=s&1;s>>=1;let c=s&1;s>>=1;let b=s&1;s>>=1;return[s,b,c,d,pH,pJ,ac,ar]}
const ts=[...String((Phi(d0)+1n)*(pow(118)-1n))].map(Number);
function run(g,ovJ){
 let tw=228+g,t=ts.slice(1-g); if(t.length!==tw)throw Error("w");
 
 function alias(r,ql,qr,ac,ar){
  const o=[];
  if(!g){ // F: the full cap sum has Top1 and D″ first-last=-8, hence last9, T″ last digit0.
  if(r!==0)throw Error("unexpected F survival beyond head");
  for(let a=0;a<=9;a++)for(let an=0;an<2;an++)for(let am=0;am<2;am++){
   const vl=a+10*ac-an,vr=10*am-ar;
   if(vl+vr!==ql+qr||vl<0||vl>18||vr<0||vr>18)continue;
   const low=Math.max(1,ql-9,vl-9,vl-qr),high=Math.min(9,ql,vl,vl-qr+9);
   if(low<=high)o.push([an,am,a,0,low,vl-low,qr-vl+low,ql-low]);
  }return o;
  }
  const d=[...String(Phi(d0))].map(Number),want=r<d.length?9+d[r]-d[d.length-1-r]:18;
  for(let an=0;an<2;an++)for(let am=0;am<2;am++){
   if(ql+qr+an+ar-10*(ac+am)!==want)continue;
   for(let a=(r===0?1:r>=d.length?9:0);a<=9;a++){
    let b=want-a;if(b<0||b>9)continue;
    let vl=a+10*ac-an,vr=b+10*am-ar;
    if(vl+vr!==ql+qr||vl<0||vl>18||vr<0||vr>18)continue;
    let low=Math.max(r===0?1:0,ql-9,vl-9,vl-qr),high=Math.min(9,ql,vl,vl-qr+9);
    if(low<=high)o.push([an,am,a,b,low,vl-low,qr-vl+low,ql-low]);
   }
  }return o
 }
 function advance(ext,r,u,v,U,V,final){
  // A'_r=u,L'_r=v,A'_mirror=U,L'_mirror=V.
  const [kl,kh,ml,mh,pH,pJ,ac,ar]=extDec(ext),x=u+V,y=v+U;
  const hr=y+kh,lr=x+mh,kr=hr>=10?1:0,mr=lr>=10?1:0,Hr=hr%10,Lr=lr%10;
  let out=[];
  for(let kn=0;kn<2;kn++){
   let Hl=x+kn-10*kl;if(Hl<0||Hl>9||final&&kn!==kr)continue;
   for(let mn=0;mn<2;mn++){
    let Ll=y+mn-10*ml;if(Ll<0||Ll>9||final&&mn!==mr)continue;
    let ql=(g?pH:Hl)+Lr,qr=Hr+(g?pJ:Ll);
    for(let [an,am,at,bt,al,ll,ah,lh] of alias(r,ql,qr,ac,ar)){
     if(final){if(g){if(Hl+Ll+an!==t[r+1]+10*am)continue}else if(an!==am)continue}
     out.push([extEnc(kn,kr,mn,mr,Hl,Ll,an,am),at,bt,al,ll,ah,lh,Hl,Ll]);
    }
   }
  }
  return out;
 }

 const mul=6400;
 let cur=new Map([[0,new Set([extEnc(g,0,ovJ,0,g,ovJ,1-g,0)])]]),counts=[1],joint=[],starts=[extEnc(g,0,ovJ,0,g,ovJ,1-g,0)];
 for(let i=0;i<edges.length;i++){
  const nxt=new Map,ee=[];
  for(const e of edges[i]){
   const prev=cur.get(e[0]);if(!prev)continue;
   const [cl,ch,kl,kh,ml,mh,h1,h2,l1,l2]=dec(e[0]>>2),[Cl,Ch,Kl,Kh,Ml,Mh,Hleft,Hprev,Lright,Lprev]=dec(e[1]>>2);
   const [ai,aj,bi,bj]=e.slice(6),Hright=(aj+bi+kh)%10,Lleft=aj+bi+Ml-10*ml;
   const tl=h2+Lleft+e[2]-10*((e[0]>>1)&1),tr=Hright+l2+(e[0]&1)-10*e[3];
   function add(ext,x,aux,last=null){
    if(!nxt.has(e[1]))nxt.set(e[1],new Set);nxt.get(e[1]).add(x);
    ee.push([e[0]*mul+ext,e[1]*mul+x,tl,tr,aux?.[1]??-1,aux?.[2]??-1,e,aux,last]);
   }
   for(const ext of prev){
    if(i<2)add(ext,ext,null);
    else for(const x of advance(ext,i-2,h2,Lleft,Hright,l2,false)){
     if(i===114){for(const y of advance(x[0],113,h1,Lright,Hleft,l1,true))add(ext,y[0],x,y)}
     else add(ext,x[0],x);
    }
   }
  }
  joint.push(ee);cur=nxt;counts.push([...cur.values()].reduce((n,s)=>n+s.size,0));if(!cur.size)break;
 }
 const ends=new Set;for(const [s,es] of cur)for(const e of es)ends.add(s*mul+e);
 const packets={joint,counts,ends:[...ends],starts};
 store("future_alias_joint",packets);return packets;
}
const f=run(0,0),g1=run(1,1),g0=run(1,0);
assert.deepEqual(f.counts,[1,4,4,0]);assert.deepEqual(g1.counts,[1,4,4,0]);
assert.equal(g0.counts.length,116);assert.equal(g0.ends.length,1);assert.equal(Math.max(...g0.counts),1768);
store("future_branch_counts",{F:f.counts,GJ1:g1.counts,GJ0:g0.counts});

}
{

const {joint,ends}=load("future_alias_joint");let live=new Set(ends),trim=Array(joint.length);
for(let i=joint.length-1;i>=0;i--){trim[i]=joint[i].filter(e=>live.has(e[1]));live=new Set(trim[i].map(e=>e[0]))}
// Forget every suffix/center requirement: prefixes through source pair112 are rank-independent for p>=113.
trim=joint;
let start=new Set(joint[1].map(e=>e[1])),end=new Set(joint[112].map(e=>e[1]));
const key=(a,b,c,d)=>`${a},${b},${c},${d}`,dec=s=>s.split(',').map(Number);
let cur=new Set;for(const a of start)for(const b of end)cur.add(key(a,b,-1,-1));
let counts=[cur.size];
for(let j=0;j<55&&cur.size;j++){
 const li=j+2,ri=112-j,ls=new Map,rs=new Map;
 for(const e of trim[li]){if(!ls.has(e[0]))ls.set(e[0],[]);ls.get(e[0]).push(e)}
 for(const e of trim[ri]){if(!rs.has(e[1]))rs.set(e[1],[]);rs.get(e[1]).push(e)}
 const nxt=new Set;
 for(const k of cur){let [a,b,c,d]=dec(k);for(const x of ls.get(a)||[])for(const y of rs.get(b)||[]){
  if(x[4]+y[5]!==9||x[5]+y[4]!==9)continue;
  if(j>0&&(c+y[3]!==9||d+y[2]!==9))continue;
  nxt.add(key(x[1],y[0],x[2],x[3]));
 }}
 cur=nxt;counts.push(cur.size);
}
assert.deepEqual(counts,[1536,720,848,416,160,112,16,32,0]);
console.log(JSON.stringify({branches:load("future_branch_counts"),crossLinkCounts:counts,final:0}));

}
