'use strict';
const assert=require('node:assert/strict');const mem=new Map,store=(k,v)=>mem.set(k,v),load=k=>mem.get(k);
{

const pow=n=>10n**BigInt(n),R=x=>BigInt([...String(x)].reverse().join('')),Phi=x=>pow(String(x).length)+x-R(x);
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q.map(x=>x-9);
let D=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join(''));for(let t=0;t<12;t++)D=Phi(D);const phi=Phi(D),sk=[...String(phi)].slice(0,55).map((d,i)=>+d- +String(phi).at(-1-i));
const p=117,Q=pow(p),T=(D+1n)*(Q-1n),td=[...String(T)].map(Number),w=td.length,m=w/2,jj=111;
const dsall=sk.concat([0],sk.slice().reverse().map(x=>-x)),req=i=>i<jj?9+dsall[i]:18;
const enc=(b,h1,h2,h3,l1,l2,j1)=>b*1000000+h1*100000+h2*10000+h3*1000+l1*100+l2*10+j1;
function dec(s){const j1=s%10;s=s/10|0;const l2=s%10;s=s/10|0;const l1=s%10;s=s/10|0;const h3=s%10;s=s/10|0;const h2=s%10;s=s/10|0;const h1=s%10;s=s/10|0;return [s,h1,h2,h3,l1,l2,j1]}
const bits=(...xs)=>xs.reduce((n,x)=>n*2+x,0),db=s=>Array.from({length:8},(_,i)=>(s>>(7-i))&1);
function opts(i,a,b,c,d){let z=[];for(let cn=0;cn<2;cn++)for(let cm=0;cm<2;cm++){let u=a+cn-10*c,v=b+d-10*cm;if(u>=0&&u<=9&&v>=0&&v<=9&&u+v===req(i)&&(i!==0||u>0)&&(i<jj||u===9&&v===9))z.push([cn,cm,u,v])}return z}
let cur=new Set([enc(bits(0,0,1,0,0,0,0,0),1,1,1,0,0,0)]),counts=[1],edges=[];
for(let i=0;i<m;i++){
 const j=w-1-i,nxt=new Set,ee=[];
 for(const key of cur){
  const [bs,H1,H2,H3,L1,L2,J1]=dec(key),[cl,ch,kl,kh,ml,mh,pl,pr]=db(bs);
  for(let cn=0;cn<2;cn++)for(let cm=0;cm<2;cm++){
   if(i===m-1&&cn!==cm)continue;
   const vl=td[i]+10*cl-cn,vr=td[j]+10*cm-ch;
   if(vl<0||vl>18||vr<0||vr>18)continue;
   const al=Math.max(0,vl-9,i===0?1:0),ah=Math.min(9,vl),bl=Math.max(0,vr-9),bh=Math.min(9,vr);
   for(let x=al+vr-bh;x<=ah+vr-bl;x++){
    const y=vl+vr-x,ai=Math.max(al,x-vr+bl),aj=ai+vr-x;if(ai>ah||aj<bl||aj>bh)continue;
    const bi=vl-ai,bj=vr-aj,hr=y+kh,lr=x+mh,kr=hr>=10?1:0,mr=lr>=10?1:0,Hr=hr%10,Lr=lr%10;
    if(i<2&&Hr!==0)continue;
    for(let kn=0;kn<2;kn++){
     let Hl=x+kn-10*kl;if(Hl<0||Hl>9||i===m-1&&kn!==kr)continue;
     for(let mn=0;mn<2;mn++){
      let Ll=y+mn-10*ml;if(Ll<0||Ll>9||i===0&&Ll!==0||i===m-1&&mn!==mr)continue;
      const os=i>=2?opts(i-2,H3+J1,Hr+L2,pl,pr):[[pl,pr,-1,-1]];
      for(let [pn,pm,u,v] of os){
       let fs=i===m-1?opts(m-2,H2+Ll,Hl+L1,pn,pm):[[-1,-1,-1,-1]];
       for(const [fn,fm,fu,fv] of fs){
        if(i===m-1&&H1+Lr+fn!==9+10*fm)continue;
        const ns=enc(bits(cn,cm,kn,kr,mn,mr,pn,pm),Hl,H1,H2,Lr,L1,Ll);
        nxt.add(ns);ee.push([key,ns,u,v,ai,aj,bi,bj,fu,fv]);
       }
      }
     }
    }
   }
  }
 }
 cur=nxt;counts.push(cur.size);edges.push(ee);if(!cur.size||cur.size>100000)break;
}
store("Gcontact",{edges,w,p,sk,td,counts,final:[...cur]});assert.equal(w,230);

}
{


const {edges,w,p,final}=load("Gcontact");
const Dn=BigInt("114658307741118709659495066951658030980197667390414299989999668510533330792085924383934940504309217895229713359"),Phi=x=>10n**BigInt(String(x).length)+x-BigInt([...String(x)].reverse().join('')),D2=String(Phi(Dn)),sk2=Array.from({length:111},(_,i)=>+D2[i]- +D2[110-i]);assert.equal(D2.length,111);
function dec(s){const j1=s%10;s=s/10|0;const l2=s%10;s=s/10|0;const l1=s%10;s=s/10|0;const h3=s%10;s=s/10|0;const h2=s%10;s=s/10|0;const h1=s%10;s=s/10|0;return [s,h1,h2,h3,l1,l2,j1]}
const eb=(...xs)=>xs.reduce((n,x)=>n*2+x,0),ed=s=>Array.from({length:6},(_,i)=>(s>>(5-i))&1);
function alias(r,ql,qr,ac,ar){
 const want=r<111?9+sk2[r]:18,o=[];
 for(let an=0;an<2;an++)for(let am=0;am<2;am++){
  if(ql+qr+an+ar-10*(ac+am)!==want)continue;
  for(let a=r===0?1:r>=111?9:0;a<=9;a++){
   let b=want-a;if(b<0||b>9)continue;
   let vl=a+10*ac-an,vr=b+10*am-ar;if(vl<0||vl>18||vr<0||vr>18)continue;
   let lo=Math.max(r===0?1:0,ql-9,vl-9,vl-qr),hi=Math.min(9,ql,vl,vl-qr+9);
   if(lo<=hi)o.push([an,am,a,b,lo,vl-lo,qr-vl+lo,ql-lo]);
  }
 }return o;
}
function advance(ext,r,u,v,U,V,center){
 const [kl,kh,ml,mh,ac,ar]=ed(ext),x=u+V,y=v+U,hr=y+kh,lr=x+mh,kr=hr>=10?1:0,mr=lr>=10?1:0,Hr=hr%10,Lr=lr%10;
 let out=[];for(let kn=0;kn<2;kn++){let Hl=x+kn-10*kl;if(Hl<0||Hl>9)continue;for(let mn=0;mn<2;mn++){let Ll=y+mn-10*ml;if(Ll<0||Ll>9)continue;
  for(const [an,am,a,b,al,ll,ah,lh] of alias(r,Hl+Lr,Hr+Ll,ac,ar)){
   if(center!==null){const z=center,Hmid=z+kr-10*kn,Lmid=z+mr-10*mn;if(Hmid<0||Hmid>9||Lmid<0||Lmid>9||Hmid+Lmid+am!==9+10*an)continue;}
   out.push([eb(kn,kr,mn,mr,an,am),a,b,al,ll,ah,lh]);
  }
 }}return out;
}
let cur=new Map([[edges[0][0][0],new Set([0])]]),counts=[1],joint=[];
for(let i=0;i<edges.length;i++){
 const nxt=new Map,ee=[];
 for(const e of edges[i]){
  const prev=cur.get(e[0]);if(!prev)continue;
  const [bs,H1,H2,H3,L1,L2,J1]=dec(e[0]),[ns,Hl,_,__,Lr,___,Ll]=dec(e[1]),kh=(bs>>4)&1,hr=(e[5]+e[6]+kh)%10;
  function add(ext,y,lab,last){
   if(!nxt.has(e[1]))nxt.set(e[1],new Set);nxt.get(e[1]).add(y);
   ee.push([e[0]*64+ext,e[1]*64+y,e[2],e[3],lab?.[1]??-1,lab?.[2]??-1,e,lab,last]);
  }
  for(const ext of prev){
   if(i<2)add(ext,ext,null,null);
   else for(const z of advance(ext,i-2,H3,J1,hr,L2,null)){
    if(i===edges.length-1){for(const y of advance(z[0],113,H2,Ll,Hl,L1,H1+Lr))add(ext,y[0],z,y)}
    else add(ext,z[0],z,null);
   }
  }
 }
 cur=nxt;joint.push(ee);counts.push([...cur.values()].reduce((n,s)=>n+s.size,0));if(!cur.size||counts.at(-1)>100000)break;
}
const ends=[];for(const [s,es] of cur)for(const a of es)ends.push(s*64+a);
assert.equal(counts.length,77);assert.equal(counts.at(-1),0);assert.equal(Math.max(...counts),2496);store("Gnext",{counts,joint,ends});console.log({counts,final:counts.length===116?ends.length:0,capped:counts.at(-1)>100000});
}
