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

const {edges,w,p,final}=load("Gcontact");let live=new Set(final),trim=Array(edges.length);for(let i=edges.length-1;i>=0;i--){trim[i]=edges[i].filter(e=>live.has(e[1]));live=new Set(trim[i].map(e=>e[0]))}
let start=new Set(trim[1].map(e=>e[1])),end=new Set(trim[113].map(e=>e[0])),cur=new Set;for(const a of start)for(const b of end)cur.add(a+","+b);
let counts=[cur.size],hist=[cur];
for(let j=0;j<55&&cur.size;j++){
 const li=j+2,ri=112-j,ls=new Map,rs=new Map;for(const e of trim[li]){if(!ls.has(e[0]))ls.set(e[0],[]);ls.get(e[0]).push(e)}for(const e of trim[ri]){if(!rs.has(e[1]))rs.set(e[1],[]);rs.get(e[1]).push(e)}
 const nxt=new Set;for(const k of cur){const [a,b]=k.split(',').map(Number);for(const x of ls.get(a)||[])for(const y of rs.get(b)||[])if(x[2]+y[3]===9&&x[3]+y[2]===9)nxt.add(x[1]+","+y[0])}
 cur=nxt;counts.push(cur.size);hist.push(cur);
}
let matches=trim[57].filter(e=>cur.has(e[0]+','+e[1])&&e[2]+e[3]===9);


console.log({localFinal:final.length,localMax:Math.max(...load("Gcontact").counts),pairedCounts:counts,matches:matches.length});
assert.equal(matches.length,14);assert.equal(final.length,37);assert.equal(Math.max(...load("Gcontact").counts),4176);const path=Array(edges.length),mid=matches[0];path[57]=mid;let a=mid[0],b=mid[1];
for(let j=54;j>=0;j--){
 const li=j+2,ri=112-j;let pair=null;
 for(const x of trim[li])if(x[1]===a){for(const y of trim[ri])if(y[0]===b&&x[2]+y[3]===9&&x[3]+y[2]===9&&hist[j].has(x[0]+","+y[1])){pair=[x,y];break}if(pair)break}
 assert(pair);const [x,y]=pair;path[li]=x;path[ri]=y;a=x[0];b=y[1];
}
for(let i=1;i>=0;i--)path[i]=trim[i].find(e=>e[1]===path[i+1][0]);
for(let i=113;i<path.length;i++)path[i]=trim[i].find(e=>e[0]===path[i-1][1]);
const ad=Array(w),ld=Array(w);for(let i=0;i<path.length;i++){const e=path[i],j=w-1-i;ad[i]=e[4];ad[j]=e[5];ld[i]=e[6];ld[j]=e[7];}
const pow=n=>10n**BigInt(n),Q=pow(p),Rpad=(x,k)=>BigInt([...String(x).padStart(k,"0")].reverse().join("")),A=BigInt(ad.join("")),L=BigInt(ld.join("")),H=A+Rpad(L,w),J=L+Rpad(A,w),At=H/100n,Lt=J,Qt=10n*Q,Tt=At+Lt,Dnew=Tt/(Qt-1n)-1n,N=A*Q*Q+L,Nt=At*Qt*Qt+Lt;
const {sk,td}=load("Gcontact");assert.equal(A+L,BigInt(td.join("")));assert.equal(Tt,(Dnew+1n)*(Qt-1n));assert.equal(H%100n,0n);assert.equal(String(Nt).length,String(N).length+1);assert.equal(N+Rpad(N,String(N).length),Nt);assert(N!==Rpad(N,String(N).length)&&Nt!==Rpad(Nt,String(Nt).length));assert.equal(String(Dnew).length,111);for(let i=0;i<55;i++)assert.equal(+String(Dnew)[i]- +String(Dnew).at(-1-i),sk[i]);
const data={A:String(A),L:String(L),Dnew:String(Dnew),N:String(N),Nt:String(Nt),width:String(N).length,nextwidth:String(Nt).length};
console.log(data);store("G12witness",data);


}
