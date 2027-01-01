import fs from "node:fs";
import crypto from "node:crypto";
const source = fs.readFileSync(process.argv[2], "utf8");
const bytes = Buffer.from(source);
const blob = crypto.createHash("sha1").update(`blob ${bytes.length}\0`).update(bytes).digest("hex");
if (blob !== "9cca2efbb94612e9b05d5249522a943a6d75a254") throw Error("wrong frozen source: "+blob);
function run(source) {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const q=[...source.matchAll(/⟨"([^"]+)",(some (\d+)|none),"[^"]*",([01])⟩/g)][13][1],A=q.slice(0,53),W=q.slice(57,110),R=q.slice(117,170),C=q.slice(172,225);
  const rev=s=>[...s].reverse().join("");
  assert(R===rev(W)&&C===rev(A),"reflections");
  const ring=(m,n)=>[...A+"9".repeat(n)+W+"B".repeat(m)+R+"9".repeat(n)+C+"0".repeat(m)].map(c=>c.charCodeAt(0)-48);
  function cyclic(p){const L=p.length,j=p.findIndex(x=>x!==9);if(j<0)return null;let u=[],cin=[],c=p[j]>9?1:0;for(let k=1;k<=L;k++){let i=(j+k)%L,z=p[i]+c;cin[i]=c;u[i]=z%10;c=z>=10?1:0}return {u,cin}}
  function compatible(m,n,max=5000){let p=ring(m,n),L=p.length,a=L-m-1,gc=0,seen=new Map();for(let t=0;t<max;t++){
    assert(p.every((x,i)=>x===p[(a-i+L)%L]),"ring reflection");
    const c=cyclic(p);if(!c)return {m,n,t,fail:"all9",gc};
    let {u,cin}=c,g=cin[(a+1)%L];
    if(cin[0]!==0)return {m,n,t,fail:"incoming",gc,q0:p[0],a};
    if(g&&u[(a+1)%L]!==1)return {m,n,t,fail:"extra",gc};
    const key=a+":"+p.join(",");if(seen.has(key))return {m,n,t,cycle:true,gc};seen.set(key,t);
    a=(a+g)%L;gc+=g;p=u.map((x,i)=>x+u[(a-i+L)%L]);
  }return {m,n,t:max,timeout:true,gc}}
  function actual(raw,center){let f=raw.concat(center===null?[]:[center],raw.slice().reverse()),d=[],carry=0;for(let i=0;i<f.length;i++){let z=f[i]+carry;d.push(z%10);carry=z>=10?1:0}if(carry)d.push(1);let H=d.length>>1;return {g:carry,raw:d.slice(0,H).map((x,i)=>x+d[d.length-1-i]),c:d.length%2?2*d[H]:null,pal:d.every((x,i)=>x===d[d.length-1-i])}}
  function defect(m,n,r,max){let p=ring(m,n),L=p.length,M=(r+1)*L-(m+1)/2,a=L-m-1,raw=Array.from({length:M},(_,i)=>p[i%L]),center=0,seen=new Map(),maxD=0,minGap=M,gc=0,first=null,breakAt=null,oddAll=true,points=[];
    assert(p[M%L]===0,"true center");
    for(let t=0;t<=max;t++){let D=0;for(let i=0;i<raw.length;i++)if(raw[i]!==p[i%L])D=i+1;if(center!==null&&center!==p[raw.length%L])D=raw.length+1;
      if(D>0&&first===null)first={t,D,gc};maxD=Math.max(maxD,D);minGap=Math.min(minGap,raw.length-D);oddAll=oddAll&&raw.some(x=>x%2===1);
      if(t%250===0)points.push([t,D,raw.length,gc]);
      if(raw.length-D<2*L){breakAt={t,D,rawLength:raw.length,gc};break}
      let key=a+":"+p.join(",")+":"+raw.slice(0,D).join(",");
      if(seen.has(key)){let old=seen.get(key);return {m,n,r,L,cycle:{t0:old.t,t,delta:2*(raw.length-old.len)+(center===null?0:1)-old.parity,growth:gc-old.gc,D},oddAll,first,maxD,points}}
      seen.set(key,{t,len:raw.length,parity:center===null?0:1,gc});
      let c=cyclic(p);if(!c){breakAt={t,reason:"all9"};break}let z=actual(raw,center);
      if(z.pal){breakAt={t:t+1,reason:"palindrome"};break}
      gc+=z.g;a=(a+z.g)%L;p=c.u.map((x,i)=>x+c.u[(a-i+L)%L]);raw=z.raw;center=z.c;
    }
    return {m,n,r,L,first,maxD,minGap,breakAt,points,oddAll}
  }
  let cases=[];for(let m=9;m<=101;m+=2)for(let n=4;n<=42;n++)cases.push(compatible(m,n));
  assert(cases.every(x=>x.fail==="incoming"&&x.gc===x.m&&x.q0===10&&x.t===4*x.m+3),"sample wrap prediction");
  let defects=[];for(let m of [9,11,17,31,51])for(let n of [4,10,20])defects.push(defect(m,n,6,2000));
  assert(defects.every(x=>x.first?.D===1&&x.first.gc===x.m+1),"sample first defect");
  return {compatibleCases:cases.length,allFailAtWrap:true,observedClock:"4m+3 (finite grid only)",bestClocks:Math.max(...cases.map(x=>x.t)),defects};
}
console.log(JSON.stringify(run(source), null, 2));
