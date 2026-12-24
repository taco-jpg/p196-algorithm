"use strict";
const fs=require("node:fs");
const saved=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
function extendFourth(savedFourth){
 const low=s=>Math.floor(s/2),high=s=>s%2,first=p=>p%4,second=p=>Math.floor(p/4);
 const out=(x,p,q)=>(x+low(p))%10+(x+high(q))%10;
 const cache=new Map(); const edge=(x,p,q)=>{const k=[x,p,q].join(",");if(cache.has(k))return cache.get(k);const a=first(p),b=first(q),c=second(p),d=second(q),y=out(x,a,b),z=out(y,c,d);const v=Math.floor((x+low(a))/10)===low(b)&&Math.floor((x+high(b))/10)===high(a)&&Math.floor((y+low(c))/10)===low(d)&&Math.floor((y+high(d))/10)===high(c)&&z<=9;cache.set(k,v);return v;};
 const paths=labels=>{let arr=[[0]];for(const l of labels){const b=[];for(const p of arr)for(let q=0;q<16;q++)if(edge(l,p[p.length-1],q))b.push([...p,q]);arr=b;}return arr;};
 const rows=[];
 for(let ix=0;ix<savedFourth.rows.length;ix++){const t=savedFourth.rows[ix];if(![0,2,3,9,11].includes(t.z))continue;
  for(let qHigh4=0;qHigh4<=1;qHigh4++){
   const qHigh3=Math.floor((t.g+qHigh4)/10),qHigh2=Math.floor((t.w+qHigh3)/10),qHigh1=Math.floor((t.z+qHigh2)/10);
   const qLow2=Math.floor((t.z+1)/10),qLow3=Math.floor((t.w+qLow2)/10);
   const s=[2,(t.z+1)%10+(11+qHigh1)%10,(t.w+qLow2)%10+(t.z+qHigh2)%10,(t.g+qLow3)%10+(t.w+qHigh3)%10];
   const sharedPaths=paths(s);
   rows.push({fourthTraceIndex:ix,z:t.z,w:t.w,g:t.g,a:t.a,x:t.x,d:t.d,qHigh4,qHigh3,qHigh2,qHigh1,qLow2,qLow3,sPrefix:s,sharedPaths,passesSharedPath:sharedPaths.length>0,passesPendingIncomingUpper:t.x<=t.a+9,passesPending1716:t.a!==7||t.x!==16||t.d<=9});
  }
 }
 const uniq=xs=>[...new Set(xs)].sort((a,b)=>a-b);
 const summary=[0,2,3,9,11].map(z=>{const a=rows.filter(r=>r.z===z),b=a.filter(r=>r.passesSharedPath),c=b.filter(r=>r.passesPendingIncomingUpper&&r.passesPending1716);return {z,beforeRows:a.length,afterSharedRows:b.length,afterPendingLeafRows:c.length,thirdAfterShared:uniq(b.map(r=>r.w)),thirdAfterPending:uniq(c.map(r=>r.w)),fourthAfterPending:uniq(c.map(r=>r.g))};});
 return {status:"COMPUTATIONAL_ONLY_UNFORMALIZED_FOURTH_FILTER",input:"2193aac8b497188fa4a9eba0f1fb081f0419f72d/fourth_column_computation.json",scope:"Necessary shared four-edge prefix with exact same growth carry recurrence; no full-word realization or actual196 membership.",originalEnumerationRepeated:false,summary,rows};
}
process.stdout.write(JSON.stringify(extendFourth(saved),null,2)+"\n");
