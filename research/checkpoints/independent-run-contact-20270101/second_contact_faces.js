// Targeted second-contact faces, retain two independently unbounded stocks.
const {engine,seedFamilies}=require('./contact_transducer.js');
function freeze(row,i,k){let j=0;return {center:row.center,runs:row.runs.map(([q,n,v])=>v&&j++===i?[q,n+k,false]:[q,n,v])}}
function directContact(E,seeds,limit){
 const records=[],isStock=q=>q===0||q===9||q===18;let clocks=0,unsafe=0,returns=0;
 for(let s=0;s<seeds.length;s++)for(let i=0;i<3;i++)for(const extra of [0,1,2]){
   let row=freeze(seeds[s],i,extra),root=row,first=null,best=null,rankLost=false,adjust=[0,0],seen=new Map(),cycles=0;
   const fixedMax=r=>Math.max(0,...r.runs.filter(a=>!a[2]&&isStock(a[0])).map(a=>a[1]));
   const startMax=fixedMax(row);
   for(let t=0;t<limit;t++){
     let j=0;
     const sub={center:row.center,runs:row.runs.map(([q,n,v])=>{if(!v)return [q,n,false];if(j>=2)throw Error("unexpected rank");if(n<3)adjust[j]+=3-n;j++;return [q,Math.max(3,n),true];})};
     const z=E.step(sub);clocks++;
     if(!z.safe){unsafe++;break;}
     row=z.row;if(E.varCount(row)!==2){rankLost=true;break;}
     const max=fixedMax(row);
     if(max>=Math.max(12,startMax+4)&&!first)first={t:t+1,max,adjust:[...adjust],width:E.width(row),row};
     if(!best||max>best.max)best={t:t+1,max,width:E.width(row)};
     if(E.subsets(row,root)){returns++;records.push({s,i,extra,t:t+1,adjust,return:true,root,row});break;}
     const key=E.shape(row)+":"+row.runs.map(a=>a[2]?"v":a[1]).join(",");
     if(seen.has(key))cycles++;
     else seen.set(key,t);
   }
   records.push({s,i,extra,startMax,first,best,rankLost,adjust,cycles});
 }
 return {clocks,unsafe,returns,records};
}
if(require.main===module){const E=engine(),d=require('../affine-contact-20261231/asynchronous_birth_endpoints.json');console.log(JSON.stringify(directContact(E,seedFamilies(d,E),500),null,2));}
module.exports={directContact};
