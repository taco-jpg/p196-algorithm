// Independent complete integer replay of all 81 two-reserve trajectories.
const {engine,seedFamilies}=require('./contact_transducer.js');
function checkFaces(E,seeds,data){
 let checked=0,starts=0;
 function freeze(row,i,k){let j=0;return {center:row.center,runs:row.runs.map(([q,n,v])=>v&&j++===i?[q,n+k,false]:[q,n,v])}}
 function compare(row,actual,p){
   const s=String(actual),fold=[];let pos=0;
   for(const [q,n,v] of row.runs){const k=n+(v?p[pos++]:0);for(let i=0;i<k;i++)fold.push(q);}
   if(s.length!==2*fold.length+(row.center!==null?1:0))throw Error("width");
   for(let i=0;i<fold.length;i++)if(+s[i]+ +s[s.length-1-i]!==fold[i])throw Error("pair");
   if(row.center!==null&&+s[fold.length]!==row.center)throw Error("center");
 }
 for(const rec of data.records){
   if(rec.return||rec.rankLost)throw Error("unexpected recorded case");
   let row=freeze(seeds[rec.s],rec.i,rec.extra),offset=rec.adjust.map((x,i)=>x+1+2*i),n=E.realize(row,offset);
   compare(row,n,offset);starts++;
   for(let t=0;t<500;t++){
     let j=0;
     const sub={center:row.center,runs:row.runs.map(([q,k,v])=>{if(!v)return[q,k,false];const a=Math.max(0,3-k);offset[j]-=a;if(offset[j]<0)throw Error("domain");j++;return[q,k+a,true]})};
     const z=E.step(sub);if(!z.safe||E.varCount(z.row)!==2)throw Error("symbolic unsafe/rank");
     n+=BigInt(String(n).split("").reverse().join(""));
     const s=String(n);if(s===s.split("").reverse().join(""))throw Error("palindrome");
     compare(z.row,n,offset);checked++;row=z.row;
   }
   if(offset[0]!==1||offset[1]!==3)throw Error("guard accounting");
 }
 return {starts,checked,allPassed:true};
}
if(require.main===module){const E=engine(),d=require('../affine-contact-20261231/asynchronous_birth_endpoints.json'),j=require('./second_contact_faces.json');console.log(JSON.stringify(checkFaces(E,seedFamilies(d,E),j)));}
