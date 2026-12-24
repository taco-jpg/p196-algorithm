'use strict';
// Exact union of complete P,S-conditioned physical/mod11 paths.
// Each physical tuple carries all eight original fields; residue uses its same q.
const ensure=(x,m)=>{if(!x)throw Error(m);};
function states(codes){const a=new Uint8Array(44);for(const c of codes)a[c]=1;return a;}
function anyIntersection(a,b){for(let i=0;i<44;i++)if(a[i]&&b[i])return true;return false;}
function makeRow(P,d,t,residue){
 ensure(t%2===1 && !P.stripMaps[t].even,'clock-zero row required');
 ensure(residue>=0&&residue<11,'residue range');
 const cells=P.stripMaps[t].cells,table=P.stripTables[0];
 ensure(cells.length===23&&cells.every(ids=>ids.length===8),'original eight-field map');
 const layers=cells.map((ids,j)=>table.flatMap((physical,index)=>{
   if(!ids.every((v,k)=>d[v]&(1<<physical.values[k])))return[];
   const q=physical.values[0],delta=(j%2?10:1)*q;
   return[{index,q,values:physical.values,left:physical.left,right:physical.right,
     targets:Uint8Array.from({length:11},(_,r)=>physical.right+4*((r+delta)%11))}];
 }));
 return{t,residue,width:23,cells,layers,start:states([0,1,2,3]),
   end:states([0,1,2,3].map(p=>p+4*residue))};
}
function forward(layer,previous,q){
 const next=new Uint8Array(44);
 for(const row of layer)if(q===undefined||q===row.q)
  for(let r=0,s=row.left;r<11;r++,s+=4)if(previous[s])next[row.targets[r]]=1;
 return next;
}
function backward(layer,next,q){
 const previous=new Uint8Array(44);
 for(const row of layer)if(q===undefined||q===row.q)
  for(let r=0,s=row.left;r<11;r++,s+=4)if(next[row.targets[r]])previous[s]=1;
 return previous;
}
function supported(row,left,right){
 for(let r=0,s=row.left;r<11;r++,s+=4)if(left[s]&&right[row.targets[r]])return true;
 return false;
}
function summarizeAccepted(row,accepted){
 const supports=row.cells.map(()=>Array(8).fill(0));
 const physicalIndices=accepted.map((a,j)=>{
   for(const r of row.layers[j])if(a.has(r.index))r.values.forEach((v,k)=>supports[j][k]|=1<<v);
   return [...a].sort((a,b)=>a-b);
 });
 const shared=new Map();
 for(let j=0;j<row.width;j++)for(let k=0;k<8;k++){
   const id=row.cells[j][k],mask=supports[j][k];
   if(shared.has(id))ensure(shared.get(id)===mask,'Shared physical field support mismatch');
   else shared.set(id,mask);
 }
 return{supports,physicalIndices,variables:[...shared].map(([id,mask])=>({id,mask}))};
}
function literalBranch(row,P,S){
 const n=row.width,b=n-S.length;
 ensure(P.length<=b,'Disjoint end blocks required by this executable specialization');
 const pin=j=>j<P.length?P[j]:j>=b?S[j-b]:undefined;
 const f=[row.start],back=Array(n+1);back[n]=row.end;
 for(let j=0;j<n;j++)f[j+1]=forward(row.layers[j],f[j],pin(j));
 for(let j=n-1;j>=0;j--)back[j]=backward(row.layers[j],back[j+1],pin(j));
 const viable=anyIntersection(f[n],row.end);
 const accepted=row.layers.map((layer,j)=>new Set(layer.filter(r=>(pin(j)===undefined||r.q===pin(j))&&supported(r,f[j],back[j+1])).map(r=>r.index)));
 return{viable,...summarizeAccepted(row,accepted)};
}
function unconditioned(row){return literalBranch(row,[],[]);}
function paired(row,prefixes,suffixes){
 const n=row.width,a=prefixes[0]?.values.length,b=n-(suffixes[0]?.values.length||4);
 ensure(a!==undefined && a<=b,'Nonempty disjoint tuple tables');
 ensure(prefixes.every(P=>P.values.length===a)&&suffixes.every(S=>S.values.length===n-b),'Uniform tuple arity');
 const fcache=prefixes.map(P=>{
   const f=[row.start];for(let j=0;j<b;j++)f[j+1]=forward(row.layers[j],f[j],j<a?P.values[j]:undefined);
   return f;
 });
 const bcache=suffixes.map(S=>{
   const back=Array(n+1);back[n]=row.end;
   for(let j=n-1;j>=a;j--)back[j]=backward(row.layers[j],back[j+1],j>=b?S.values[j-b]:undefined);
   return back;
 });
 const accepted=row.layers.map(()=>new Set()),pending=row.layers.map(xs=>xs.slice());
 const viablePairs=[];
 let inspectedPhysicalTuples=0;
 for(let pi=0;pi<prefixes.length;pi++)for(let si=0;si<suffixes.length;si++){
   const f=fcache[pi],back=bcache[si],P=prefixes[pi],S=suffixes[si];
   const viable=anyIntersection(f[b],back[b]);
   ensure(viable===anyIntersection(f[a],back[a]),'Cached branch boundary disagreement');
   if(!viable)continue;
   viablePairs.push([P.index,S.index]);
   const leftSuffix=Array(n+1);leftSuffix[b]=f[b];
   for(let j=b;j<n;j++)leftSuffix[j+1]=forward(row.layers[j],leftSuffix[j],S.values[j-b]);
   const rightPrefix=Array(a+1);rightPrefix[a]=back[a];
   for(let j=a-1;j>=0;j--)rightPrefix[j]=backward(row.layers[j],rightPrefix[j+1],P.values[j]);
   for(let j=0;j<n;j++){
     const q=j<a?P.values[j]:j>=b?S.values[j-b]:undefined;
     const left=j<b?f[j]:leftSuffix[j],right=j<a?rightPrefix[j+1]:back[j+1],remaining=[];
     for(const r of pending[j]){
       if(q!==undefined&&q!==r.q){remaining.push(r);continue;}
       inspectedPhysicalTuples++;
       if(supported(r,left,right))accepted[j].add(r.index);else remaining.push(r);
     }
     pending[j]=remaining;
   }
 }
 return{candidatePairs:prefixes.length*suffixes.length,viablePairs,inspectedPhysicalTuples,
   ...summarizeAccepted(row,accepted)};
}
function applySupport(d,result){
 let changed=0;
 for(const {id,mask} of result.variables){const old=d[id],next=old&mask;if(next!==old){d[id]=next;changed++;}}
 return{changed,contradiction:result.variables.some(({id})=>d[id]===0)};
}
module.exports={makeRow,forward,backward,literalBranch,unconditioned,paired,applySupport};
