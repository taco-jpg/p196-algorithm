// Exact all-parameter asynchronous stock births from original P53 timer.
const {affineEngine}=require("../affine-run-existence-20261231/affine_run_checker.js");
const data={"P0":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9],"W0":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"Wr":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6],"Wc":[12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10],"A139":[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4],"M139":[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4],"S139":[2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11],"P1":[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9],"W1":[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],"W1r":[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16],"NA0":[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],"NB0":[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16],"NC0":[16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4],"ND0":[14],"NA2":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12],"NB2":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"NC2":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]};
function births(E,data){
 const make=(mode,r,bases)=>{
 const runs=[];const fix=q=>E.append(runs,q,[1n,0n,0n,0n]);const stock=(q,c,i=-1)=>E.append(runs,q,[BigInt(c),...Array.from({length:3},(_,j)=>i===j?1n:0n)]);
 data.P0.forEach(fix);stock(9,bases[0],0);data.W0.forEach(fix);stock(18,mode==="H"?r:bases[2],mode==="H"?-1:2);data.Wr.forEach(fix);stock(9,bases[1],1);data.Wc.forEach(fix);stock(0,mode==="Z"?r:bases[2],mode==="Z"?-1:2);return {runs,center:null};};
 const find=(row,i)=>{const a=row.runs.filter(([,l])=>l[i+1]!==0n);if(a.length!==1||a[0][1][i+1]!==1n)throw Error("parameter multiplicity");return a[0];};
 const trace=(mode,r,bases,limit=360)=>{
   let row=make(mode,r,bases),g=0;
   const expected=mode==="H"?[18,18,0]:[9,0,18];
   for(let t=0;t<=limit;t++){
     if(expected.every((q,i)=>find(row,i)[0]===q))return {time:t,g,row};
     const a=E.advance(row);if(!a.safe)throw Error("unsafe");g+=Number(a.grow);row=a.row;
   }
   throw Error("birth not reached");
 };
 const results=[];
 for(const [mode,rs] of [["H",[13,14,15,16,17,18]],["Z",[7,8,9]]])for(const r of rs){
   let base=[320,320,320],target=trace(mode,r,base);
   // Reduce each independent lower bound, requiring the identical birth time,
   // growth count and affine final row after shifting the variable origin.
   const sameShift=(res,b)=>res.time===target.time&&res.g===target.g&&res.row.center===target.row.center&&res.row.runs.length===target.row.runs.length&&res.row.runs.every(([q,l],i)=>{
     const [p,k]=target.row.runs[i];return q===p&&l.slice(1).every((v,j)=>v===k[j+1])&&l[0]===k[0]+k.slice(1).reduce((s,v,j)=>s+v*BigInt(b[j]-320),0n);
   });
   const minima=[15,15,mode==="H"?7:19];
   for(let i=0;i<3;i++){
     let lo=minima[i],hi=base[i];
     while(lo<hi){const mid=Math.floor((lo+hi)/2);let b=base.slice();b[i]=mid;let ok=false;try{ok=sameShift(trace(mode,r,b,target.time),b)}catch(e){}if(ok)hi=mid;else lo=mid+1;}
     base[i]=lo;
   }
   const out=trace(mode,r,base,target.time);if(!sameShift(out,base))throw Error("bad minimization");
   const endpoint={center:out.row.center,runs:out.row.runs.map(([q,l])=>[q,l.map(String)])};
   results.push({mode,r,bases:base,time:out.time,growth:out.g,center:out.row.center,stocks:[0,1,2].map(i=>{const [q,l]=find(out.row,i);return {q,len:String(l[0]),parameter:i,delta:String(l[0]-BigInt(base[i]))};}),endpoint});
 }
 return results;
}
console.log(JSON.stringify(births(affineEngine(),data),null,2));
