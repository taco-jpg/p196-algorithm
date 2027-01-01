// Symbolic single-stock renewal scout; exact all-width test on each candidate.
const {affineEngine}=require("./affine_run_checker.js");
function scout(E,limit=2500,H=160){
 let state=1961231>>>0;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 let steps=0,safeStops=0,domainStops=0,repeated=0,badDrift=0;
 let near=null;
 const key=row=>JSON.stringify([row.center,row.runs.map(([q,l])=>[q,l.slice(1).map(String)])]);
 for(let k=0;k<limit;k++){
   const runs=[];const put=(q,c,s)=>E.append(runs,q,[BigInt(c),BigInt(s)]);
   const outer=1+rnd(18);put(outer,1,0);
   let L=rnd(10),R=rnd(10);
   for(let i=0;i<L;i++)put(rnd(19),1,0);
   put([0,9,18,4,14][rnd(5)],20+rnd(30),1);
   for(let i=0;i<R;i++)put(rnd(19),1,0);
   const mid=rnd(11);let a={runs,center:mid===10?null:mid},seen=new Map();
   for(let t=0;t<H;t++){
     const s=key(a),old=seen.get(s);
     if(old){
       repeated++;
       const ds=a.runs.map(([,l],i)=>l[0]-old.row.runs[i][1][0]);
       let b=null,possible=true;
       for(let i=0;i<ds.length;i++){
         let slope=a.runs[i][1][1],dif=ds[i];
         if(slope===0n){if(dif!==0n)possible=false;}
         else if(dif%slope!==0n)possible=false;
         else if(b===null)b=dif/slope;else if(b!==dif/slope)possible=false;
       }
       if(possible&&b!==null&&b>=0n){
         E.verify(old.row,t-old.t,[[1n]],[b]);
         return {candidate:true,base:old.row,t0:old.t,t1:t,b,steps,k};
       }
       if(possible&&b!==null&&b<0n){badDrift++;if(near===null)near={k,t0:old.t,t1:t,b:String(b),row:old.row.runs.map(([q,l])=>[q,l.map(String)]),center:old.row.center};}
     }else seen.set(s,{row:a,t});
     let z;try{z=E.advance(a)}catch(e){domainStops++;break;}
     steps++;if(!z.safe){safeStops++;break;}a=z.row;
   }
 }
 return {candidate:false,limit,H,steps,safeStops,domainStops,repeated,badDrift,near};
}
const result=scout(affineEngine());console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?String(v):v,2));
