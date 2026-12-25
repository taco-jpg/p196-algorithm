// Exact one-target backward exploration. Computational evidence only.
// The first inverse retains NG with p1=9; all later inverses try NG and G.
// No Lean/native execution, target scan, orbit196 claim or global exclusion.
function runFixedNineBranchBackwardFrontiers() {
  const inverse = function(target, growth, keep=32) {
 const N=target.length-(growth?1:0), H=Math.floor(N/2), out=[];
 const add=(map,key,state,count,paths)=>{let d=map.get(key);if(!d){d={...state,count:0n,paths:[]};map.set(key,d);}d.count+=count;for(const p of paths)if(d.paths.length<keep)d.paths.push(p);};
 let states=new Map();
 if(!growth)states.set("0,0",{lo:0,hi:0,prev:-1,count:1n,paths:[[]]});
 else{
  for(let x=1;x<=18;x++)if(x%10+1===target[0])
   for(let h=0;h<=1;h++)if(Math.floor((x+h)/10)===1)
    add(states,`${Math.floor(x/10)},${h},${x}`,{lo:Math.floor(x/10),hi:h,prev:x},1n,[[x]]);
 }
 const start=growth?1:0;
 const stages=[];
 for(let i=start;i<H;i++){
  const next=new Map();
  for(const s of states.values())for(let x=i===0?1:0;x<=18;x++)for(let nh=0;nh<=1;nh++){
   if(Math.floor((x+nh)/10)!==s.hi)continue;
   const y=(x+s.lo)%10+(growth?(s.prev+s.hi)%10:(x+nh)%10);
   if(y!==target[i])continue;
   const nl=Math.floor((x+s.lo)/10),prev=growth?x:-1;
   add(next,`${nl},${nh},${prev}`,{lo:nl,hi:nh,prev},s.count,s.paths.map(p=>p.concat(x)));
  }
  states=next;stages.push({i,states:states.size,paths:[...states.values()].reduce((a,s)=>a+s.count,0n).toString()});
 }
 let count=0n;
 for(const s of states.values()){
  const middle=[];
  if(N%2===0){
   if(s.lo!==s.hi)continue;
   if(growth&&2*((s.prev+s.lo)%10)!==target[H])continue;
   middle.push(null);
  }else for(let x=0;x<=18;x+=2){
   if(Math.floor((x+s.lo)/10)!==s.hi)continue;
   if((growth?(x+s.lo)%10+(s.prev+s.hi)%10:2*((x+s.lo)%10))!==target[H])continue;
   middle.push(x);
  }
  for(const x of middle){
   count+=s.count;
   for(const path of s.paths)if(out.length<keep){
    const full=x===null?path.concat([...path].reverse()):path.concat(x,[...path].reverse());
    out.push(full);
   }
  }
 }
 return{growth,sourceWidth:N,count:count.toString(),stages,rows:out};
};
  const step = function(row){let c=0;const carries=[0],digits=[];for(const x of row){const u=x+c;digits.push(u%10);c=Math.floor(u/10);carries.push(c);}if(c)digits.push(c);const paired=digits.map((x,i)=>x+digits[digits.length-1-i]);return{carry:c,carries,digits,paired,width:digits.length};};
  const target = [9,9,10,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,8,7,5,9,13,11,11,13,9,5,7,8,4,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,9,9];
  const alphabet = "0123456789ABCDEFGHI";
  const pack = row => row.slice(0, Math.ceil(row.length/2))
    .map(x => alphabet[x]).join("");
  const valid = row => row.length>0 && row[0]>0
    && row.every(x => Number.isInteger(x) && x>=0 && x<=18)
    && row.every((x,i) => x===row[row.length-1-i])
    && (row.length%2===0 || row[Math.floor(row.length/2)]%2===0);
  function checkedRows(r,parent) {
    if (BigInt(r.rows.length)!==BigInt(r.count))
      throw Error("Incomplete materialization; no completeness claim allowed");
    for (const row of r.rows) {
      const z=step(row);
      if (!valid(row) || z.carry!==(r.growth?1:0)
          || JSON.stringify(z.paired)!==JSON.stringify(parent))
        throw Error("Direct complete physical join mismatch");
    }
    return r.rows;
  }
  const first=inverse(target,false,100000);
  let current=checkedRows(first,target).filter(row=>row[1]===9);
  const levels=[{depth:1,count:current.length,widths:[48],
    words:current.map(pack),parentCounts:[current.length],firstEdgeClock:0}];
  const counts=[{depth:0,count:1},{depth:1,count:current.length}];
  for (let depth=2;depth<=50;depth++) {
    const next=[],parentCounts=[],keys=new Set();
    let ng=0n,g=0n;
    for (let i=0;i<current.length;i++) {
      const row=current[i],pair=[];
      for (const growth of [false,true]) {
        const r=inverse(row,growth,100000);
        const preds=checkedRows(r,row);
        if (growth) g+=BigInt(r.count); else ng+=BigInt(r.count);
        pair.push(r.count);
        for(const pred of preds) {
          const word=pack(pred),key=pred.length+":"+word;
          if(keys.has(key))throw Error("Duplicate deterministic-parent row");
          keys.add(key);next.push(pred);
        }
      }
      parentCounts.push(pair);
    }
    counts.push({depth,count:next.length,nongrowth:ng.toString(),growth:g.toString()});
    levels.push({depth,count:next.length,widths:[...new Set(next.map(x=>x.length))],
      words:next.map(pack),parentCounts});
    if(next.length===0)return {status:"COMPUTATIONAL_COMPLETE_EMPTY_FRONTIER",
      target,alphabet,packing:"LSF half, including odd centre; reflect",
      firstAllNgPreimages:first.count,counts,levels,firstEmptyDepth:depth,
      everyFullJoinChecked:true,materializationTruncated:false};
    current=next;
  }
  return {status:"BOUNDED_TO_DEPTH50_NO_EMPTY_FRONTIER",
    target,alphabet,counts,levels,everyFullJoinChecked:true,materializationTruncated:false};
}
