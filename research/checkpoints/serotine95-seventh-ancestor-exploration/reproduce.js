function foldedStep(row) {
  let carry=0;
  const digits=[];
  for(const q of row){const total=q+carry;digits.push(total%10);carry=Math.floor(total/10);}
  const growth=carry;
  if(carry)digits.push(carry);
  return{row:digits.map((x,i)=>x+digits[digits.length-1-i]),growth};
}
function assessPhysicalForward(initial,clock) {
  let row=initial.slice();const rows=[row],actualClock=[];
  let low=0;for(let i=0;i<initial.length-6;i++)low=Math.floor((initial[i]+low)/10);
  if(low!==1)return null;
  for(let t=0;t<clock.length;t++){
    const next=foldedStep(row);
    if(next.growth!==clock[t])return null;
    actualClock.push(next.growth);row=next.row;rows.push(row);
  }
  if(row.some(x=>x>9))return null;
  const first=[7,14,5,11,2,5,11],second=[4,8,13,7,9,9,9];
  if(first.some((x,t)=>rows[t][0]!==x)||second.some((x,t)=>rows[t][1]!==x))return null;
  return{initial,rows,clock:actualClock};
}
function searchSpatialLayers(api,states,clock,startDepth,layers,limit) {
  const report=[];const examined=new Set();let witness=null;
  function test(s){
    const p=s.input,k=JSON.stringify(p);if(examined.has(k))return;examined.add(k);
    const candidates=[p.concat(p.slice().reverse())];
    if(p[p.length-1]%2===0)candidates.push(p.concat(p.slice(0,-1).reverse()));
    for(const full of candidates){const r=assessPhysicalForward(full,clock);if(r){witness=r;return;}}
  }
  for(const s of states)test(s);
  for(let layer=0;layer<layers&&!witness;layer++){
    const next=new Map(),depth=startDepth+layer;
    for(const state of states){
      for(let a=0;a<=18;a++){
        for(const out of api.advance(state,a,depth)){
          out.input=state.input.concat(a);
          const k=api.key(out);if(!next.has(k))next.set(k,out);
          test(out);if(witness)break;
          if(next.size>limit)return{status:"STATE_LIMIT",report,states:[...next.values()],examined:examined.size,witness};
        }
        if(witness)break;
      }
      if(witness)break;
    }
    states=[...next.values()];report.push({depth:depth+1,states:states.length,distinct_prefixes_tested:examined.size});
  }
  return{status:witness?"WITNESS":"BOUNDED_SEARCH_ONLY",report,states,examined:examined.size,witness};
}
function foldedPreimages(target,growth,limit=200000) {
  const width=target.length-growth,half=Math.ceil(width/2),results=[],seen=new Set();
  let nodes=0,completed=0,truncated=false;
  function visit(prefix,lower,upper) {
    if(++nodes>limit){truncated=true;return;}
    const j=prefix.length;
    if(j===half) {
      completed++;
      const full=prefix.concat(prefix.slice(0,width%2?prefix.length-1:prefix.length).reverse());
      const step=foldedStep(full);
      if(step.growth===growth&&JSON.stringify(step.row)===JSON.stringify(target)){
        const key=JSON.stringify(full);if(!seen.has(key)){seen.add(key);results.push(full);}
      }
      return;
    }
    for(let a=j===0?1:0;a<=18;a++){
      if(width%2&&j===half-1&&a%2)continue;
      for(let nextUpper=0;nextUpper<=1;nextUpper++){
        if(Math.floor((a+nextUpper)/10)!==upper)continue;
        const out=(a+lower)%10+(growth?(j===0?1:(prefix[j-1]+upper)%10):(a+nextUpper)%10);
        if(out!==target[j])continue;
        visit(prefix.concat(a),Math.floor((a+lower)/10),nextUpper);
        if(truncated)return;
      }
    }
  }
  if(width>0)visit([],0,growth);
  return{target_width:target.length,source_width:width,growth,nodes,completed,truncated,preimages:results};
}


function manyPredecessorPrefix(clock,profile,depth,limit=100000){
 const steps=clock.length,key=s=>JSON.stringify([s.previous,s.lower,s.upper,s.input]);
 let states=[{previous:Array(steps+1).fill(0),lower:Array(steps).fill(0),upper:clock.slice(),input:[]}];const counts=[];
 for(let j=0;j<depth;j++){
  const next=new Map();
  for(const s of states)for(let a=j===0?1:0;a<=18;a++){
   function visit(t,qs,lo,hi){
    if(j===0&&qs[t]===0)return;
    if(t===steps){if(qs[t]!==profile[j])return;const o={previous:qs,lower:lo,upper:hi,input:s.input.concat(a)};next.set(key(o),o);return;}
    const q=qs[t];
    for(let u=0;u<=1;u++){
     if(Math.floor((q+u)/10)!==s.upper[t])continue;
     const l=Math.floor((q+s.lower[t])/10);
     const b=clock[t]===0?(q+u)%10:(j===0?1:(s.previous[t]+s.upper[t])%10);
     visit(t+1,qs.concat((q+s.lower[t])%10+b),lo.concat(l),hi.concat(u));
    }
   }
   visit(0,[a],[],[]);
   if(next.size>limit)return {clock,profile,depth,counts,truncated:true,at_depth:j+1,states:[...next.values()]};
  }
  states=[...next.values()];counts.push({depth:j+1,states:states.length});if(!states.length)break;
 }
 return {clock,profile,depth,counts,truncated:false,states};
}

export function reproduceSeventhDiagnostic() {
  const ancestor = [6,0,9,10,0,4,4,17,13,11,2,13,3,8,8,3,13,2,11,13,17,4,4,0,10,9,0,6];
  return {
    fixedPreimages: [foldedPreimages(ancestor, 0), foldedPreimages(ancestor, 1)],
    threeStepPrefixes: Array.from({length:8}, (_,k) => [k >> 2, (k >> 1) & 1, k & 1])
      .map(clock => manyPredecessorPrefix(clock, [3,4,10,9,1,9,18], 7))
  };
}
