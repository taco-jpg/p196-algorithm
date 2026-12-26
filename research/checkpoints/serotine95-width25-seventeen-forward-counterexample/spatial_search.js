function makeSpatialTransfer(clock) {
  const steps=clock.length;
  function key(s){return JSON.stringify([s.previous,s.lower,s.upper]);}
  function advance(s,initial,index) {
    const outputs=[];
    function visit(t,columns,lower,upper) {
      if(t===steps) {
        if(columns[t]<=9) outputs.push({previous:columns,lower,upper});
        return;
      }
      const q=columns[t], lo=s.lower[t], hi=s.upper[t];
      for(let nextHi=0;nextHi<=1;nextHi++){
        if(Math.floor((q+nextHi)/10)!==hi)continue;
        const nextLo=Math.floor((q+lo)/10);
        const reflected=clock[t]===0?(q+nextHi)%10:
          index===0?1:(s.previous[t]+hi)%10;
        const out=(q+lo)%10+reflected;
        if(out>18)continue;
        visit(t+1,columns.concat(out),lower.concat(nextLo),upper.concat(nextHi));
      }
    }
    visit(0,[initial],[],[]);
    return outputs;
  }
  function prefix(values) {
    let states=[{previous:Array(steps+1).fill(0),lower:Array(steps).fill(0),upper:clock.slice(),input:[]}];
    const counts=[];
    const expectedHeads=[7,14,5,11,2,5,11],expectedSeconds=[4,8,13,7,9,9,9];
    for(let j=0;j<values.length;j++){
      const next=new Map();
      for(const state of states)for(const out of advance(state,values[j],j)){
        if(j===0&&expectedHeads.some((x,t)=>out.previous[t]!==x))continue;
        if(j===1&&expectedSeconds.some((x,t)=>out.previous[t]!==x))continue;
        if(j===5&&out.upper[0]!==1)continue;
        out.input=state.input.concat(values[j]);
        next.set(key(out),out);
      }
      states=[...next.values()];counts.push(states.length);
    }
    return{states,counts};
  }
  return{key,advance,prefix};
}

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

export function reproduce() {
  const clock=[0,1,0,1,0,0,1,0,0];
  const api=makeSpatialTransfer(clock);
  const initial=api.prefix([7,4,9,9,9,1,9,9,9,17,9]);
  return searchSpatialLayers(api,initial.states,clock,11,3,30000);
}
