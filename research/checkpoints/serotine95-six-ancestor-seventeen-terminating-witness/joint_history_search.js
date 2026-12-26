function foldedStep(row) {
  let carry=0;
  const digits=[];
  for(const q of row){const total=q+carry;digits.push(total%10);carry=Math.floor(total/10);}
  const growth=carry;
  if(carry)digits.push(carry);
  return{row:digits.map((x,i)=>x+digits[digits.length-1-i]),growth};
}

function makeJointHistoryTransfer(firstTwo) {
  const clock=firstTwo.concat([0,0,1,0,0,1,0,1,0,0,1,0,0]),steps=15;
  const profiles={
    2:[3,4,10,9,1,9,18],
    3:[6,9,0,9,4,9,16,12],
    4:[12,18,0,18,9,9,13,5,9,9,0],
    5:[3,12,9,9,9,0,4,9,14,18,9],
    6:[7,4,9,9,9,1,9,9,9,17,9]
  };
  const futureHeads=[7,14,5,11,2,5,11],futureSeconds=[4,8,13,7,9,9,9];
  const requiredCuts={6:[[6,1]],7:[[2,0]],8:[[3,0],[4,0],[5,1]],9:[[4,0],[5,1]],10:[[4,0],[5,0]],11:[[5,0]]};
  function matches(t,j,q){
    if(profiles[t]&&j<profiles[t].length&&profiles[t][j]!==q)return false;
    if(t>=6&&t<=12&&j<2&&(j===0?futureHeads:futureSeconds)[t-6]!==q)return false;
    return j!==0||q>0;
  }
  function key(s){return JSON.stringify([s.previous,s.lower,s.upper]);}
  function advance(s,initial,index) {
    const outputs=[];
    function visit(t,columns,lower,upper) {
      if(!matches(t,index,columns[t]))return;
      if(t===steps) {
        if(columns[t]>9)return;
        for(const [row,bit] of requiredCuts[index+1]||[])if(upper[row]!==bit)return;
        outputs.push({previous:columns,lower,upper});return;
      }
      const q=columns[t],lo=s.lower[t],hi=s.upper[t];
      for(let nextHi=0;nextHi<=1;nextHi++){
        if(Math.floor((q+nextHi)/10)!==hi)continue;
        const nextLo=Math.floor((q+lo)/10),reflected=clock[t]===0?(q+nextHi)%10:
          index===0?1:(s.previous[t]+hi)%10,out=(q+lo)%10+reflected;
        if(out<=18)visit(t+1,columns.concat(out),lower.concat(nextLo),upper.concat(nextHi));
      }
    }
    visit(0,[initial],[],[]);return outputs;
  }
  function initial(){return{previous:Array(16).fill(0),lower:Array(15).fill(0),upper:clock.slice(),input:[]};}
  function prefix(depth,limit=30000){
    let states=[initial()];const counts=[];
    for(let j=0;j<depth;j++){
      const next=new Map();
      for(const s of states)for(let a=j===0?1:0;a<=18;a++)for(const o of advance(s,a,j)){
        o.input=s.input.concat(a);const k=key(o);if(!next.has(k))next.set(k,o);
        if(next.size>limit)return{status:"STATE_LIMIT",at_depth:j+1,states:[...next.values()],counts};
      }
      states=[...next.values()];counts.push({depth:j+1,states:states.length});
      if(!states.length)break;
    }
    return{status:"BOUNDED_PREFIX_ONLY",states,counts};
  }
  function assess(initialRow){
    let row=initialRow;const rows=[row],actualClock=[];
    for(let t=0;t<steps;t++){
      const out=foldedStep(row);if(out.growth!==clock[t])return null;
      actualClock.push(out.growth);rows.push(out.row);row=out.row;
    }
    for(const [t,profile] of Object.entries(profiles))for(let j=0;j<profile.length;j++)if(rows[+t][j]!==profile[j])return null;
    if(row.some(x=>x>9))return null;
    const q=rows[6];let c=0;for(let j=0;j<q.length-6;j++)c=Math.floor((q[j]+c)/10);if(c!==1)return null;
    for(let t=0;t<7;t++)if(rows[t+6][0]!==futureHeads[t]||rows[t+6][1]!==futureSeconds[t])return null;
    return{initial:initialRow,rows,clock:actualClock,currentQ:rows[6],terminal:rows[15]};
  }
  return{clock,profiles,requiredCuts,key,advance,initial,prefix,assess};
}
function searchJointHistory(api,initialStates,startDepth,layers,limit=80000){
  let states=initialStates;const counts=[],tested=new Set();let witness=null;
  function inspect(state){
    const p=state.input,key=JSON.stringify(p);if(tested.has(key))return;tested.add(key);
    const words=[p.concat(p.slice().reverse())];
    if(p.at(-1)%2===0)words.push(p.concat(p.slice(0,-1).reverse()));
    for(const row of words){const candidate=api.assess(row);if(candidate){witness=candidate;return;}}
  }
  for(const s of states){inspect(s);if(witness)break;}
  for(let level=0;level<layers&&!witness;level++){
    const next=new Map(),j=startDepth+level;
    for(const s of states){
      for(let a=0;a<=18;a++){
        for(const out of api.advance(s,a,j)){
          out.input=s.input.concat(a);const key=api.key(out);if(!next.has(key))next.set(key,out);
          inspect(out);if(witness)break;
          if(next.size>limit)return{status:"STATE_LIMIT",counts,states:[...next.values()],tested:tested.size,witness};
        }
        if(witness)break;
      }
      if(witness)break;
    }
    states=[...next.values()];counts.push({depth:j+1,states:states.length,distinct_prefixes_tested:tested.size});
  }
  return{status:witness?"WITNESS":"BOUNDED_SEARCH_ONLY",counts,states,tested:tested.size,witness};
}
function searchFixedHistoryCompletion(api,prefixes,maxExtra,limit=200000){
  let attempts=0,witness=null;const layers=[];
  function test(p){
    for(const odd of [false,true]){
      if(odd&&p.at(-1)%2)continue;
      const row=p.concat(p.slice(0,odd?p.length-1:p.length).reverse());
      attempts++;const r=api.assess(row);if(r){witness=r;return;}
      if(attempts>=limit)return;
    }
  }
  for(let extra=0;extra<=maxExtra&&!witness&&attempts<limit;extra++){
    const start=attempts;
    function extend(p,left){if(witness||attempts>=limit)return;if(!left){test(p);return;}for(let x=0;x<=18;x++){extend(p.concat(x),left-1);if(witness||attempts>=limit)return;}}
    for(const p of prefixes){extend(p,extra);if(witness||attempts>=limit)break;}
    layers.push({extra,candidate_words:attempts-start});
  }
  return{status:witness?"WITNESS":attempts>=limit?"ATTEMPT_LIMIT":"BOUNDED_COMPLETION_ONLY",attempts,layers,witness};
}
export function reproduce() {
  const api=makeJointHistoryTransfer([0,1]);
  const first=api.prefix(11,30000);
  const prefixes=[...new Map(first.states.map(s=>[JSON.stringify(s.input),s.input])).values()];
  return searchFixedHistoryCompletion(api,prefixes,3,200000);
}
