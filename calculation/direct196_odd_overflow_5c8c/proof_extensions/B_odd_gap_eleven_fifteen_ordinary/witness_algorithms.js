function reconstructFifteenSkeleton(base,extra,index13,T14,index14,T15,initial,terminal,progress,m,readDelta,reverseGuardedHistory){
 const B=makeTwelveBitTools(),frontiers=[new Uint8Array(progress.evenHex.length/2),new Uint8Array(progress.oddHex.length/2)],replay=[];
 for(let depth=5;depth<=m;depth++){
  const record=JSON.parse(readDelta(depth));if(record.m!==depth)throw Error("delta depth");
  applyCompactDeltaStreaming(frontiers[depth%2],record);
  const count=countByteBits(frontiers[depth%2]),expected=progress.counts.find(r=>r.m===depth);
  if(!expected||count!==expected.states)throw Error("frontier count at "+depth);
  replay.push({m:depth,states:count});
 }
 const accepted=terminal.entries.filter(e=>B.has(frontiers[m%2],e.vertex));if(!accepted.length)throw Error("no accepting vertex");
 const target=accepted[0],R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15),reversed=[];let current=target.vertex;
 for(let depth=m;depth>5;depth--){
  const old14=index14.ids[Math.floor(current/T15.count)],c15=current%T15.count,c14=old14%T14.count,old13=index13.ids[Math.floor(old14/T14.count)],id9=Math.floor(old13/extra.count),e13=old13%extra.count,prior=frontiers[(depth-1)%2];let chosen=null;
  outer:for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){
   const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
   for(const t of R14[z[4]][c14]){
    const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
    for(const u of R15[q14][c15]){
     const prev=ix14*T15.count+u.before;if(B.has(prior,prev)){chosen={from:prev,to:current,baseEdge:a.edge,extraChoice:r.choice,fourteenChoice:t.choice,fifteenChoice:u.choice};break outer;}
    }
   }
  }
  if(!chosen)throw Error("no exact predecessor at "+depth);reversed.push(chosen);current=chosen.from;
  const record=JSON.parse(readDelta(depth));applyCompactDeltaStreaming(frontiers[depth%2],{...record,added:record.removed,removed:record.added});
 }
 const seed=initial.selected.find(s=>s.vertex===current);if(!seed)throw Error("initial vertex missing");
 const initialHistory=reverseGuardedHistory(seed.codes);
 return{m,vertex:target.vertex,acceptingVertices:accepted.map(e=>e.vertex),terminalPath:target.paths[0],seed,initialHistory,zeroSteps:reversed.reverse(),frontierReplay:replay};
}
function realizeFifteenSkeleton(base,extra,index13,T12,T13,T14,index14,T15,skeleton){
 const B=makeTwelveBitTools(),growth=[0,0,0,1,1,0,0,0,1,0,0,T12.h,T13.h,T14.h,T15.h];
 function decodeVertex(v){
  const v14=index14.ids[Math.floor(v/T15.count)],c15=v%T15.count,v13=index13.ids[Math.floor(v14/T14.count)],c14=v14%T14.count,id9=Math.floor(v13/extra.count),e=v13%extra.count,c13=e%T13.count,e12=Math.floor(e/T13.count),c12=e12%T12.count,e11=Math.floor(e12/T12.count);
  return{v14,v13,id9,e,c14,c15,codes:base.states[id9].concat([64+Math.floor(e11/4),64+e11%4,T12.offset+c12,T13.offset+c13,T14.offset+c14,T15.offset+c15])};
 }
 const states=skeleton.initialHistory.states.map(a=>a.slice()),inputs=skeleton.initialHistory.inputs.map(a=>a.slice()),outputs=[11,11,0,0,0,0,0];
 if(JSON.stringify(states.at(-1))!==JSON.stringify(decodeVertex(skeleton.seed.vertex).codes))throw Error("guarded prefix endpoint binding");
 for(const z of skeleton.zeroSteps){
  const d=decodeVertex(z.from),[next9,ins]=base.outgoing[d.id9][z.baseEdge],a=extra.table[d.e][ins[8]][z.extraChoice],ix13=index13.index(next9*extra.count+a[0]);if(ix13<0)throw Error("13 projection");
  const t=T14.table[d.c14][a[4]][z.fourteenChoice],ix14=index14.index(ix13*T14.count+t.next);if(ix14<0)throw Error("14 projection");
  const u=T15.table[d.c15][t.input][z.fifteenChoice];if(ix14*T15.count+u.next!==z.to)throw Error("forward edge disagrees with reverse path");
  inputs.push(ins.concat(a.slice(1),[t.input,u.input]));states.push(decodeVertex(z.to).codes);outputs.push(0);
 }
 const cut=inputs.length;if(cut!==skeleton.m+2||states.length!==cut+1)throw Error("common cut");
 const rows=[],centres=[skeleton.terminalPath.oldestCentre.slice()];let middle=centres[0];
 for(let row=14;row>=0;row--){
  const half=inputs.map(a=>a[row]);rows.push(half.concat(middle,half.slice().reverse()));
  const next=transformShortCentre(states[cut][row],growth[row],middle);if(next===null)throw Error("centre carry mismatch at row "+row);middle=next;centres.push(middle);
 }
 rows.push(outputs.concat(middle,outputs.slice().reverse()));
 const oldest=rows[0],digits=new Array(oldest.length).fill(0);
 for(let i=0;i<Math.floor(oldest.length/2);i++){digits[oldest.length-1-i]=Math.min(9,oldest[i]);digits[i]=oldest[i]-digits[oldest.length-1-i];}
 if(oldest.length%2){const c=Math.floor(oldest.length/2);if(oldest[c]%2)throw Error("odd central column");digits[c]=oldest[c]/2;}
 if(digits.some(x=>!Number.isInteger(x)||x<0||x>9)||digits.at(-1)===0)throw Error("invalid canonical representative");
 const seed=digits.slice().reverse().join(""),reverse=s=>s.split("").reverse().join(""),numbers=[seed];let n=BigInt(seed);
 for(let step=0;step<16;step++){n+=BigInt(reverse(n.toString()));numbers.push(n.toString());}
 let checkedColumns=0;for(let step=0;step<16;step++){
  const ds=Array.from(numbers[step]).reverse().map(Number),q=ds.map((d,i)=>d+ds[ds.length-1-i]);if(JSON.stringify(q)!==JSON.stringify(rows[step]))throw Error("canonical columns at step "+step);checkedColumns+=q.length;
 }
 const firstPalindrome=numbers.findIndex(s=>s===reverse(s));if(firstPalindrome!==16)throw Error("unexpected first palindrome "+firstPalindrome);
 const widths=rows.map(r=>r.length),computedGrowth=[];
 for(let row=1;row<16;row++)computedGrowth.push(widths[15-row+1]-widths[15-row]);
 if(JSON.stringify(computedGrowth)!==JSON.stringify(growth))throw Error("growth vector");
 const target=[11,11].concat(Array(skeleton.m).fill(0),[11,11,11,0,11,11,11],Array(skeleton.m).fill(0),[11,11]);
 if(JSON.stringify(rows[15])!==JSON.stringify(target))throw Error("current forced word");
 return{status:"COMPUTATIONAL_ORDINARY_WITNESS_LEAN_PENDING",branch:""+extra.p+extra.q+T14.h+T15.h,m:skeleton.m,growth,commonCut:cut,trueOldestMidpoint:Math.floor(oldest.length/2),oldestCentre:skeleton.terminalPath.oldestCentre,states,inputs,outputs,centres,rows,widths,seed,numbers,firstPalindrome,checkedColumns,ordinaryOrbitStepForRow:"row r in inverse order is numbers[15-r] for r=0..15; rows[] here is in ordinary chronological order",p196:"Not seed196; no P196 resolution."};
}
