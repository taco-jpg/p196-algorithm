function applyStoredDelta(B,bits,record){
 const p=expandTwelveDelta(record);let v=0,n=0;for(const[d,k]of p.deltaRuns)for(let i=0;i<k;i++){v+=d;bits[v>>3]^=1<<(v&7);n++;}if(n!==p.changes)throw Error("delta cardinality");
}
function reconstructThirteenFrontier(p,m,progress,readDelta){
 const B=makeTwelveBitTools(),bits=new Uint8Array(progress.evenHex.length/2);let target=m;if(m>progress.lastM){if(!progress.complete)throw Error("unsaved length");target=progress.period.fromM+(m-progress.period.fromM)%2;}
 for(let j=target%2===0?4:5;j<=target;j+=2)applyStoredDelta(B,bits,JSON.parse(readDelta(p,j)));
 return bits;
}
function thirteenReverseExtra(extra){
 const R=Array.from({length:19},()=>Array.from({length:extra.count},()=>[]));
 for(let e=0;e<extra.count;e++)for(let y=0;y<19;y++)extra.table[e][y].forEach((z,choice)=>R[y][z[0]].push({extra:e,choice}));
 return R;
}
function thirteenPrefixTo(base,extra,initial,progress,m,vertex,readDelta){
 const B=makeTwelveBitTools(),R=thirteenReverseExtra(extra),frontiers={};
 frontiers[m%2]=reconstructThirteenFrontier(extra.p,m,progress,readDelta);
 frontiers[(m-1)%2]=reconstructThirteenFrontier(extra.p,m-1,progress,readDelta);
 if(!B.has(frontiers[m%2],vertex))throw Error("target not reached");
 const reversed=[];let current=vertex;
 for(let depth=m;depth>4;depth--){const id=Math.floor(current/extra.count),e=current%extra.count,prior=frontiers[(depth-1)%2];let selected=null;
  outer:for(const arc of base.incoming[id])for(const z of R[arc.input][e]){const v=arc.from*extra.count+z.extra;if(B.has(prior,v)){selected={from:v,to:current,baseEdge:arc.edge,extraChoice:z.choice};break outer;}}
  if(!selected)throw Error("missing predecessor at"+depth);reversed.push(selected);current=selected.from;
  if(depth<=progress.lastM)applyStoredDelta(B,frontiers[depth%2],JSON.parse(readDelta(extra.p,depth)));else frontiers[depth%2]=reconstructThirteenFrontier(extra.p,depth-2,progress,readDelta);
 }
 const seed=initial.selected.find(s=>s.vertex===current);if(!seed)throw Error("missing seed");
 return{m,vertex,seed,zeroSteps:reversed.reverse()};
}


function realizeThirteen(base,extra,skeleton,neutral,T12,T13,acc11,acc12,acc13,terminal){
 const count13=T13.count,count12=T12.count,growth=[0,0,0,1,1,0,0,0,1,0,0,T12.h,T13.h];
 const codes=v=>{const id=Math.floor(v/extra.count),e=v%extra.count,c13=e%count13,e12=Math.floor(e/count13),c12=e12%count12,e11=Math.floor(e12/count12);return base.states[id].concat([64+Math.floor(e11/4),64+e11%4,T12.offset+c12,T13.offset+c13]);};
 const states=skeleton.seed.history.map(a=>a.slice()),inputs=skeleton.seed.inputs.map(a=>a.slice()),outputs=[11,11,0,0,0,0];
 for(const z of skeleton.zeroSteps){const id=Math.floor(z.from/extra.count),e=z.from%extra.count,[to,ins]=base.outgoing[id][z.baseEdge],a=extra.table[e][ins[8]][z.extraChoice];if(to*extra.count+a[0]!==z.to)throw Error("bad zero edge");inputs.push(ins.concat(a.slice(1)));states.push(codes(z.to));outputs.push(0);}
 const e13=acc13.entries.find(e=>e.vertex===skeleton.vertex),p13=e13.paths[skeleton.terminalIndex||0],v12=Math.floor(e13.vertex/count13),c13=e13.vertex%count13,e12=acc12.entries.find(e=>e.vertex===v12),p12=e12.paths[p13.twelvePath],v11=Math.floor(v12/count12),c12=v12%count12,e11=acc11.find(e=>e.vertex===v11),p11=e11.paths[p12.elevenTerminal],p=terminal.paths[p11.terminalPath];
 const a11=neutral[v11%16][p.firstInputs[8]][p11.firstChoice],b11=neutral[a11.extra][p.secondInputs[8]][p11.secondChoice],a12=T12.table[c12][a11.inputs[1]][p12.firstChoice],b12=T12.table[a12.next][b11.inputs[1]][p12.secondChoice],a13=T13.table[c13][a12.input][p13.firstChoice],b13=T13.table[a13.next][b12.input][p13.secondChoice];
 inputs.push(p.firstInputs.concat(a11.inputs,[a12.input,a13.input]),p.secondInputs.concat(b11.inputs,[b12.input,b13.input]));
 states.push(p.middle.concat([64+Math.floor(a11.extra/4),64+a11.extra%4,T12.offset+a12.next,T13.offset+a13.next]),p.next.concat([64+Math.floor(b11.extra/4),64+b11.extra%4,T12.offset+b12.next,T13.offset+b13.next]));outputs.push(11,11);
 const cut=inputs.length-1,cutStates=states[cut],decode=(c,h)=>[h,Math.floor(c%4/2),c%2,Math.floor(c%64/4)-1,c>=64],rows=[],centres=[[b13.input]];let middle=[b13.input];
 for(let j=12;j>=0;j--){const half=inputs.slice(0,cut).map(a=>a[j]);rows.push(half.concat(middle,half.slice().reverse()));const s=decode(cutStates[j],growth[j]),ds=[];let carry=s[1];for(const x of middle){ds.push((x+carry)%10);carry=Math.floor((x+carry)/10);}if(carry!==s[2])throw Error("bad centre");if(s[0])ds.push(Math.max(0,s[3]));middle=ds.map((x,i)=>x+ds[ds.length-1-i]);centres.push(middle);}
 const head=outputs.slice(0,cut);rows.push(head.concat(middle,head.slice().reverse()));
 const oldest=rows[0],digits=new Array(oldest.length).fill(0);for(let i=0;i<Math.floor(oldest.length/2);i++){digits[oldest.length-1-i]=Math.min(9,oldest[i]);digits[i]=oldest[i]-digits[oldest.length-1-i];}digits[Math.floor(oldest.length/2)]=oldest[Math.floor(oldest.length/2)]/2;
 const seed=digits.slice().reverse().join(""),reverse=s=>s.split("").reverse().join(""),numbers=[seed];let n=BigInt(seed);for(let j=0;j<14;j++){n+=BigInt(reverse(n.toString()));numbers.push(n.toString());}
 let checkedColumns=0;for(let j=0;j<rows.length;j++){const ds=Array.from(numbers[j]).reverse().map(Number),qs=ds.map((d,i)=>d+ds[ds.length-1-i]);if(JSON.stringify(qs)!==JSON.stringify(rows[j]))throw Error("ordinary columns "+j);checkedColumns+=qs.length;}
 return{p:T12.h,q:T13.h,m:skeleton.m,growth,cut,states,inputs,outputs,centres,rows,seed,numbers,firstPalindrome:numbers.findIndex(x=>x===reverse(x)),checkedColumns};
}
