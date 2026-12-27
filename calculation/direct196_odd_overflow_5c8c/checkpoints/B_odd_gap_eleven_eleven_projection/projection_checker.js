function elevenInitial(graph,makeNine){
 const E=makeNine({states:100000,arcs:1000000,choices:2000000}),growth=E.growth.concat([0,0]),layers=[];
 let states=[{codes:E.initial.concat([0,0]),weight:"1",inputs:[],history:[E.initial.concat([0,0])]}];
 for(const y of[11,11,0,0,0,0]){const next=new Map();let arcs=0;
  for(const s of states){const ins=[],codes=[];
   function visit(j,z){if(j===11){arcs++;const key=codes.join(","),old=next.get(key);if(old)old.weight=(BigInt(old.weight)+BigInt(s.weight)).toString();else next.set(key,{codes:codes.slice(),weight:s.weight,inputs:s.inputs.concat([ins.slice()]),history:s.history.concat([codes.slice()])});return;}
    for(const[x,c]of E.choices(s.codes[j],growth[j],z)){ins.push(x);codes.push(c);visit(j+1,x);ins.pop();codes.pop();}
   }visit(0,y);
  }states=[...next.values()];layers.push({y,states:states.length,arcs,weight:states.reduce((a,s)=>a+BigInt(s.weight),0n).toString()});
 }
 const ids=new Map(graph.seeds.map(([id])=>[graph.states[id].join(","),id])),selected=states.filter(s=>ids.has(s.codes.slice(0,9).join(","))).map(s=>({...s,vertex:16*ids.get(s.codes.slice(0,9).join(","))+4*(s.codes[9]-64)+s.codes[10]-64}));
 return{growth,layers,selected,unfilteredFinalStates:states.length,stats:E.stats,complete:true};
}

function neutralTwoTable(makeNine){
 const E=makeNine({states:100000,arcs:1000000,choices:2000000}),table=[];
 for(let e=0;e<16;e++){const c0=64+Math.floor(e/4),c1=64+e%4,row=[];for(let y=0;y<=18;y++){const out=[];for(const[x,a]of E.choices(c0,0,y))for(const[z,b]of E.choices(c1,0,x))out.push({extra:4*(a-64)+b-64,inputs:[x,z]});row.push(out);}table.push(row);}
 return{table,stats:E.stats};
}

function neutralElevenClosure(base,initial,table,terminal){
 const queue=[],parents=new Map(),seedWeights=new Map();
 initial.selected.forEach((s,i)=>{if(!parents.has(s.vertex)){parents.set(s.vertex,{seed:i});queue.push(s.vertex);}seedWeights.set(s.vertex,(seedWeights.get(s.vertex)||0n)+BigInt(s.weight));});
 let arcs=0;
 for(let pos=0;pos<queue.length;pos++){const v=queue[pos],id=Math.floor(v/16),e=v%16;
  base.outgoing[id].forEach(([to,ins],edge)=>{table[e][ins[8]].forEach((z,choice)=>{arcs++;const w=to*16+z.extra;if(!parents.has(w)){parents.set(w,{from:v,edge,choice});queue.push(w);}});});
 }
 const terminalBase=new Map(base.terminals.map(([id])=>[id,terminal.paths.map((p,i)=>({p,i})).filter(z=>z.p.start.join(",")===base.states[id].join(","))])),acceptance=[];
 for(const v of queue){const id=Math.floor(v/16),e=v%16,paths=[];
  for(const{p,i}of terminalBase.get(id)||[])table[e][p.firstInputs[8]].forEach((a,firstChoice)=>table[a.extra][p.secondInputs[8]].forEach((b,secondChoice)=>{if([0,3,12,15].includes(b.extra))paths.push({terminalPath:i,firstChoice,secondChoice});}));
  if(paths.length)acceptance.push({vertex:v,paths});
 }
 return{vertices:queue,parents:[...parents],seeds:[...seedWeights].map(([id,w])=>[id,w.toString()]),arcs,acceptance,complete:true,ambientBound:base.states.length*16};
}

function neutralElevenCounts(base,closure,table,lastM=40){
 let weights=new Map(closure.seeds.map(([i,w])=>[i,BigInt(w)])),term=new Map(closure.acceptance.map(x=>[x.vertex,BigInt(x.paths.length)])),counts=[],sets=[];
 for(let m=4;m<=lastM;m++){const set=[...weights.keys()].sort((a,b)=>a-b);let total=0n,accept=0n;for(const[id,w]of weights){total+=w;accept+=w*(term.get(id)||0n);}counts.push({m,states:set.length,weight:total.toString(),accept:accept.toString()});sets.push(set);
  const next=new Map();for(const[v,w]of weights){const id=Math.floor(v/16),e=v%16;for(const[to,ins]of base.outgoing[id])for(const z of table[e][ins[8]]){const target=to*16+z.extra;next.set(target,(next.get(target)||0n)+w);}}weights=next;
 }
 const periods=[];for(let j=0;j+3<sets.length;j++)if(JSON.stringify(sets[j])===JSON.stringify(sets[j+2])&&JSON.stringify(sets[j+1])===JSON.stringify(sets[j+3])){periods.push({fromM:j+4,period:2,odd:sets[j].length,even:sets[j+1].length});break;}
 return{counts,sets,periods};
}

function neutralElevenCoaccessible(base,closure,table) {
 const seen=new Set(closure.vertices),rev=new Map(closure.vertices.map(v=>[v,[]]));
 for(const v of closure.vertices){const id=Math.floor(v/16),e=v%16;base.outgoing[id].forEach(([to,ins],edge)=>table[e][ins[8]].forEach((z,choice)=>{const w=to*16+z.extra;if(!seen.has(w))throw Error("closure");rev.get(w).push({from:v,edge,choice});}));}
 const queue=closure.acceptance.map(x=>x.vertex),toAccept=new Map(queue.map((v,i)=>[v,{terminal:i}]));
 for(let pos=0;pos<queue.length;pos++)for(const p of rev.get(queue[pos]))if(!toAccept.has(p.from)){toAccept.set(p.from,{to:queue[pos],edge:p.edge,choice:p.choice});queue.push(p.from);}
 const good=new Set(queue),productiveSeeds=closure.seeds.filter(([v])=>good.has(v));
 const colours=new Map(),at=new Map();let loop=null;
 function dfs(start){const frames=[{v:start,edges:null,index:0,incoming:null}];colours.set(start,1);at.set(start,0);
  while(frames.length&&!loop){const f=frames[frames.length-1];if(f.edges===null){const es=[],id=Math.floor(f.v/16),e=f.v%16;base.outgoing[id].forEach(([to,ins],edge)=>table[e][ins[8]].forEach((z,choice)=>{const w=to*16+z.extra;if(good.has(w))es.push({from:f.v,to:w,edge,choice});}));f.edges=es;}
   if(f.index===f.edges.length){colours.set(f.v,2);at.delete(f.v);frames.pop();continue;}
   const z=f.edges[f.index++];if(colours.get(z.to)===1){const j=at.get(z.to);loop={start:z.to,steps:frames.slice(j+1).map(s=>s.incoming).concat([z])};break;}
   if(!colours.has(z.to)){colours.set(z.to,1);at.set(z.to,frames.length);frames.push({v:z.to,edges:null,index:0,incoming:z});}
  }
 }
 for(const[v]of productiveSeeds){if(!colours.has(v))dfs(v);if(loop)break;}
 return{vertices:queue,productiveSeeds,toAccept:[...toAccept],loop,complete:true};
}

function packSortedSet(xs){const sorted=[...xs].sort((a,b)=>a-b),runs=[];let prev=0,last=null,count=0;for(const x of sorted){const d=x-prev;prev=x;if(d===last)count++;else{if(last!==null)runs.push([last,count]);last=d;count=1;}}if(last!==null)runs.push([last,count]);return{size:sorted.length,runs};}
function unpackSortedSet(p){const out=[];let n=0;for(const[d,k]of p.runs)for(let i=0;i<k;i++){n+=d;out.push(n);}if(out.length!==p.size)throw Error("set size");return out;}

function realizeElevenPump(skeleton,base,table,terminal,k=0){
 const states=skeleton.seed.history.map(x=>x.slice()),inputs=skeleton.seed.inputs.map(x=>x.slice()),outputs=[11,11,0,0,0,0];
 const add=z=>{const[to,ins]=base.outgoing[Math.floor(z.from/16)][z.edge],a=table[z.from%16][ins[8]][z.choice];if(to*16+a.extra!==z.to)throw Error("bad edge");inputs.push(ins.concat(a.inputs));states.push(base.states[to].concat([64+Math.floor(a.extra/4),64+a.extra%4]));outputs.push(0);};
 skeleton.zeroPrefix.forEach(add);for(let j=0;j<k;j++)skeleton.zeroLoop.forEach(add);skeleton.zeroSuffix.forEach(add);
 const p=terminal.paths[skeleton.terminalChoice.terminalPath],last=states[states.length-1],e=4*(last[9]-64)+last[10]-64,a=table[e][p.firstInputs[8]][skeleton.terminalChoice.firstChoice],b=table[a.extra][p.secondInputs[8]][skeleton.terminalChoice.secondChoice];
 inputs.push(p.firstInputs.concat(a.inputs),p.secondInputs.concat(b.inputs));states.push(p.middle.concat([64+Math.floor(a.extra/4),64+a.extra%4]),p.next.concat([64+Math.floor(b.extra/4),64+b.extra%4]));outputs.push(11,11);
 const decode=(c,h)=>{const v=c%64;return[h,Math.floor((v%4)/2),v%2,Math.floor(v/4)-1,c>=64];};
 let middle=[],rows=[],centres=[[]],end=states[states.length-1];
 for(let j=10;j>=0;j--){const half=inputs.map(x=>x[j]);rows.push(half.concat(middle,half.slice().reverse()));const s=decode(end[j],skeleton.growth[j]),ds=[];let c=s[1];for(const q of middle){ds.push((q+c)%10);c=Math.floor((q+c)/10);}if(c!==s[2])throw Error("centre");if(s[0]===1)ds.push(Math.max(0,s[3]));middle=ds.map((x,i)=>x+ds[ds.length-1-i]);centres.push(middle);}
 rows.push(outputs.concat(middle,outputs.slice().reverse()));
 const q=rows[0],digits=new Array(q.length).fill(0);for(let i=0;i<Math.floor(q.length/2);i++){digits[q.length-1-i]=Math.min(9,q[i]);digits[i]=q[i]-digits[q.length-1-i];}if(q.length%2)digits[Math.floor(q.length/2)]=q[Math.floor(q.length/2)]/2;
 const seed=digits.slice().reverse().join(""),reverse=s=>s.split("").reverse().join(""),numbers=[seed];let n=BigInt(seed);for(let j=0;j<12;j++){n+=BigInt(reverse(n.toString()));numbers.push(n.toString());}
 for(let j=0;j<rows.length;j++){const ds=Array.from(numbers[j]).reverse().map(Number),col=ds.map((d,i)=>d+ds[ds.length-1-i]);if(JSON.stringify(col)!==JSON.stringify(rows[j]))throw Error("ordinary columns");}
 return{k,m:skeleton.baseM+skeleton.period*k,growth:skeleton.growth,states,inputs,outputs,centres,rows,seed,numbers,firstPalindrome:numbers.findIndex(x=>x===reverse(x))};
}
