function independentEighthColumns(leftRows,badTriples){
  const ten=10n;
  const normal=(xs,inlet)=>{
    let carry=BigInt(inlet),digits=[];
    for(const x of xs){const total=BigInt(x)+carry;digits.push(total%ten);carry=total/ten;}
    return {digits,carry};
  };
  const frame=t=>{
    const row=leftRows[t%8].map(BigInt),cut=Math.floor((t+3)/4),rev=[...row].reverse();
    const lowCycle=normal([...row,...row],0n).carry;
    const low=normal(row.slice(0,cut%20),lowCycle).carry;
    const j=cut+19;
    const highCycle=normal([...rev,...rev],0n).carry;
    const upper=normal(row.slice((j+1)%20).reverse(),highCycle).carry;
    return {low,previousHighDigit:(row[j%20]+upper)%ten,shift:t%2===0,drop:t%4===0?1:0};
  };
  const frames=Array.from({length:25},(_,t)=>frame(t));
  const step=(t,source,inlet)=>{
    const f=frames[t],low=normal(source,f.low).digits;
    const high=normal([...source].reverse(),inlet).digits.reverse();
    const raw=low.map((v,i)=>v+(f.shift?(i===0?f.previousHighDigit:high[i-1]):high[i]));
    return raw.slice(f.drop).map(Number);
  };
  const starts=(q,head)=>head.every((n,i)=>q[i]===n);
  const gate=(next,q,w)=>{
    if(next===6)return starts(q,w===6?[15,0,17,12]:[15,0,17,14]);
    if(next===7)return starts(q,w===6?[10,6,8,11]:[10,6,8,13]);
    if(next===8)return starts(q,w===6?[1,13,17,2]:[1,13,17,6]);
    if(next===9)return starts(q,w===6?[5,12,10]:[5,12,14]);
    if(next===10)return starts(q,w===6?[11,5,1]:[11,5,10]);
    if(next===11)return starts(q,[1,7,6])&&q[3]<=7;
    if(next===12)return starts(q,[3,14,12]);
    if(next===13)return starts(q,[8,8]);
    if(next===14)return starts(q,[17,16]);
    if(next===15)return starts(q,[8,15]);
    if(next===16)return starts(q,[17,11]);
    if(next===17)return starts(q,[10]);
    if(next===18)return starts(q,[1]);
    if(next===19)return starts(q,[6,7,9])||starts(q,[6,7,14]);
    if(next===20)return starts(q,[12,15,9]);
    if(next===21)return starts(q,[9,5]);
    if(next===22)return starts(q,[18,11]);
    if(next===23)return starts(q,[16,11]);
    if(next===24)return starts(q,[14,3]);
    if(next===25)return starts(q,[8,12,10])||starts(q,[8,12,14]);
    throw Error("Ungated phase "+next);
  };
  const zero=()=>Array(badTriples.length).fill(0n);
  let states=[];
  for(let i=0;i<badTriples.length;i++){
    const [w,x,y]=badTriples[i];
    for(let z=0;z<19;z++)for(let r=0;r<19;r++){
      const mass=zero();mass[i]=1n;
      states.push({row:[7,10,8,w,x,y,z,r],w,mass,witnesses:{[i]:{initial:[7,10,8,w,x,y,z,r],cuts:[]}}});
    }
  }
  const windows=[],stageRecords=[];
  let checkedTransitions=0,rangeFailure=0,lengthFailure=0;
  for(const start of [5,9,13,17,21]){
    const out=new Map(),passingMass=zero(),passingPerInput=zero();
    let assignments=0,passingAssignments=0;
    for(const s of states)for(let bits=0;bits<16;bits++){
      assignments++;
      let q=s.row,w=s.w;const cuts=[];let alive=true;
      for(let j=0;j<4;j++){
        const cut=(bits>>j)&1;cuts.push(cut);
        const beforeLength=q.length;
        q=step(start+j,q,cut);checkedTransitions++;
        if(q.some(x=>x<0||x>18||!Number.isInteger(x)))rangeFailure++;
        if(q.length!==beforeLength-frames[start+j].drop)lengthFailure++;
        if(!gate(start+j+1,q,w)){alive=false;break;}
      }
      if(!alive)continue;
      passingAssignments++;
      const key=q.join(",");
      let dest=out.get(key);
      if(!dest){dest={row:q,w:start<9?w:null,mass:zero(),witnesses:{}};out.set(key,dest);}
      if(start<9&&dest.w!==w)throw Error("Future gate branch was lost");
      for(let i=0;i<badTriples.length;i++)if(s.mass[i]){
        dest.mass[i]+=s.mass[i];passingMass[i]+=s.mass[i];passingPerInput[i]++;
        if(!dest.witnesses[i])dest.witnesses[i]={initial:s.witnesses[i].initial,cuts:[...s.witnesses[i].cuts,...cuts]};
      }
    }
    const next=[...out.values()].sort((a,b)=>{
      for(let i=0;i<Math.min(a.row.length,b.row.length);i++){if(a.row[i]!==b.row[i])return a.row[i]-b.row[i];}
      return a.row.length-b.row.length;
    });
    windows.push({start,end:start+4,input_states:states.length,independent_four_bit_assignments:assignments,passing_window_assignments:passingAssignments,output_states:next.length,output_width:8-(start-1)/4,full_history_counts_by_bad_triple:passingMass.map(String),passing_state_bit_pairs_by_bad_triple:passingPerInput.map(String)});
    stageRecords.push({phase:start+4,rows:next.map(s=>({row:s.row,mass:s.mass.map(String),representative_witnesses:s.witnesses})),qualification:"Rows are the complete deduplicated state set; every origin count is retained. Witnesses illustrate one valid history per origin and are not substituted for the complete state set or counts."});
    states=next;
  }
  const ports=frames.slice(5).map((f,i)=>({phase:i+5,low:Number(f.low),previousHighDigit:Number(f.previousHighDigit),shift:f.shift,drop:f.drop}));
  const periodic=[];
  for(const base of [0,80,160])for(let t=5;t<25;t++){
    const f=frame(base+t),g=frames[t];
    periodic.push({base,phase:t,equal:f.low===g.low&&f.previousHighDigit===g.previousHighDigit&&f.shift===g.shift&&f.drop===g.drop});
  }
  return {schema:"P196_INDEPENDENT_EIGHTH_COLUMN_ARITHMETIC_V1",bad_triples:badTriples,initial_prefix:"[7,10,8,w,x,y,z,r]",z_domain:[0,18],r_domain:[0,18],free_inlet_count:20,initial_states:9*19*19,complete_unfiltered_assignments:String(9n*19n*19n*(2n**20n)),arithmetic:"BigInt nonnegative decimal quotients/remainders, rebuilt directly from Spec.norm/leftLow/leftHighDigit and ExceptionalPrefix.partialRaw; no Root checker or certificate was called.",windows,seams:stageRecords,final_survivors:states.length,transition_count:checkedTransitions,range_failures:rangeFailure,length_failures:lengthFailure,relative_base_ports:ports,base_periodicity:periodic,scope:"Conditional finite obstruction with exactly the specified20 independent cuts and accepted prefix gates. This does not prove a generic caps-only width8 bound or construct any Actual adapter.",execution:{independent_js_arithmetic:true,root_checker:false,lean:false,accepted_source:false,provider:false,native:false}};
}
