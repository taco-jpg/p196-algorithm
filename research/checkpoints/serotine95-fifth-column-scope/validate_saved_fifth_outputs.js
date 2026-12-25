function validateSavedFifthOutputs(records, packed, summary, projection) {
  "use strict";
  const fail=x=>{throw new Error(x);};
  const get32=i=>(packed[i]|(packed[i+1]<<8)|(packed[i+2]<<16)|(packed[i+3]<<24))>>>0;
  if (String.fromCharCode(...packed.slice(0,8))!=="P196F5V1") fail("magic");
  const count=get32(8),stride=get32(12),clock=[0,1,0,1,0,0,1,0,0];
  if(stride!==14||packed.length!==16+count*stride||count!==summary.retained_extensions)fail("shape");
  const perPath=Array(268).fill(0),groups=new Map();
  let previous=-1,transitions=0,coefficientComparisons=0;
  for(let n=0;n<count;n++){
    const at=16+n*stride,id=get32(at);
    if(id<=previous||id>=268*19*512)fail("identity-order");
    previous=id;
    const p=Math.floor(id/(19*512)),rest=id%(19*512),initial=Math.floor(rest/512),code=rest%512;
    const row=records[p],ys=Array.from(packed.slice(at+4,at+14));
    if(ys.length!==10||ys[0]!==initial||ys.some(y=>y>18)||ys[9]>9)fail("fifth-range");
    for(let t=0;t<9;t++){
      const q=row.rows4[t].concat(ys[t]),cut=(code>>>t)&1;
      const high=[0,0,0,0,0,cut],low=[0,0,0,0,0,0];
      for(let j=4;j>=0;j--)high[j]=Math.floor((q[j]+high[j+1])/10);
      for(let j=0;j<5;j++)low[j+1]=Math.floor((q[j]+low[j])/10);
      if(high[0]!==clock[t]||high[4]!==row.high4[t]||
          low[3]!==row.low3[t]||low[4]!==row.low4[t])fail("saved-cut-binding");
      const out=clock[t]===0?
        q.map((x,j)=>(x+low[j])%10+(x+high[j+1])%10):
        [1+q[0]%10,...[1,2,3,4].map(j=>(q[j]+low[j])%10+(q[j-1]+high[j])%10)];
      const expected=row.rows4[t+1].concat(ys[t+1]);
      for(let j=0;j<5;j++){coefficientComparisons++;if(out[j]!==expected[j])fail("full-five-column-output");}
      transitions++;
    }
    if(row.rows4[9].concat(ys[9]).some(x=>x>9))fail("terminal-five-row");
    perPath[p]++;
    const tuple=[row.fourths[0],initial,row.fourths[6],ys[6]],key=tuple.join(",");
    if(!groups.has(key))groups.set(key,{tuple,count:0,witness_id:id});
    groups.get(key).count++;
  }
  if(JSON.stringify(perPath)!==JSON.stringify(summary.per_original_path_survivors))fail("path-counts");
  if(groups.size!==projection.length)fail("projection-size");
  for(const p of projection){
    const g=groups.get(p.tuple.join(","));
    if(!g||g.count!==p.count||g.witness_id!==p.witness.encoded_id)fail("projection-witness");
    const w=p.witness,id=(w.saved_path_index*19+w.initial_fifth)*512+w.new_boundary_code;
    if(id!==w.encoded_id)fail("witness-id");
    const recordIndex=(()=>{let a=0,b=count;while(a<b){const m=(a+b)>>>1,v=get32(16+m*stride);if(v<id)a=m+1;else b=m;}return a;})();
    const at=16+recordIndex*stride;
    if(get32(at)!==id||JSON.stringify(Array.from(packed.slice(at+4,at+14)))!==JSON.stringify(w.fifths))
      fail("witness-bytes");
    if(JSON.stringify(w.new_boundaries)!==JSON.stringify(Array.from({length:9},(_,t)=>(w.new_boundary_code>>>t)&1)))
      fail("witness-cuts");
  }
  return {
    status:"SAVED_OUTPUT_REPLAY_PASS_NOT_NEW_ENUMERATION",
    records:count,transitions,coefficient_comparisons:coefficientComparisons,
    complete_full_five_column_update:true,saved_path_and_cut_bindings:true,
    exact_projection_groups:groups.size,exact_witness_ids:true,
    repeated_full_assignment_evaluations:0,physical_realization_claimed:false,native_commands:0
  };
}
