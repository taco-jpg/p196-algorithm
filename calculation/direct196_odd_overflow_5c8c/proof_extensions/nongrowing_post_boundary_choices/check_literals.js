function checkNongrowingPostBoundary(row0, cycle, bridges) {
  const checks = [];
  function check(name, condition, detail) {
    checks.push({name, passed:!!condition, ...(detail===undefined?{}:{detail})});
    if (!condition) throw new Error(name);
  }
  function state(code) {
    return {overflow:0,low:Math.floor((code%4)/2),high:code%2,delay:-1,started:true};
  }
  function nextState(s,x,b) {
    return {overflow:s.overflow,low:Math.floor((x+s.low)/10),high:b,
      delay:s.overflow===0?-1:(x+b)%10,started:true};
  }
  function transition(s,x,t) {
    const n=nextState(s,x,t.high);
    return x<=18 && (s.started || x>0) && t.high<=1 &&
      Math.floor((x+t.high)/10)===s.high && JSON.stringify(t)===JSON.stringify(n);
  }
  function emit(s,x,b) {
    return s.overflow===0 ? (x+s.low)%10+(x+b)%10 :
      (x+s.low)%10+Math.max(0,s.delay);
  }
  const rows=[];
  let candidatePairs=0;
  const empty=[];
  check("row0_shape",row0.h===0&&row0.count===4&&row0.offset===64&&row0.table.length===4);
  for (let code=64;code<=67;code++) {
    const s=state(code), byOutput=[];
    for(let y=0;y<=18;y++) {
      const actual=[];
      for(let x=0;x<=18;x++)for(let b=0;b<=1;b++) {
        candidatePairs++;
        const t=nextState(s,x,b);
        if(transition(s,x,t)&&emit(s,x,b)===y)actual.push({input:x,next:2*t.low+t.high});
      }
      check("original_row_table_"+code+"_"+y,
        JSON.stringify(actual)===JSON.stringify(row0.table[code-64][y]));
      const isExtreme=code===66&&y===0||code===65&&y===18;
      check("exact_empty_iff_"+code+"_"+y,(actual.length===0)===isExtreme);
      if(actual.length===0)empty.push({code,output:y});
      if(y>=1&&y<=17)check("interior_original_witness_"+code+"_"+y,
        actual.length>0&&actual.every(a=>a.input<=18&&a.next>=0&&a.next<4));
      byOutput.push({output:y,choices:actual});
    }
    rows.push({code,state:s,outputs:byOutput});
  }
  check("candidate_domain",candidatePairs===2888);
  check("cycle_length",cycle.length===32);
  check("cycle_interior_outputs",cycle.every(y=>y>=1&&y<=17));
  check("four_saved_paths",bridges.length===4);
  const expected=[[64,64],[65,64],[66,67],[67,67]];
  let suppliedPoints=0;
  for(let p=0;p<bridges.length;p++) {
    const path=bridges[p];
    check("bridge_shape_"+p,path.inputs.length===32&&path.states.length===33&&
      path.from===expected[p][0]&&path.to===expected[p][1]&&
      path.states[0]===path.from&&path.states[32]===path.to);
    for(let i=0;i<32;i++) {
      const s=state(path.states[i]),t=state(path.states[i+1]),x=path.inputs[i];
      check("supplied_original_transition_"+p+"_"+i,transition(s,x,t)&&emit(s,x,t.high)===cycle[i]);
      suppliedPoints++;
    }
  }
  return {status:"SOURCE_ONLY_UNCOMPILED",scope:"76 original one-row queries and 128 supplied path points; no transfer graph or native execution",candidatePairs,rowQueries:76,suppliedPoints,empty,checks,passed:checks.length,failed:0,rows};
}
