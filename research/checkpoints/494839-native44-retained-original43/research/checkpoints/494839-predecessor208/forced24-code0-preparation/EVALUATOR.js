function evaluateFreshForced24Code0To25(input, treeInput, limits) {
  "use strict";
  const started=Date.now(), traces=[], missing=[];
  const counts={obligations:0,gate_true:0,edge_true:0,guard_true:0,
    antecedent_true:0,covered:0,missing:0,gate_rejected:0,
    edge_rejected_after_gate:0,guard_rejected_after_gate_edge:0};
  function require(value,label){if(!value)throw Error(label);}
  require(input.schema==="p196-fresh-forced24-code0-to25-fixed-implication-input-v1","input schema");
  require(treeInput.schema==="p196-fresh-residual24-to25-exact-tree-input-v1","tree schema");
  require(input.scope.phase===24&&input.scope.target_phase===25&&
    input.scope.current_remaining_code===0&&
    JSON.stringify(input.scope.original_packed_codes)===JSON.stringify([0,1,2,3])&&input.scope.required_bit===0&&
    input.scope.source_rows===4504&&input.scope.complete_obligations===9008,
    "fixed scope");
  require(input.source_rows.length===4504&&limits.max_obligations===9008&&
    limits.wall_ms===15000&&limits.max_output_bytes===33554432,"fixed limits");
  require(input.left_rows.length===8&&input.left_rows.every(r=>r.length===20),
    "exact leftRows shape");
  const getD=(xs,i,fallback=0)=>i<xs.length?xs[i]:fallback;
  const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  const natSub=(a,b)=>Math.max(0,a-b);
  const trimLast=q=>q.slice(0,natSub(q.length,1));
  const leftRow=t=>getD(input.left_rows,t%8,[]);
  const clock=t=>t%2===0?1:0;
  const advance=t=>t%4===0?1:0;
  const cut=t=>Math.floor((t+3)/4);
  function norm(xs,inward) {
    let carry=inward; const digits=[];
    for(const x of xs){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);}
    return {digits,carry};
  }
  function leftLow(t,j) {
    const r=leftRow(t),c=norm(r.concat(r),0).carry;
    return norm(r.slice(0,j%20),c).carry;
  }
  function leftHigh(t,j) {
    const r=leftRow(t),rev=r.slice().reverse();
    const c=norm(rev.concat(rev),0).carry;
    return norm(r.slice(j%20).reverse(),c).carry;
  }
  const leftHighDigit=(t,j)=>(getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
  function partialRaw(t,src,inward) {
    const low=norm(src,leftLow(t,cut(t))).digits;
    const high=norm(src.slice().reverse(),inward).digits.reverse();
    return src.map((_,i)=>getD(low,i)+(clock(t)===0?getD(high,i):
      i===0?leftHighDigit(t,cut(t)+19):getD(high,i-1)));
  }
  function partialEdge(t,src,dst,inward,raw) {
    const clauses={
      phase:t<240,nonempty:src.length>0,
      source_bounds:src.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),
      target_bounds:dst.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),
      inward_bound:inward<=1,
      exterior_high_exit:norm(src.slice().reverse(),inward).carry===leftHigh(t,cut(t)),
      moving_head:advance(t)!==1||getD(raw,0)===getD(leftRow((t+1)%240),cut(t)%20),
      exact_target:advance(t)===1?eq(raw.slice(1),dst):eq(raw,dst)
    };
    return {value:Object.values(clauses).every(Boolean),clauses};
  }
  function gateThree(required,q,eta) {
    const h14=Math.floor((getD(q,14)+eta)/10);
    const h13=Math.floor((getD(q,13)+h14)/10);
    const h12=Math.floor((getD(q,12)+h13)/10);
    return {value:h12===required,high_chain:[h12,h13,h14,eta]};
  }
  function headDomain(t) {
    if(t%80===25)return [6,8];
    if(t%80===26)return [12,17];
    if(t%80===27)return [9,14];
    if(t%80===45)return [4,9];
    return [getD(leftRow(t),cut(t)%20)];
  }
  function oneGuardEarly(s,q) {
    require(23<=s&&s<=27,"guard specialization domain");
    const old=trimLast(q);
    return headDomain(s).includes(getD(old,0))&&
      (s!==27||eq(old.slice(0,7),[14,13,6,4,6,5,2]));
  }
  const key=q=>q.reduce((a,x)=>19n*a+BigInt(x),0n);
  function contains(q,tree) {
    const queryKey=key(q);let node=tree;
    while(node!==null) {
      const value=node[1];
      if(eq(q,value))return true;
      node=queryKey<key(value)?node[0]:node[2];
    }
    return false;
  }
  function forestResults(q,names) {
    return names.map(name=>({leaf:name,value:contains(q,treeInput.trees[name].ast)}));
  }
  let outcome="COMPLETE", traceBytes=2;
  for(let sourceIndex=0;sourceIndex<input.source_rows.length;sourceIndex++){
    const source=input.source_rows[sourceIndex];
    require(source.length===15&&source.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),
      "source literal bound");
    for(const inward of [0,1]) {
      if(Date.now()-started>limits.wall_ms){outcome="WALL_LIMIT_PARTIAL";break;}
      if(traceBytes>=limits.max_output_bytes-131072){outcome="OUTPUT_LIMIT_PARTIAL";break;}
      require(counts.obligations<limits.max_obligations,"obligation cap");
      const gate=gateThree(0,source,inward);
      const raw=partialRaw(24,source,inward),target=raw.slice(advance(24));
      const edge=partialEdge(24,source,target,inward,raw);
      const twoPrefix=trimLast(target),onePrefix=trimLast(twoPrefix);
      const guard=oneGuardEarly(25,onePrefix);
      const one=forestResults(onePrefix,treeInput.forest_order.one);
      const two=forestResults(twoPrefix,treeInput.forest_order.two);
      const three=forestResults(target,treeInput.forest_order.three);
      const membership={one:one.some(x=>x.value),two:two.some(x=>x.value),
        three:three.some(x=>x.value)};
      const antecedent=gate.value&&edge.value&&guard;
      const covered=membership.one||membership.two||membership.three;
      const implication=!antecedent||covered;
      const trace={ordinal:counts.obligations,source_index:sourceIndex,source,inward,
        gate,raw,target,edge,one_prefix:onePrefix,two_prefix:twoPrefix,
        target_guard:guard,one_checks:one,two_checks:two,three_checks:three,
        membership,antecedent,implication};
      const traceLength=JSON.stringify(trace).length;
      require(traceLength<65536,"single ASCII trace exceeds reserved bound");
      traceBytes+=traceLength+1;
      traces.push(trace);counts.obligations++;
      if(gate.value)counts.gate_true++;
      if(edge.value)counts.edge_true++;
      if(guard)counts.guard_true++;
      if(!gate.value)counts.gate_rejected++;
      else if(!edge.value)counts.edge_rejected_after_gate++;
      else if(!guard)counts.guard_rejected_after_gate_edge++;
      if(antecedent){counts.antecedent_true++;if(covered)counts.covered++;}
      if(!implication){counts.missing++;missing.push(trace);}
    }
    if(outcome!=="COMPLETE")break;
  }
  return {schema:"p196-fresh-forced24-code0-to25-fixed-implication-result-v1",
    outcome,scope:input.scope,counts,claim_holds:outcome==="COMPLETE"?missing.length===0:null,
    traces,missing_target_ordinals:missing.map(trace=>trace.ordinal),
    missing_target_encoding:"Each ordinal selects its complete source/inlet/raw/target/gate/edge/guard/forest witness from traces; no witness is discarded.",
    trace_bytes:traceBytes,elapsed_ms:Date.now()-started,
    qualification:"Only this fixed4504-source forced24-code0-to25 implication was evaluated. A true edge with a missing target does not establish an actual cap or a global root result.",
    old_4238_attempt_read:false,old_1512_projection_repeated:false,
    recursive_search_calls:0,native_invocations:0};
}
