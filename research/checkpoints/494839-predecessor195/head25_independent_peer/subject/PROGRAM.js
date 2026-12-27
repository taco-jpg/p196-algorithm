function freshResidualHead25Through27(input,retain) {
  "use strict";
  const started=Date.now();
  const ck=(value,message)=>{if(!value)throw Error(message);};
  ck(typeof retain==="function","RETENTION_CALLBACK_REQUIRED");
  ck(input.schema==="p196-fresh-residual-head25-through27-input-v1" &&
    input.source_phase===25 && input.terminal_phase===27 &&
    input.depth===12 && input.inlets.length===2 && input.inlets[0]===0 &&
    input.inlets[1]===1 && input.limits.max_pairs===6 &&
    input.limits.max_nodes===7 && input.limits.wall_ms===15000 &&
    input.limits.max_output_bytes===65536,"SCOPE_MISMATCH");
  ck(JSON.stringify(input.head25)==="[8,12,10,5,11,10,9,13,16,11,11,8]","SOURCE_HEAD");
  ck(input.left_rows.length===8 && input.left_rows.every(r=>
    r.length===20 && r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"LEFT_ROWS");
  const div = (a,b) => Math.floor(a/b);
  const getD = (a,i) => i < a.length ? a[i] : 0;
  const equal = (a,b) => a.length === b.length && a.every((x,i) => x === b[i]);
  const norm = (xs,c) => {
    const digits = [];
    for (const x of xs) { digits.push((x+c)%10); c = div(x+c,10); }
    return [digits,c];
  };
  const leftRow = t => input.left_rows[t%8];
  const clock = t => t%2 === 0 ? 1 : 0;
  const advance = t => t%4 === 0 ? 1 : 0;
  const cut = t => div(t+3,4);
  const leftLow = (t,j) => {
    const r = leftRow(t);
    const c = norm(r.concat(r),0)[1];
    return norm(r.slice(0,j%20),c)[1];
  };
  const leftHigh = (t,j) => {
    const r = leftRow(t), reverse = r.slice().reverse();
    const c = norm(reverse.concat(reverse),0)[1];
    return norm(r.slice(j%20).reverse(),c)[1];
  };
  const leftHighDigit = (t,j) => (getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
  const partialRaw = (t,src,inward) => {
    const low = norm(src,leftLow(t,cut(t)))[0];
    const high = norm(src.slice().reverse(),inward)[0].reverse();
    return src.map((_,i) => getD(low,i) +
      (clock(t) === 0 ? getD(high,i) :
        i === 0 ? leftHighDigit(t,cut(t)+19) : getD(high,i-1)));
  };
  const checkTime=()=>ck(Date.now()-started<=input.limits.wall_ms,"WALL_LIMIT");
  const result={schema:"p196-fresh-residual-head25-through27-result-v1",
    outcome:"IN_PROGRESS",scope:input.scope,origin:input.provenance,
    layers:[{phase:25,depth:12,rows:[input.head25.slice()]}],
    traces:[],pairs:0,node_count:1,elapsed_ms:0,
    filtering:"NONE: every source and both Fin2 inlets retained",
    native_invocations:0,old_4238_attempt_reads:0,replayed_originals:0};
  retain(result);
  for(let phase=25;phase<=26;phase++) {
    checkTime();
    const sources=result.layers[result.layers.length-1].rows;
    const next=[],seen=new Set();
    for(let source_index=0;source_index<sources.length;source_index++) {
      const source=sources[source_index];
      for(const inlet of input.inlets) {
        checkTime();ck(result.pairs<input.limits.max_pairs,"PAIR_LIMIT");
        const low_carry=leftLow(phase,cut(phase));
        const low=norm(source,low_carry);
        const high=norm(source.slice().reverse(),inlet);
        const raw=partialRaw(phase,source,inlet);
        const dropped=raw.slice(advance(phase));
        const target=dropped.slice(0,input.depth);
        ck(target.length===12 && target.every(x=>0<=x&&x<=18),"TARGET_SHAPE");
        result.traces.push({ordinal:result.pairs,phase,source_index,
          source:source.slice(),inlet,low_carry,low_digits:low[0],low_exit:low[1],
          high_digits:high[0].slice().reverse(),high_exit:high[1],
          raw,dropped,target});
        result.pairs++;
        const key=target.join(",");
        if(!seen.has(key)){seen.add(key);next.push(target);}
        retain(result);
      }
    }
    result.layers.push({phase:phase+1,depth:12,rows:next});
    result.node_count+=next.length;
    ck(result.node_count<=input.limits.max_nodes,"NODE_LIMIT");
    retain(result);
  }
  result.outcome="COMPLETE";result.elapsed_ms=Date.now()-started;
  checkTime();
  ck(JSON.stringify(result).length<=input.limits.max_output_bytes,"OUTPUT_LIMIT");
  retain(result);
  return result;
}
