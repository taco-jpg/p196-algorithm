function reviewFixed224FinalControl(E,H) {
  const d=E.docs,checks=[];
  const same=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  function c(id,pass,evidence){checks.push({id,pass:!!pass,evidence});}
  function edit(s,positions,from,to){for(const i of positions.slice().sort((a,b)=>b-a)){if(s.slice(i,i+from.length)!==from)throw Error("Wrong exact edit slice");s=s.slice(0,i)+to+s.slice(i+from.length);}return s;}
  function inverse(id,inv,oldText,newText){
    c(id+"/old",same(H.pin(oldText),inv.old),inv.old);
    let s=oldText;
    inv.operations.forEach((o,i)=>{
      c(id+"/"+i+"/before",same(H.pin(s),o.before_whole),o.before_whole);
      const n=edit(s,o.before_positions,o.before,o.after);
      c(id+"/"+i+"/after",same(H.pin(n),o.after_whole),o.after_whole);
      c(id+"/"+i+"/inverse",edit(n,o.after_positions,o.after,o.before)===s,o.label);s=n;
    });
    c(id+"/whole",s===newText&&same(H.pin(s),inv.current),inv.current);
    for(const o of inv.operations.slice().reverse())s=edit(s,o.after_positions,o.after,o.before);
    c(id+"/reverse-whole",s===oldText,inv.old);
  }
  const old=d["RUN_ONCE.js"],now=d["RUN_ONCE02.js"],t=now.text;
  inverse("single-region",d["FINAL_BYTE_GATE_INVERSE.json"].value,old.text,t);
  inverse("full-predecessor",d["DRIVER_WHOLE_INVERSE02.json"].value,E.baselineDriver.text,t);
  c("final-raw-byte-gate",t.includes("const withinByteBound=resultPin.bytes<=boundary.value.limits.max_output_bytes;"),now.pin);
  c("gate-after-full-retention",t.indexOf('store("fixed224_original_result",{text:serialized')<t.indexOf("const withinByteBound="),"Raw retained before gate");
  c("both-adoption-conditions",t.includes('adoptable:withinBound&&withinByteBound&&produced.status==="COMPLETE"'),"Wall, LF-inclusive bytes and complete status required");
  c("oversize-status",t.includes('const status=!withinByteBound?"FINALIZATION_OUTPUT_LIMIT_UNADOPTED":'),"Oversized raw is unadopted");
  c("raw-byte-receipt",t.includes("final_output_bytes:resultPin.bytes,max_output_bytes:boundary.value.limits.max_output_bytes")&&t.includes("within_final_output_bound:withinByteBound,within_wall_bound:withinBound"),"Exact output bytes and both bounds retained");
  c("single-call",(t.match(/produced=fn\(/g)||[]).length===1,"No second subject invocation");
  const protocol=d["SINGLE_CALL_PROTOCOL02.json"].value;
  c("protocol-current-driver",same(protocol.required_stores.fixed224_query_driver.source,now.pin),protocol.required_stores.fixed224_query_driver.source);
  c("protocol-boundary",same(protocol.required_stores.fixed224_query_boundary.source,d["BOUNDARY.json"].pin),d["BOUNDARY.json"].pin);
  c("protocol-permanent-consumption",JSON.stringify(protocol).includes("A shared-runtime reset does not authorize another call."),"External consumed history is required after reset");
  const cur=d["AUTHOR_INDEX02.json"].value.files,prev=d["AUTHOR_INDEX.json"].value.files,byPath=new Map(cur.map(f=>[f.path,f]));
  c("author-current-count",cur.length===200&&byPath.size===200,{paths:cur.length});
  for(const f of prev)c("history/"+f.path,same(byPath.get("history/f892/"+f.path),f),f);
  c("history-original-index",same(byPath.get("history/f892/INDEX.json"),d["AUTHOR_INDEX.json"].pin),d["AUTHOR_INDEX.json"].pin);
  for(const [path,key] of [["RUN_ONCE.js","RUN_ONCE02.js"],["PROGRAM.js","PROGRAM.js"],["BOUNDARY.json","BOUNDARY.json"],["COMPLETE_API.json","COMPLETE_API.json"],["DRIVER_WHOLE_INVERSE.json","DRIVER_WHOLE_INVERSE02.json"],["SINGLE_CALL_PROTOCOL.json","SINGLE_CALL_PROTOCOL02.json"]])c("author-current/"+path,same(byPath.get(path),d[key].pin),d[key].pin);
  const hist=d["FINALIZED_BYTE_GATE_HISTORY.json"].value;
  c("unknown-handoff-preserved",hist.old_handoff.status==="CREATE_OUTCOME_UNKNOWN_READBACK_UNAVAILABLE"&&hist.old_handoff.repeated_creation===false&&hist.old_handoff.expected.git_blob==="5b48acc08cc05646d819a8366d1b22f1e33d608e",hist.old_handoff.expected);
  c("original-comparison-exactly-one-finding",E.base.value.counts.failed===1&&E.base.value.failures[0].id==="raw-LF-byte-limit",E.base.pin);
  c("reserve-bound-pass",E.budget.value.status==="PASS"&&E.budget.value.bounds.headroom===1474843,E.budget.pin);
  return {schema:"p196-fixed224-independent-final-control-delta-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,failures:checks.filter(x=>!x.pass),current_driver:now.pin,original_defect_comparison:E.base.pin,closed_finding:"raw-LF-byte-limit",qualification:{original_evaluator_invocations:0,predicate_evaluations:0,native_invocations:0,cache_replays:0,scope_changes:0}};
}

