function runSharedWordOnce(files, H, markStarted, retainRaw) {
 const programPin = {"git_blob":"acfc52d571ec4b0b4b7898bd62d7517b9082ac5b","bytes":11898,"sha256":"5c4f5db7bd36c3ab75ce520d3eed8a4adf40cbb74d55f9a052bc13aa49aee966"};
 const inputPin = {"git_blob":"0e7e24e248cf5d5ed1bd79b8f4f6109727ca1ee5","bytes":20752,"sha256":"9f61a58ada2c50b0e6a8b5d4a9ebf31a06e6be00c6f4f953e8adc1d51d7175f3"};
 const priorPin = {"git_blob":"74bd2a35fbf4e69b47bd238aa3f4a4a953ae2d72","bytes":822527,"sha256":"c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a"};
 const same = (a,b) => a.git_blob===b.git_blob && a.bytes===b.bytes && a.sha256===b.sha256;
 if(!same(H.pin(files.program),programPin)||!same(H.pin(files.input),inputPin)||!same(H.pin(files.prior),priorPin)) throw Error("IMMUTABLE_INPUT_MISMATCH");
 const input=JSON.parse(files.input),prior=JSON.parse(files.prior);
 if(input.invocations!==0||input.minimum_width!==23||input.cases.length!==48) throw Error("FIXED_QUERY_SCOPE");
 const fn=eval("("+files.program.trim()+")");
 const start={schema:"p196-shared-word-query-start-v1",program:programPin,input:inputPin,prior:priorPin,started_ms:Date.now(),invocations:1,physical_replays:0,incoming_graph_regenerations:0};
 markStarted(start);
 const result=fn(input,prior);
 retainRaw(result);
 try {
 const text=JSON.stringify(result)+"\n";
 const pin=H.pin(text);
 const within=pin.bytes<=input.limits.max_retained_json_bytes;
 const finished=Date.now(),elapsed=finished-start.started_ms,withinWall=elapsed<=input.limits.wall_ms;
 const execution={schema:"p196-shared-word-query-execution-v1",program:programPin,input:inputPin,prior:priorPin,result:pin,invocations:1,started_ms:start.started_ms,finished_ms:finished,elapsed_ms:elapsed,wall_ms_limit:input.limits.wall_ms,wall_ms_within_limit:withinWall,raw_bytes_limit:input.limits.max_retained_json_bytes,raw_bytes_within_limit:within,status:!within?"OUTPUT_SIZE_BOUND_EXCEEDED_NO_RESULT_ADOPTION":!withinWall?"TOTAL_WALL_BOUND_EXCEEDED_NO_RESULT_ADOPTION":result.status,completeness_adopted:within&&withinWall&&result.status==="COMPLETE_EXACT_FINITE_RELATION_ANALYSIS",native_verified:false,physical_replays:0,incoming_graph_regenerations:0,outgoing_standalone_queries:0,full_cycle_claim:false};
 return {result,text,pin,execution,start};
 } catch(error) {
  return {result,text:null,pin:null,start,execution:{schema:"p196-shared-word-query-execution-v1",program:programPin,input:inputPin,prior:priorPin,invocations:1,status:"RAW_RESULT_RETAINED_FINALIZATION_FAILED_NO_ADOPTION",error:String(error),elapsed_ms:Date.now()-start.started_ms,completeness_adopted:false,native_verified:false,full_cycle_claim:false}};
 }
}
