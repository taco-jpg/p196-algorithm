function runWholeRow7173Once(inputText,programText,binding,H,store,load) {
 if(load("wholeWord:INVOKED"))throw Error("ONCE_ONLY_ALREADY_CONSUMED");
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(!same(H.pin(inputText),binding.input)||!same(H.pin(programText),binding.program))throw Error("EXACT_INPUT_SOURCE_PIN");
 if(!load("wholeWord:CONSUMED_REMOTE_FULL_READBACK"))throw Error("REMOTE_CONSUMED_MARKER_REQUIRED");
 const input=JSON.parse(inputText),started=Date.now();
 store("wholeWord:INVOKED",{count:1,started_ms:started,input:binding.input,program:binding.program,consumed:binding.consumed});
 let value=null,raw=null,pin=null,error=null;
 try {
  value=Function(programText+";return analyzeWholeRow7173;")()(input);store("wholeWord:RESULT_VALUE",value);
  raw=JSON.stringify(value)+"\n";store("wholeWord:RESULT_RAW",raw);
  pin=H.pin(raw);store("wholeWord:RESULT",{text:raw,pin});
 } catch(e) {error=String(e);}
 const elapsed=Date.now()-started;
 const adoptable=error===null&&value?.status==="COMPLETE"&&elapsed<=input.limits.wall_ms&&pin?.bytes<=input.limits.max_result_bytes;
 const execution={schema:"p196-whole-row-71-73-execution-v1",status:adoptable?"COMPLETE_ADOPTABLE":"RETAINED_UNADOPTED",adoptable,post_retention_checked:true,elapsed_ms:elapsed,invocations:1,input:binding.input,program:binding.program,consumed:binding.consumed,result:pin,raw_value_retained:value!==null,raw_text_retained:raw!==null,error,program_status:value?.status||null,output_limit:input.limits.max_result_bytes,wall_limit:input.limits.wall_ms,old_physical_replays:0,native_invocations:0};
 store("wholeWord:EXECUTION_VALUE",execution);
 const et=JSON.stringify(execution,null,2)+"\n";store("wholeWord:EXECUTION",{value:execution,text:et,pin:H.pin(et)});
 const finalElapsed=Date.now()-started;
 if(finalElapsed>input.limits.wall_ms){execution.status="FINALIZATION_WALL_LIMIT_UNADOPTED";execution.adoptable=false;execution.elapsed_ms=finalElapsed;const late=JSON.stringify(execution,null,2)+"\n";store("wholeWord:EXECUTION",{value:execution,text:late,pin:H.pin(late)});}
 return execution;
}
