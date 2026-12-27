function runTerminal73Depth3Original(H,load,store) {
"use strict";
const ns="terminal73depth3:",attempt="terminal73-depth3-38roots-through83-original01";
const expectedProgram={"git_blob":"1551e49d78c252435479ddec7df6fc2a759e66f8","bytes":7631,"sha256":"e9c2c712d50bf896ac6b1b697a9f457a2db3c360875205fa4c6f51093ed6c0d6"},expectedInput={"git_blob":"2c091dfb3a09fd099e6c8e9725bd4a5a126b0226","bytes":16893,"sha256":"089133fc32f71a251fce4b703f369a60094a4ed829d37fade2366fe4193b6fa3"};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const need=(p,m)=>{if(!p)throw Error(m);};
const program=load(ns+"PROGRAM"),input=load(ns+"INPUT");
need(program&&equal(H.pin(program.text),expectedProgram),"PROGRAM_IDENTITY");
need(input&&equal(H.pin(input.text),expectedInput),"INPUT_IDENTITY");
const consumed=load(ns+"CONSUMED_READBACK");
need(consumed&&consumed.status==="REMOTE_FULL_READBACK"&&consumed.value.attempt===attempt,"DURABLE_CONSUMED_MARKER");
need(equal(consumed.value.program,expectedProgram)&&equal(consumed.value.input,expectedInput),"CONSUMED_BINDING");
need(!load(ns+"INVOCATION_STARTED"),"EXCLUSIVE_ATTEMPT_ALREADY_USED");
const started=Date.now();
store(ns+"INVOCATION_STARTED",{attempt,started_ms:started,invocation_count:0,status:"CONSUMED_BEFORE_CALL"});
let value=null,textValue=null,resultPin=null,invocations=0;
try {
 const run=Function(program.text+";return terminal73Depth3Continuation;")();
 invocations=1;
 store(ns+"INVOCATION_STARTED",{attempt,started_ms:started,invocation_count:1,status:"CALL_STARTED"});
 value=run(JSON.parse(input.text));
 store(ns+"ORIGINAL_VALUE",value);
 textValue=JSON.stringify(value)+"\n";
 store(ns+"ORIGINAL_TEXT",textValue);
 resultPin=H.pin(textValue);
 store(ns+"ORIGINAL_PIN",resultPin);
 const provisional={attempt,status:"FINAL_OUTCOME_PROVISIONAL",post_retention_checked:false,
  invocation_count:invocations,program:expectedProgram,input:expectedInput,result:resultPin,
  mathematical_status:value.status,counts:value.counts??null,complete_layers:value.layers.length,
  compute_elapsed_ms:value.elapsed_ms,raw_value_retained:true,raw_text_retained:true};
 store(ns+"FINAL_OUTCOME",provisional);
 const elapsed=Date.now()-started;
 const outputWithin=resultPin.bytes<=33554432,withinWall=elapsed<=30000;
 const outcome={...provisional,status:!outputWithin?"FINALIZATION_OUTPUT_LIMIT_UNADOPTED":
  !withinWall?"FINALIZATION_WALL_LIMIT_UNADOPTED":
  value.status==="COMPLETE"?"COMPLETE":"PARTIAL_UNADOPTED",
  post_retention_checked:true,adoptable:outputWithin&&withinWall&&value.status==="COMPLETE",
  output_limit_bytes:33554432,finalization_wall_ms:30000,elapsed_ms:elapsed};
 return outcome;
}catch(error){
 const failure={attempt,status:"CONTROL_FAILURE_UNADOPTED",adoptable:false,
  post_retention_checked:true,invocation_count:invocations,program:expectedProgram,input:expectedInput,
  result:resultPin,raw_value_retained:value!==null,raw_text_retained:textValue!==null,
  error:{name:error?.name||"Error",message:String(error?.message||error)},elapsed_ms:Date.now()-started};
 if(value!==null)store(ns+"ORIGINAL_VALUE",value);
 if(textValue!==null)store(ns+"ORIGINAL_TEXT",textValue);
 if(resultPin!==null)store(ns+"ORIGINAL_PIN",resultPin);
 store(ns+"FAILURE_RECEIPT",failure);
 return failure;
}
}
