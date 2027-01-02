function replayPart03FreshOneCurrent14(map,textsByGit,H){
 const cache=new Map(),hash=text=>{if(!cache.has(text))cache.set(text,H(text));return cache.get(text);};
 const inputs={};for(const [role,pin]of Object.entries(map.inputs)){const text=textsByGit[pin.git_blob];if(typeof text!=="string")throw Error("Missing complete UTF8 input "+role);const id=hash(text);if(id.git_blob!==pin.git_blob||id.bytes!==pin.bytes||id.sha256!==pin.sha256)throw Error("Full input identity differs "+role);inputs[role]=text;}
 const U=Function(inputs.source_utils+";return {pythonFunctionSpans,pythonJSONConstant};")();
 const core=Function(inputs.checker+";return checkPart03FreshControl;")()(inputs,hash,U);
 const typed=Function(inputs.typed_checker+";return checkPart03FreshTyped;")()(inputs,hash,U);
 if(JSON.stringify(core,null,2)+"\n"!==inputs.checks)throw Error("Exact control report differs");
 if(JSON.stringify(typed,null,2)+"\n"!==inputs.typed_checks)throw Error("Exact typed report differs");
 return{status:"EXACT_REPLAY_PASS",comparisons:core.comparisons,typed_positive:typed.positive_count,typed_rejections:typed.negative_count,controller:hash(inputs.controller),manifest:hash(inputs.manifest),source_claims:0,python_execution:"UNEXECUTED",native_processes:0};
}