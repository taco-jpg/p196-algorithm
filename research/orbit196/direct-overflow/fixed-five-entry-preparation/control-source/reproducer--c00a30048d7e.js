return function reproduceQueue5(parts,manifest,builderBody,checkerBody,H){
  const equal=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  if(parts.length!==manifest.parts.length)throw Error("Part count");
  parts.forEach((s,i)=>{if(!equal(H.pin(s),manifest.parts[i].pin))throw Error("Part identity "+i);});
  const combined=parts.join("");if(!equal(H.pin(combined),manifest.reconstructed_pin))throw Error("Whole input identity");
  if(!equal(H.pin(builderBody),manifest.builder)||!equal(H.pin(checkerBody),manifest.checker))throw Error("Code identity");
  const x=JSON.parse(combined),rebuilt=(new Function(builderBody)())(x.input,H);
  if(JSON.stringify(rebuilt)!==JSON.stringify(x.built))throw Error("Selected artifact reproduction");
  const result=(new Function(checkerBody)())(x.input,x.built,H),body=JSON.stringify(result,null,2)+"\n";
  if(!equal(H.pin(body),manifest.result))throw Error("Result identity");
  return{status:"PASS_COMPLETE_TRANSPORTED_REPRODUCTION",parts:parts.length,bytes:manifest.total_bytes,checks:result.checks,passed:result.passed,failed:result.failed,result_pin:H.pin(body),all_selected_artifacts_exact:true,native_calls:0,provider_replays:0,inverse_evaluations:0};
};
