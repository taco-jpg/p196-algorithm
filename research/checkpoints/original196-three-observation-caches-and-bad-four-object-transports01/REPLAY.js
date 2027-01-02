function replayFourOriginalObjectTransportAPI(api) {
 const texts=api.complete_texts;
 const H=Function(texts.hash_utility.text+";return s=>({...fileIdentity(s),git_blob:gitBlobSha(s)});")();
 const map=JSON.parse(texts.input_map.text),inputs={};
 for(const [key,pin]of Object.entries(map.inputs)){
  const t=texts[key];if(!t||H(t.text).git_blob!==pin.git_blob||H(t.text).bytes!==pin.bytes||H(t.text).sha256!==pin.sha256)throw Error("Complete input "+key);inputs[key]=t;
 }
 const checker=Function(texts.checker.text+";return checkFourOriginalZlibTransports;")();
 const result=checker(inputs,H),raw=JSON.stringify(result,null,2)+"\n";
 if(raw!==texts.checks.text)throw Error("Exact replay result differs");
 return {status:"PASS",checks:result.count,checks_identity:H(raw),targets:4,constant_spans:4,literal_functions_per_controller:result.function_inventory.length,Python_executed:false,external_actions:0};
}
