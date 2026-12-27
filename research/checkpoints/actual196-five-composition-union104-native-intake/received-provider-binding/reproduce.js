function reproduceBinding(read,H) {
  const M=JSON.parse(read("INPUT_MANIFEST.json"));
  const meta=M.metadata.parts.map(p=>{const s=read(p.path);if(JSON.stringify(H(s))!==JSON.stringify(p.pin))throw Error("metadata part "+p.path);return s;}).join("");
  if(JSON.stringify(H(meta))!==JSON.stringify(M.metadata.pin))throw Error("metadata join");
  const I=JSON.parse(meta);I.files={};
  for(const f of M.files){const s=read(f.path);if(JSON.stringify(H(s))!==JSON.stringify(f.pin))throw Error("input "+f.path);I.files[f.logical_path]=s;}
  const build=Function(read("build_transport_binding.js")+"\nreturn buildTransportBinding;")();
  const output=build(I,H);
  if(output["CHECKS.json"].fail_count!==0)throw Error("current binding checks failed");
  for(const [p,o] of Object.entries(output)){const text=JSON.stringify(o,null,2)+"\n";if(read(p)!==text)throw Error("output differs "+p);}
  return {status:"PASS",pass_count:output["CHECKS.json"].pass_count,fail_count:0,complete_input_files:M.files.length,reproduced_outputs:Object.keys(output).length,original_requests:0,log_or_object_body_reads:0,native_processes:0,ref_changes:0};
}
