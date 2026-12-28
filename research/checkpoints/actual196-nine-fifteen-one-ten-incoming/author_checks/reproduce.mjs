export async function reproduce(read) {
  const manifest=JSON.parse(await read("INPUTS.json"));
  const htext=await read("hash_runtime.cjs"),hm={exports:{}};
  new Function("module",htext)(hm);const H=hm.exports.H;
  const extra=[];const ensure=(label,yes)=>{extra.push({label,pass:!!yes});if(!yes)throw Error(label);};
  let payload="";
  for(const p of manifest.parts){const body=await read(p.path),h=H(body);ensure("part "+p.path,h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob);const q=JSON.parse(body);ensure("part index "+p.path,q.index===extra.filter(x=>x.label.startsWith("part index ")).length+1&&q.total===manifest.parts.length);payload+=q.chunk;}
  const assembled=H(payload);ensure("complete input assembly",assembled.bytes===manifest.assembly.bytes&&assembled.sha256===manifest.assembly.sha256&&assembled.git_blob===manifest.assembly.git_blob);
  const texts={};
  for(const p of manifest.programs){const body=await read(p.path),h=H(body);ensure("program "+p.path,h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob);texts[p.path]=body;}
  const im={exports:{}};new Function("module",texts["interface_runtime.cjs"])(im);
  const cm={exports:{}};new Function("module","require",texts["check_source.cjs"])(cm,n=>{if(n==="./hash_runtime.cjs")return hm.exports;if(n==="./interface_runtime.cjs")return im.exports;throw Error("unsupported require "+n);});
  const result=cm.exports.check(JSON.parse(payload));
  return {schema:"p196-nine-fifteen-one-ten-returned-reproduction-v1",status:result.failed===0?"PASS":"FAIL",passed:result.passed+extra.length,failed:result.failed,author_checks:result,assembly_program_checks:extra,old_suite_replay:false,new_scalar_diagnostic_invocations:0,lean_invocations:0};
}
