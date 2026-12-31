"use strict";
return async function reproduce(tools){
 const repo="taco-jpg/p196-algorithm";
 const fixed={
  hash:"58836c0d968a29d2422532fc3d87d75da94588c2",
  manifest:"80a32804749b87029c7d0e3f312086c39a8d72f6",
  checker:"085b1935fc810b2743b4087a11624d8b551082fd",
  expected:"13f236e0a7a9d96bef623481d1a0f89364b4f0a5",
  generator:"0d78cde11303d5d1f40d87e3d90cce1d0ea0f184"
 };
 async function batch(entries){
  const results=await Promise.allSettled(entries.map(async([key,pin])=>{
   const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:pin});
   const body=r.structuredContent?.content;
   if(typeof body!=="string")throw Error("Missing whole body: "+key);
   return [key,{pin,body}];
  }));
  const errors=results.filter(r=>r.status==="rejected").map(r=>String(r.reason));
  if(errors.length)throw Error(errors.join("\n"));
  return Object.fromEntries(results.map(r=>r.value));
 }
 const initial=await batch(Object.entries(fixed));
 const H=Function(initial.hash.body)();
 for(const [key,value]of Object.entries(initial))
  if(H.ident(value.body).git_blob!==value.pin)throw Error("Fixed identity mismatch: "+key);
 const manifest=JSON.parse(initial.manifest.body);
 const loaded=await batch(Object.entries(manifest.records).map(([key,id])=>[key,id.git_blob]));
 const I={};
 for(const[key,value]of Object.entries(loaded)){
  if(JSON.stringify(H.ident(value.body))!==JSON.stringify(manifest.records[key]))throw Error("Input identity mismatch: "+key);
  I[key]=value.body;
 }
 const output=Function(initial.checker.body)()(I,manifest);
 const outputText=JSON.stringify(output,null,2)+"\n";
 if(outputText!==initial.expected.body)throw Error("Saved report reproduction mismatch");
 if(output.failed.length)throw Error("Saved checker has failing checks");
 const generated=Function(initial.generator.body)()(I.source,I.parentFull,I.scanner);
 if(generated.publicAudit!==I.publicAudit||generated.fullAudit!==I.fullAudit)throw Error("Audit generator reproduction mismatch");
 return{
  schema:"P196_Q1_CONTINUATION_SAVED_REPRODUCTION_V1",
  status:"SOURCE_ONLY_UNCOMPILED",
  fixed:Object.fromEntries(Object.entries(initial).map(([k,v])=>[k,H.ident(v.body)])),
  whole_inputs:Object.fromEntries(Object.entries(I).map(([k,v])=>[k,H.ident(v)])),
  checks_total:output.total,checks_passed:output.passed,
  saved_report_byte_exact:true,public_generator_byte_exact:true,full_generator_byte_exact:true,
  counts:output.counts,
  execution:"Cloud JavaScript only: exact Git blob reads, hashes, Lean source-text/API parsing and audit generation. No Lean/native/provider/host/ref/branch operation or scalar/word enumeration."
 };
};