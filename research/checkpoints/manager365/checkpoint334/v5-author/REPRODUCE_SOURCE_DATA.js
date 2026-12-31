"use strict";
return async function reproduce(tools){
 const repo="taco-jpg/p196-algorithm";
 const fixed={hash:"58836c0d968a29d2422532fc3d87d75da94588c2",manifest:"a596ea2f7f02be71e6245990953aa863803079e3",checker:"c584407c5718e290f2936f9a706a4c079d3df07b",expected:"085b9bd909552d007f1d702829737ecd041c81d9",generator:"0d78cde11303d5d1f40d87e3d90cce1d0ea0f184"};
 async function batch(es){
  const rs=await Promise.allSettled(es.map(async([k,pin])=>{
   const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:pin});
   const body=r.structuredContent?.content;if(typeof body!=="string")throw Error("Missing "+k);
   return[k,{pin,body}];
  }));
  const errors=rs.filter(r=>r.status==="rejected").map(r=>String(r.reason));if(errors.length)throw Error(errors.join("\n"));
  return Object.fromEntries(rs.map(r=>r.value));
 }
 const first=await batch(Object.entries(fixed)),H=Function(first.hash.body)();
 for(const[k,v]of Object.entries(first))if(H.ident(v.body).git_blob!==v.pin)throw Error("Fixed identity "+k);
 const M=JSON.parse(first.manifest.body),loaded=await batch(Object.entries(M.records).map(([k,id])=>[k,id.git_blob])),I={};
 for(const[k,v]of Object.entries(loaded)){
  if(JSON.stringify(H.ident(v.body))!==JSON.stringify(M.records[k]))throw Error("Input identity "+k);
  I[k]=v.body;
 }
 const report=Function(first.checker.body)()(I,M),body=JSON.stringify(report,null,2)+"\n";
 if(report.failed.length||body!==first.expected.body)throw Error("Report not exact or failing");
 const generated=Function(first.generator.body)()(I.source,I.parentFull,I.scanner);
 if(generated.publicAudit!==I.publicAudit||generated.fullAudit!==I.fullAudit)throw Error("Audit generation mismatch");
 return{schema:"P196_Q1_LOCAL_RETURN_SAVED_REPRODUCTION_V1",status:"SOURCE_ONLY_UNCOMPILED",
 fixed:Object.fromEntries(Object.entries(first).map(([k,v])=>[k,H.ident(v.body)])),
 whole_inputs:Object.fromEntries(Object.entries(I).map(([k,b])=>[k,H.ident(b)])),
 checks_total:report.total,checks_passed:report.passed,report_byte_exact:true,public_generation_byte_exact:true,full_generation_byte_exact:true,counts:report.counts,
 execution:"Cloud JavaScript exact blob reads, hashes and source/API/audit generation only. No Lean/native/provider/host/ref/branch or scalar/word enumeration."};
};