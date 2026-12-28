export function reproduce(files){
 const read=name=>{if(typeof files[name]!=="string")throw Error("Missing whole publication file "+name);return files[name];};
 const loadCjs=name=>{const m={exports:{}};new Function("module",read(name))(m);return m.exports;};
 const hash=loadCjs("hash_runtime.cjs"),api=loadCjs("interface_runtime.cjs"),metadata=loadCjs("metadata_runtime.cjs"),source=loadCjs("check_source.cjs"),binding=loadCjs("check_binding.cjs"),contract=loadCjs("check_report.cjs");
 const m=JSON.parse(read("INPUTS_MANIFEST.json")),references=[],extra=[],ck=(id,ok)=>extra.push({id,pass:!!ok});
 for(const p of m.parts){const text=read(p.path);ck("whole-input-part:"+p.path,source.equal(hash.H(text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));const rows=JSON.parse(text).references;ck("part-count:"+p.path,rows.length===p.reference_count);references.push(...rows);}
 const inputs={...m.input_metadata,references};
 ck("complete-input-count-bytes",references.length===inputs.reference_count&&references.reduce((n,r)=>n+r.bytes,0)===inputs.reference_bytes);
 for(const [name,pin] of Object.entries(m.programs))ck("exact-review-program:"+name,source.equal(hash.H(read(name)),pin));
 const result=source.checkSource(inputs,{...hash,...api,...metadata}),bound=binding.checkBinding(inputs,{...hash,...source}),review=JSON.parse(read("CONTROL_REVIEW.json")),report=contract.checkReport(review,inputs,result,bound,{...hash,...source});
 ck("exact-returned-source-checks",source.equal(result,JSON.parse(read("CHECKS.json"))));
 ck("exact-returned-binding-checks",source.equal(bound,JSON.parse(read("BINDING_CHECKS.json"))));
 ck("exact-returned-report-checks",source.equal(report,JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))));
 const failed=extra.filter(x=>!x.pass).length,checksFailed=result.checks_failed+bound.checks_failed+report.checks_failed+failed;
 return {schema:"p196-five-object-v1-returned-control-reproduction-v1",status:checksFailed?"FAIL":"PASS",source_commit:inputs.source_commit,source_checks:result.checks_passed,binding_checks:bound.checks_passed,report_contract_checks:report.checks_passed,reproduction_checks:extra.length-failed,checks_passed:result.checks_passed+bound.checks_passed+report.checks_passed+extra.length-failed,checks_failed:checksFailed,reference_count:references.length,reference_bytes:inputs.reference_bytes,extra,receiver_executed:false,transcript_parser_invoked:false,native_executed:false};
}
