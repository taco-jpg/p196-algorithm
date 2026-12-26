function reproduce(files){
 const G=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
 const H=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(G);
 const manifest=JSON.parse(files["INPUT_MANIFEST.json"]),input={};
 const samePin=(t,p)=>{const h=H(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 for(const p of manifest.helpers)if(!samePin(files[p.name],p))throw Error("helper pin "+p.name);
 let recordCount=0;const seen=new Set();
 for(const chunk of manifest.chunks){
  if(!samePin(files[chunk.name],chunk))throw Error("input pin "+chunk.name);
  const part=JSON.parse(files[chunk.name]);
  if(part.records.length!==chunk.record_count)throw Error("input record count");
  for(const r of part.records){
   const key=JSON.stringify(r.path);if(seen.has(key))throw Error("duplicate input path");seen.add(key);
   let here=input;
   for(let n=0;n<r.path.length-1;n++){const k=r.path[n];if(!(k in here))here[k]=typeof r.path[n+1]==="number"?[]:{};here=here[k];}
   here[r.path.at(-1)]=r.value;recordCount++;
  }
 }
 if(recordCount!==manifest.record_count)throw Error("full record count");
 const parse=new Function(files["declarations.js"]+"\nreturn declarations;")(),regions=new Function(files["python_regions.js"]+"\nreturn pythonRegions;")();
 const result=new Function(files["verify_controls.js"]+"\nreturn review;")()(input,H,parse,regions);
 const exact=JSON.stringify(result,null,2)+"\n";
 if(!samePin(files["CHECK_RESULTS.json"],manifest.expected_check_results)||exact!==files["CHECK_RESULTS.json"])throw Error("static result reproduction");
 const contract=new Function(files["verify_report_contract.js"]+"\nreturn verifyReportContract;")()(JSON.parse(files["COMBINED_REVIEW.json"]),input,result,H);
 if(JSON.stringify(contract,null,2)+"\n"!==files["REPORT_CONTRACT_CHECKS.json"])throw Error("report contract reproduction");
 return {schema:"p196-genuine-control-review-serialized-reproduction-v1",reviewed_commit:input.config.core,final_documentary_commit:input.config.final,checks_passed:result.checks_passed,checks_failed:result.checks_failed,report_contract_checks_passed:contract.checks_passed,report_contract_checks_failed:contract.checks_failed,input_records:recordCount,input_chunks:manifest.chunks.length,exact_check_results:true,production_invocations:0,native_invocations:0,original_endpoint_requests:0,binary_reads:0,ref_mutations:0};
}
