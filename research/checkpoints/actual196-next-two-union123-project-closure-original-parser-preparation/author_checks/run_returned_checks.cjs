/* Reproduce only synthetic author checks from exact complete ordinary references. */
function reproduceParserPreparation(files,manifest,checkerSource,expectedChecksText) {
  const evaluate=source=>Function("const module={exports:{}};\n"+source+"\nreturn module.exports;")();
  const {H}=evaluate(files["source/hash_runtime.cjs"]);
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?
    Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const bindings=[],check=(name,pass)=>{bindings.push({name,pass:pass===true});};
  check("complete_reference_keys",eq(Object.keys(files).sort(),Object.keys(manifest.references).sort()));
  let total=0;
  for(const [name,reference]of Object.entries(manifest.references)){
    const pin=typeof files[name]==="string"?H(files[name]):null;
    check("complete_reference_"+name,pin&&["bytes","sha256","git_blob"].every(k=>pin[k]===reference[k]));
    total+=pin?.bytes||0;
  }
  check("complete_reference_count_and_bytes",Object.keys(manifest.references).length===manifest.reference_count&&
    total===manifest.complete_utf8_input_bytes);
  check("returned_author_checker_pin",eq(H(checkerSource),manifest.author_checker_pin));
  check("returned_expected_checks_pin",eq(H(expectedChecksText),manifest.expected_checks_pin));
  if(bindings.some(c=>!c.pass))return{status:"REFERENCE_BINDING_FAILED",bindings,
    checks_passed:bindings.filter(c=>c.pass).length,checks_failed:bindings.filter(c=>!c.pass).length,
    actual_original_invocations:0};
  const result=evaluate(checkerSource).checkParserPreparation(files);
  check("returned_synthetic_result_exact",eq(result,JSON.parse(expectedChecksText)));
  const failed=bindings.filter(c=>!c.pass).length+result.checks_failed;
  return{schema:"p196-next-two-union123-parser-returned-reproduction-v1",
    status:failed?"RETURNED_SYNTHETIC_CHECKS_FAILED":"RETURNED_SYNTHETIC_CHECKS_PASS",
    source_checks:result.checks_passed,reference_checks:bindings.filter(c=>c.pass).length,
    checks_passed:result.checks_passed+bindings.filter(c=>c.pass).length,checks_failed:failed,
    bindings,result,actual_original_invocations:0,original_requests:0,
    opaque_body_reads:0,native_processes:0,ref_mutations:0};
}
module.exports={reproduceParserPreparation};
