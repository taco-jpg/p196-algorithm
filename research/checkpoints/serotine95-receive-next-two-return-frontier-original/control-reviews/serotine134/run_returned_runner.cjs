"use strict";
const {H}=require("./hash_runtime.cjs");
function runReturned(read){
  const manifest=JSON.parse(read("INPUTS_MANIFEST.json")),bindings=[];
  const verify=(path,pin)=>{const text=read(path),p=H(text);if(!["bytes","sha256","git_blob"].every(k=>p[k]===pin[k]))throw Error("Artifact pin "+path);bindings.push({path,...p});return text;};
  const texts=manifest.parts.map(row=>{const p=JSON.parse(verify(row.path,row));if(p.index!==row.index||typeof p.chunk!=="string")throw Error("Part shape "+row.path);return p.chunk;});
  const joined=texts.join("");if(joined.length!==manifest.assembled_characters)throw Error("Assembled length");
  const input=JSON.parse(joined),programs={};
  for(const row of manifest.programs)programs[row.path]=verify(row.path,row);
  const hm={exports:{}},um={exports:{}},cm={exports:{}},rm={exports:{}};
  Function("module","exports",programs["hash_runtime.cjs"])(hm,hm.exports);
  Function("module","exports",programs["review_utils.cjs"])(um,um.exports);
  const req=p=>{if(p==="./hash_runtime.cjs")return hm.exports;if(p==="./review_utils.cjs")return um.exports;throw Error("Blocked import "+p);};
  Function("module","exports","require",programs["check_control.cjs"])(cm,cm.exports,req);
  Function("module","exports","require",programs["check_report.cjs"])(rm,rm.exports,req);
  const report=JSON.parse(verify("CONTROL_REVIEW.json",manifest.report_pin));
  const source=cm.exports.checkControl(input),contract=rm.exports.checkReport(report,input,source);
  const sourceText=JSON.stringify(source,null,2)+"\n",contractText=JSON.stringify(contract,null,2)+"\n";
  const expectedSource=verify("CHECKS.json",manifest.source_result_pin),expectedContract=verify("REPORT_CONTRACT_CHECKS.json",manifest.contract_result_pin);
  if(sourceText!==expectedSource||contractText!==expectedContract)throw Error("Returned result differs");
  if(source.checks_failed||contract.checks_failed)throw Error("Current checks failed");
  return {source_checks:source.checks_passed,report_contract_checks:contract.checks_passed,checks_failed:0,
    artifact_binding_checks:bindings.length,source_result_pin:H(sourceText),contract_result_pin:H(contractText),
    complete_input_texts:manifest.complete_input_texts,source_result_exact:true,contract_result_exact:true,
    receiver_invocations:0,validator_invocations:0,transcript_parser_invocations:0,original_requests:0,archive_requests:0,native_processes:0,opaque_body_reads:0,ref_mutations:0};
}
module.exports={runReturned};
