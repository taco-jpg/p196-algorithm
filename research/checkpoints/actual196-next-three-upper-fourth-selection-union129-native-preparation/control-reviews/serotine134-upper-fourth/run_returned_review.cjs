"use strict";
module.exports = function runReturnedReview(bundle, loadText) {
  const modules = {};
  function requireLocal(name) {
    if (modules[name]) return modules[name];
    const m={exports:{}};
    Function("module","exports",loadText(name))(m,m.exports);
    modules[name]=m.exports;
    return m.exports;
  }
  const {hashText}=requireLocal("hash_runtime.cjs");
  const memo=new Map();
  const hash=text=>{if(!memo.has(text))memo.set(text,hashText(text));return memo.get(text);};
  const refChecks=bundle.references.map(r=>{
    const text=bundle.texts[r.id];
    if(typeof text!=="string")return {id:r.id,pass:false,reason:"Missing complete ordinary text"};
    const p=hash(text);
    return {id:r.id,pass:["bytes","sha256","git_blob"].every(k=>p[k]===r[k])};
  });
  if(refChecks.some(x=>!x.pass))throw Error("Ordinary input binding failure");
  const api=requireLocal("check_current.cjs");
  const source=api.reviewCurrent(bundle,hash),interfaces=api.reviewInterfaces(bundle,hash);
  const report=JSON.parse(loadText("CONTROL_REVIEW.json"));
  const contract=api.validateControlReport(report,JSON.parse(bundle.texts.contract),hash);
  const binding=api.reviewAuthorPublication(bundle,hash);
  return {schema:"p196-r134-returned-current-operational-review-v1",
    source_checks_passed:source.checks_passed+interfaces.checks_passed,
    source_checks_failed:source.checks_failed+interfaces.checks_failed,
    report_checks_passed:contract.checks_passed,report_checks_failed:contract.checks_failed,
    author_publication_binding_checks:binding.checks_passed,author_publication_binding_failures:binding.checks_failed,
    ordinary_reference_checks:refChecks.length,ordinary_reference_failures:refChecks.filter(x=>!x.pass).length,
    candidate_python_executions:0,native_processes:0,original_transcript_reads:0,archive_requests:0,opaque_body_reads:0};
};
