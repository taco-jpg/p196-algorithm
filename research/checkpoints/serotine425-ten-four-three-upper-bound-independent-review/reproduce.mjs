export async function reproduce(readLocal, readReference) {
  const manifest = JSON.parse(await readLocal("INPUTS.json"));
  const hm = {exports:{}};
  new Function("module", await readLocal("hash_runtime.cjs"))(hm);
  const H = hm.exports.H;
  const metadataRaw = await readLocal(manifest.actual_git_metadata.path);
  for (const key of ["bytes","sha256","git_blob"]) {
    if (H(metadataRaw)[key] !== manifest.actual_git_metadata[key]) throw Error("Actual Git evidence pin");
  }
  const references = [];
  for (const r of manifest.references) {
    const content = await readReference(r);
    const hash = H(content);
    for (const key of ["bytes","sha256","git_blob"]) if (hash[key] !== r[key]) throw Error("Ordinary input pin: " + r.key);
    references.push({key:r.key,ref:r.ref,path:r.path,content,hash,complete:true});
  }
  if (references.length !== manifest.reference_count ||
      references.reduce((n,r)=>n+r.hash.bytes,0) !== manifest.reference_bytes) throw Error("Complete input counts");
  const input = {schema:"p196-ten-four-three-upper-bound-independent-inputs-v1",source_commit:manifest.source_commit,references,git_evidence:JSON.parse(metadataRaw)};
  const cm = {exports:{}};
  new Function("module", await readLocal("check_source.cjs"))(cm);
  const current = cm.exports.run(input,H);
  const report = JSON.parse(await readLocal("COMBINED_REVIEW.json"));
  const contract = cm.exports.checkReport(report,input,H);
  if (current.checks_failed || contract.checks_failed) throw Error(JSON.stringify({current,contract}));
  const saved = JSON.parse(await readLocal("CHECKS.json"));
  const savedContract = JSON.parse(await readLocal("REPORT_CONTRACT_CHECKS.json"));
  if (JSON.stringify(current) !== JSON.stringify(saved) || JSON.stringify(contract) !== JSON.stringify(savedContract)) throw Error("Returned current result differs");
  return {schema:"p196-ten-four-three-upper-bound-returned-independent-reproduction-v1",status:"PASS",
    current_checks_passed:current.checks_passed,report_contract_checks_passed:contract.checks_passed,
    checks_passed:current.checks_passed+contract.checks_passed,checks_failed:0,complete_reference_count:references.length,
    complete_reference_bytes:manifest.reference_bytes,original_requests:0,archive_requests:0,parser_invocations:0,
    receiver_invocations:0,validator_invocations:0,native_processes:0,proof_replays:0,ref_mutations:0};
}
