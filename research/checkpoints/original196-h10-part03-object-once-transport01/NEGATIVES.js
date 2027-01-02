(function h10PrefixTransportNegatives(input,H,generate,check){
 const cases=[
  ["wrong_source","target",t=>t.source.sha256="0".repeat(64),"source.accepted"],
  ["wrong_object_sha","target",t=>t.object.sha256="0".repeat(64),"object.accepted"],
  ["wrong_object_git","target",t=>t.object.git_blob="0".repeat(40),"object.accepted"],
  ["wrong_original_run","target",t=>t.original_run+=1,"origin.run"],
  ["wrong_original_head","target",t=>t.original_head="0".repeat(40),"origin.head"],
  ["wrong_artifact","target",t=>t.artifact_id+=1,"artifact.artifact_id"],
  ["wrong_package","target",t=>t.package.sha256="0".repeat(64),"artifact.package"],
  ["wrong_target_package_member","target",t=>t.package_member=t.part===2?"target002-compile.tar.gz":"target001-compile.tar.gz","artifact.package_member"],
  ["raw_over_capacity","target",t=>{t.object.bytes=64*16384+1;t.raw_chunk_count=65;t.last_chunk_bytes=1;},"limits.rawCapacity"],
  ["Root_qualification_relabelled","adoption",a=>a.status="FULL_PASS","origin.once"],
  ["one_typed_assertion_lost","receipt",r=>{r.imported_api_type_checks.names.pop();},"origin.completeTypedDriver"],
  ["inline_axiom_count_relabelled","receipt",r=>r.expected_public_theorem_audits=1,"origin.zeroAxiomReports"]
 ];
 const results=cases.map(([name,kind,mutate,expectedFailure])=>{
  const t=JSON.parse(input.target),r=JSON.parse(input.receipt),a=JSON.parse(input.adoption);
  mutate(kind==="target"?t:kind==="receipt"?r:a);
  let receipt=input.receipt,adoption=input.adoption;
  if(kind==="receipt"){receipt=JSON.stringify(r,null,2)+"\n";t.receipt=H(receipt);a.targets.find(x=>x.module===t.module).receipt=t.receipt;}
  if(kind==="receipt"||kind==="adoption"){adoption=JSON.stringify(a,null,2)+"\n";t.adoption=H(adoption);}
  const g=generate(input.basis_controller,input.basis_workflow,t),m=JSON.parse(input.manifest),d=JSON.parse(input.delta);
  for(const k of ["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source"])m[k]=t[k];
  m.controller=H(g.controller);m.workflow=H(g.workflow);m.original_receipt=t.receipt;m.root_adoption=t.adoption;
  d.after=H(g.controller);d.spans=[g.span];d.meaningful_line_spans=g.line_spans;d.meaningful_line_span_count=g.line_spans.length;d.changed_constants=g.changed_constants;
  const report=check({...input,target:JSON.stringify(t),manifest:JSON.stringify(m),controller:g.controller,workflow:g.workflow,delta:JSON.stringify(d),receipt,adoption},H);
  const failed=report.failures.map(x=>x.name);return {name,expectedFailure,rejected:failed.includes(expectedFailure),failed};
 });
 return {schema:"P196_H10_PREFIX_TRANSPORT_COHERENT_NEGATIVES_V1",cases:results.length,rejected:results.filter(x=>x.rejected).length,failures:results.filter(x=>!x.rejected),results,qualification:"Target, constants, manifest and full delta coherently rebound. Where original qualification is mutated, receipt/adoption identities are also rebound before checking the actual H10-prefix/Root-adoption schema. Pure JavaScript only."};
})

