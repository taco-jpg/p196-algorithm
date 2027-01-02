(function supportTransportNegatives(input,H,generate,check) {
 const cases=[
  ["wrong_source",t=>t.source.sha256="0".repeat(64),"source.accepted"],
  ["wrong_object_sha",t=>t.object.sha256="0".repeat(64),"object.accepted"],
  ["wrong_object_git",t=>t.object.git_blob="0".repeat(40),"object.accepted"],
  ["wrong_original_run",t=>t.original_run+=1,"origin.run"],
  ["wrong_original_head",t=>t.original_head="0".repeat(40),"origin.head"],
  ["wrong_artifact",t=>t.artifact_id+=1,"artifact.artifact_id"],
  ["wrong_package",t=>t.package.sha256="0".repeat(64),"artifact.package"],
  ["raw_over_capacity",t=>{t.object.bytes=64*16384+1;t.raw_chunk_count=65;t.last_chunk_bytes=1;},"limits.rawCapacity"]
 ];
 const results=cases.map(([name,mutate,expectedFailure])=>{
  const t=JSON.parse(input.target);mutate(t);
  const g=generate(input.basis_controller,input.basis_workflow,t),m=JSON.parse(input.manifest),d=JSON.parse(input.delta);
  for(const k of ["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source"])m[k]=t[k];
  m.controller=H(g.controller);m.workflow=H(g.workflow);m.original_receipt=t.receipt;m.root_adoption=t.adoption;
  d.after=H(g.controller);d.spans=[g.span];
  const report=check({...input,target:JSON.stringify(t),manifest:JSON.stringify(m),controller:g.controller,workflow:g.workflow,delta:JSON.stringify(d)},H);
  const failed=report.failures.map(x=>x.name);return{name,expectedFailure,rejected:failed.includes(expectedFailure),failed};
 });
 return{schema:"P196_SUPPORT67CA_TRANSPORT_COHERENT_NEGATIVES_V1",cases:results.length,rejected:results.filter(x=>x.rejected).length,failures:results.filter(x=>!x.rejected),results,
 qualification:"Current target/constants/manifest/delta coherently rebound; rejection required at the actual original record or unchanged capacity gate. No native/payload operation."};
})