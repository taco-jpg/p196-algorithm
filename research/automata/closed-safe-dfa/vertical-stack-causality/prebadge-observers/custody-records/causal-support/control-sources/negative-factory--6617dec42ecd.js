(function causalSupportTransportNegatives(input,H,generate,check) {
 const cases=[
  ["object_git",t=>t.object.git_blob="0000000000000000000000000000000000000000","object.acceptedIdentity"],
  ["object_sha",t=>t.object.sha256="0".repeat(64),"object.acceptedIdentity"],
  ["object_length",t=>{t.object.bytes+=1;t.output_transport.maximum_decoded_bytes=t.object.bytes+1;},"object.acceptedIdentity"],
  ["original_run",t=>t.original_run+=1,"origin.run"],
  ["artifact_id",t=>t.artifact_id+=1,"artifact.artifact_id"],
  ["package_sha",t=>t.package.sha256="0".repeat(64),"artifact.package"],
  ["source_sha",t=>t.source.sha256="0".repeat(64),"source.acceptedIdentity"],
  ["decoded_sentinel",t=>t.output_transport.maximum_decoded_bytes+=1,"limits.exactDecodedSentinel"]
 ];
 const results=cases.map(([name,mutate,expectedFailure])=>{
  const t=JSON.parse(input.target);mutate(t);
  const g=generate(input.basis_controller,input.basis_workflow,t),m=JSON.parse(input.manifest);
  for(const k of ["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source","output_transport"])m[k]=t[k];
  m.controller=H(g.controller);m.workflow=H(g.workflow);m.original_receipt=t.receipt;m.root_adoption=t.adoption;
  const d=JSON.parse(input.delta);d.spans=[g.controller_delta];
  const j={...input,target:JSON.stringify(t),manifest:JSON.stringify(m),controller:g.controller,workflow:g.workflow,delta:JSON.stringify(d)};
  const r=check(j,H),failures=r.failures.map(x=>x.name);
  return{name,expectedFailure,rejected:failures.includes(expectedFailure),failures,
   qualification:"Target, controller constants, manifest identities and exact delta are coherently rebound; rejection is required at the named actual original-record or exact-bound predicate."};
 });
 return{schema:"P196_CAUSAL_SUPPORT_TRANSPORT_COHERENT_NEGATIVES_V1",cases:results.length,rejected:results.filter(x=>x.rejected).length,failures:results.filter(x=>!x.rejected),results};
})