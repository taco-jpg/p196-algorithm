(function verifyRejections(base,H,verify) {
 const clone=x=>JSON.parse(JSON.stringify(x)),out=[];
 function mutateEvidence(x,name,fn){
  const e=x.catalogue.accepted_generic_evidence[name],d=JSON.parse(e.full_text);fn(d);
  e.full_text=JSON.stringify(d);e.identity=H.id(e.full_text);
  x.interface.globals.GENERIC_EVIDENCE_PINS[name]=e.identity;
  const i=name.startsWith("inverse")?0:name.startsWith("prefix")?1:null;
  for(const list of [x.interface.globals.GENERIC_PROVIDER_SPECS,x.catalogue.compiled_proof_providers]){
   if(i!==null&&name.endsWith("Receipt"))list[i].qualified_receipt=e.identity;
   if(i!==null&&name.endsWith("Transport"))list[i].transport.transport_receipt=e.identity;
   if(i!==null&&name.endsWith("Physical"))list[i].transport.physical_readback=e.identity;
  }
 }
 const cases=[
 ["extra copied provider",x=>x.catalogue.compiled_proof_providers.push(x.catalogue.compiled_proof_providers[0]),"catalogue.compiled_proof_providers"],
 ["wrong project edge",x=>x.catalogue.project_edges=[],"catalogue.project_edges"],
 ["missing complete evidence",x=>delete x.catalogue.accepted_generic_evidence.prefixPhysical,"evidence.keys"],
 ["modified full-text bytes",x=>x.catalogue.accepted_generic_evidence.inverseReceipt.full_text+=" ","inverseReceipt.fullbytes"],
 ["original invocation count",x=>mutateEvidence(x,"inverseReceipt",r=>r.invocations=0),"inverse.receipt.invocations"],
 ["failed original checker",x=>mutateEvidence(x,"inverseReceipt",r=>r.stages.official_checker.exit_code=1),"inverse.official_checker.exit_code"],
 ["missing original same-run parent",x=>mutateEvidence(x,"prefixReceipt",r=>r.original_entry.resolved_project_providers_before_entry=[]),"prefix.original.resolution"],
 ["lost original reservation zero",x=>mutateEvidence(x,"inverseReceipt",r=>r.original_entry.source_invocations=1),"inverse.entry.source_invocations"],
 ["changed original audit reports",x=>mutateEvidence(x,"prefixReceipt",r=>r.imported_axiom_audit.reports.pop()),"prefix.imported_axiom_audit.report"],
 ["transport attempted proof execution",x=>mutateEvidence(x,"inverseTransport",r=>r.compiler_invocations=1),"inverse.transport.zero.compiler_invocations"],
 ["missing physical byte equality",x=>mutateEvidence(x,"prefixPhysical",r=>r.all_bytes_exact=false),"prefix.physical.all_bytes_exact"],
 ["caller mutation in helper",x=>x.helper=x.helper.replace("local_available.add(p","available.add(p"),"no.caller.mutation"]
 ];
 for(const[name,mutate,expected]of cases){
  const x=clone(base);mutate(x);let failure=null;
  try{verify(x,H);}catch(e){failure=e.message;}
  if(failure!==expected)throw Error(name+": "+failure);
  out.push({name,rejected:true,actual_failure:failure,expected_failure:expected,matched:true});
 }
 return out;
})