// Static JSON/text qualification checks only; no binary acquisition, Python, compiler or endpoint action.
function checkAcceptedCarryFactor(input, identityOf) {
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const checks=[],ck=(label,test)=>{checks.push({label,passed:test===true});if(test!==true)throw Error(label);};
 const {provider:p,evidence,evidence_pins:pins,runtime,manifest_runtime,standard_object_catalog,transport_controller}=input;
 ck("four exact evidence roles",eq(Object.keys(evidence).sort(),["full_binary_readback","native_receipt","root_adoption","transport_receipt"]));
 const decoded={};
 for(const [name,pin]of Object.entries(pins)){const e=evidence[name];ck("identity "+name,eq(e.identity,pin)&&eq(identityOf(e.full_text),pin));decoded[name]=JSON.parse(e.full_text);}
 const r=decoded.native_receipt,a=decoded.root_adoption,tr=decoded.transport_receipt,rb=decoded.full_binary_readback;
 const PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
 ck("factor module",p.module==="P196.OriginalCountObserver.CarryParityFactor");
 ck("original full source",eq(identityOf(r.exact_source_utf8),p.source));
 for(const key of ["source","source_after"])ck("original "+key,eq(r[key],p.source));
 ck("original object",eq(r.object,p.object));
 ck("original imports",eq(r.imports,p.imports)&&eq(p.imports,["P196.Agent107FoldedTransducer.Agent107TransducerDefs"]));
 ck("original single invocation",r.invocations===1);
 ck("original statuses",r.status===PASS&&r.verification_status===PASS&&r.transport_status==="ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED");
 for(const key of ["source_entry_claim_created","root_original_binding_validated","compile_preserved_before_checker","provider_source_objects_unchanged"])ck(key,r[key]===true);
 for(const key of ["accepted_provider_compiles","accepted_provider_replays"])ck(key,r[key]===0);
 ck("audit cardinalities",r.expected_public_theorem_audits===3&&r.expected_imported_axiom_reports===3&&eq(r.expected_existing_api_type_checks,[]));
 ck("literal imported audit",r.imported_audit_source_utf8===p.imported_audit_source_utf8);
 ck("object versions",r.object_versions.length>0&&r.object_versions.every(v=>eq(v.identity,p.object)));
 ck("three original stages",eq(Object.keys(r.stages).sort(),["compile","imported_axiom_audit","official_checker"]));
 for(const [name,s]of Object.entries(r.stages)){
  ck("stage "+name,s.status==="COLLECTED"&&s.process_created===true&&s.exit_code===0&&s.wall_timeout===false);
  for(const stream of ["stdout","stderr"])ck(name+" "+stream+" full hash",eq(identityOf(s[stream]),s[stream+"_identity"]));
 }
 ck("exact module checker",r.stages.official_checker.stdout.includes("replaying "+p.module));
 function audit(s){const reports=[...(s.stdout+"\n"+s.stderr).matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(m=>({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));return{passed:s.exit_code===0&&!s.wall_timeout&&eq(reports.map(x=>x.name),p.ordered_audits)&&reports.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))),reports,expected:p.ordered_audits};}
 for(const [key,stage]of [["inline_axiom_audit","compile"],["imported_axiom_audit","imported_axiom_audit"]]){const x=audit(r.stages[stage]);ck(key+" reconstructed",x.passed&&eq(x,r[key]));}
 ck("runtime before after",eq(r.runtime_integrity_before,r.runtime_integrity_after));
 const rt=r.runtime_integrity_before;
 ck("runtime exact",rt.status==="EXACT"&&rt.standard_object_count===1471&&eq(rt.standard_catalog,standard_object_catalog)&&rt.lean_sha256===manifest_runtime.lean_binary_sha256&&rt.checker_identity.sha256===runtime.checker_sha256);
 const hits=a.results.filter(v=>v.module===p.module);
 ck("Root original context",a.run_id===p.original_run&&a.head===p.original_head&&a.attempt===1);
 ck("Root exact result",hits.length===1&&eq(hits[0].source,p.source)&&eq(hits[0].object,p.object)&&eq(hits[0].receipt,p.qualified_receipt)&&hits[0].status===PASS&&hits[0].invocations===1&&eq(hits[0].ordered_audits,p.ordered_audits));
 const carrier=r.compile_carrier;
 ck("transport schema status",tr.schema==="P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"&&tr.status==="EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION");
 ck("transport exact original",eq(tr.source,p.source)&&eq(tr.object,p.object)&&eq(tr.controller,transport_controller)&&eq(tr.original_full_PASS_receipt,p.qualified_receipt)&&eq(tr.Root_adoption,p.root_adoption)&&tr.original_run===p.original_run&&tr.original_head===p.original_head);
 for(const key of ["artifact_id","artifact_name","outer_archive","package","package_member"])ck("transport "+key,eq(tr[key],carrier[key]));
 ck("transport member",tr.extracted_member==="object/"+p.module.replaceAll(".","/")+".olean");
 ck("transport chunks",tr.current_attempt===1&&tr.chunk_count===9&&tr.chunk_bytes===16384);
 for(const key of ["compiler_invocations","checker_invocations","source_entries","provider_rebuilds","original_job_log_endpoint_reads","repository_mutations","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"])ck("transport zero "+key,tr[key]===0);
 ck("transport token not forwarded",tr.signed_redirect_authorization_forwarded===false);
 ck("transport request count",tr.requests.length>=3&&tr.requests.length<=4);
 ck("transport first3",eq(tr.requests.slice(0,3).map(x=>x.label),["activation_commit","artifact_metadata","artifact_zip"])&&tr.requests.every(x=>x.method==="GET")&&tr.requests[0].status===200&&tr.requests[1].status===200&&tr.requests.slice(0,3).every(x=>x.authorization_attached===true));
 if(tr.requests.length===4){const f=tr.requests[3];ck("transport redirect",[301,302,303,307,308].includes(tr.requests[2].status)&&f.label==="signed_artifact_zip"&&f.status===200&&f.authorization_attached===false);}else ck("transport direct status",tr.requests[2].status===200);
 ck("readback schema status",rb.schema==="ROOT361_EXACT_ORIGINAL_CARRY_BINARY_READBACK_V1"&&rb.status==="RAW_OBJECT_FULL_PHYSICAL_READBACK_PASS");
 ck("readback exact object",rb.readback_encoding==="base64"&&eq(rb.object,p.object)&&eq(rb.transport_receipt,pins.transport_receipt));
 ck("readback full payload",rb.canonical_base64_characters===4*Math.ceil(p.object.bytes/3)&&rb.readback_full_characters>=rb.canonical_base64_characters&&rb.complete_base64_equal===true&&rb.independent_raw_byte_hashes_match===true);
 ck("readback qualification",eq(rb.original_PASS_receipt,p.qualified_receipt));
 ck("readback publication",rb.publication==="674365b576d4d96377f90caad768185ae1cc5ab7"&&rb.path==="research/checkpoints/original196-carry-factor-object-once-transport01/object/P196/OriginalCountObserver/CarryParityFactor.olean");
 ck("readback actual counters",rb.original_artifact_downloads===1&&rb.new_transport_log_reads===1&&rb.accepted_rebuilds===0&&rb.proof_executions===0&&rb.original_proof_log_reads===0);
 ck("raw Git payload",eq(p.transport,{kind:"RAW_GIT",payload:p.object})&&p.no_compile===true&&p.no_replay===true);
 return{schema:"B581_ACCEPTED_CARRY_FACTOR_QUALIFICATION_CHECKS_V1",status:"ALL_PASS",count:checks.length,checks,qualification:"Full text metadata only. All actual proof and physical-object qualification comes from the original Root receipts. No payload acquisition or native process is performed."};
}