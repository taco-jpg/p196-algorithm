function literalCoreNegativeFixtures(base, H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),out=[];
 function one(name,wanted,mutate){const i=clone(base),d=Object.fromEntries(Object.entries(i.PROVIDERS.accepted_core_evidence).map(([k,v])=>[k,JSON.parse(v.full_text)]));mutate(i,d);
 for(const k of ["original_receipt","Root_adoption","original_provider_catalog"]){
   if(k==="Root_adoption"){const row=d.Root_adoption.source_results.find(x=>x.module===i.CORE_PROVIDER_SPEC.module);if(row)row.receipt=i.CORE_EVIDENCE_PINS.original_receipt;}
   const full_text=JSON.stringify(d[k],null,2)+"\n",identity=H(full_text);i.CORE_EVIDENCE_PINS[k]=identity;i.PROVIDERS.accepted_core_evidence[k]={identity,full_text};
 }
 i.CORE_PROVIDER_SPEC.qualification.original_receipt=i.CORE_EVIDENCE_PINS.original_receipt;i.CORE_PROVIDER_SPEC.qualification.Root_adoption=i.CORE_EVIDENCE_PINS.Root_adoption;i.PROVIDERS.compiled_proof_providers=[i.CORE_PROVIDER_SPEC];
 out.push({name,wanted,inputs:i});}
 one("missing available copy","exact six-member available set",(i)=>i.available.pop());
 one("duplicate Core row","complete current selected legacy rows",(i)=>i.PROVIDERS.accepted_pairs=i.PROVIDER_SPECS.slice(1));
 one("old catalog incorrectly promoted to six","original four-provider current prefix",(i,d)=>d.original_provider_catalog.count=6);
 one("changed old runtime","old and current exact runtime",(i,d)=>d.original_provider_catalog.runtime.compiler_sha256="0".repeat(64));
 one("receipt schema collapsed to fresh","exact receipt schema and same source object",(i,d)=>d.original_receipt.schema="FFBA_ROOT361_ORIGINAL_TARGET_V1");
 one("PASS false credit","actual full PASS and one invocation",(i,d)=>d.original_receipt.status="REJECTED");
 one("bool not integer invocation","actual full PASS and one invocation",(i,d)=>d.original_receipt.invocations=true);
 one("original compiler repeated","actual full PASS and one invocation",(i,d)=>d.original_receipt.invocations=2);
 one("original checker timed out","official_checker collected exit0",(i,d)=>d.original_receipt.stages.official_checker.wall_timeout=true);
 one("import audit nonzero","imported_axiom_audit collected exit0",(i,d)=>d.original_receipt.stages.imported_axiom_audit.exit_code=1);
 one("runtime changed after compile","actual runtime stable",(i,d)=>d.original_receipt.runtime_integrity_after.status="CHANGED");
 one("emitted object identity changed","one unchanged preserved object",(i,d)=>d.original_receipt.object_versions[0].identity.git_blob="0".repeat(40));
 one("accepted provider replay","original provider no-replay counters",(i,d)=>d.original_receipt.accepted_provider_replays=1);
 one("audit order swapped","four exact ordered axiom records",(i,d)=>d.original_receipt.inline_axiom_audit.reports.reverse());
 one("foreign axiom","four exact ordered axiom records",(i,d)=>d.original_receipt.imported_axiom_audit.reports[0].axioms=["sorryAx"]);
 one("actual stdout differs","inline and imported actual stdout match four records",(i,d)=>d.original_receipt.stages.compile.stdout+="x");
 one("audit source missing blank line","exact imported program no additional type assertions",(i,d)=>d.original_receipt.imported_audit_source_utf8=d.original_receipt.imported_audit_source_utf8.replace("\n\n","\n"));
 one("old run substituted for accepted run","current accepted binding exact run head job",(i,d)=>d.original_receipt.original_entry.binding.run_id="53236064240");
 one("job changed","current accepted binding exact run head job",(i,d)=>d.original_receipt.original_entry.binding.job_id++);
 one("old status flattened to blocked","old12-field zero-entry authority exact status",(i,d)=>d.original_receipt.original_entry.binding.original_run_authority.status="UNENTERED_BLOCKED");
 one("old native entry invented","old12-field zero-entry authority exact status",(i,d)=>d.original_receipt.original_entry.binding.original_run_authority.original_native_entries=1);
 one("pre-Popen count incorrectly promoted","original pre-Popen zero is distinct from final one",(i,d)=>d.original_receipt.original_entry.source_invocations=1);
 one("runner creates claim","exact readback and exclusive local authority",(i,d)=>d.original_receipt.original_entry.created_by_this_controller=true);
 one("whole25 authority substituted by compact12","complete preserved25 authority remains distinct from binding12",(i,d)=>d.original_receipt.original_entry.original_run_authority=clone(d.original_receipt.original_entry.binding.original_run_authority));
 one("old summary wrapper replaced","compact12 projection of full25 authority exact",(i,d)=>d.original_receipt.original_entry.original_run_authority.original_summary_record={targets:[]});
 one("old summary native entry","old original summary and pre-entry record not collapsed",(i,d)=>d.original_receipt.original_entry.original_run_authority.original_summary_row.invocations=1);
 one("create response uncertainty","actual Root create response custody",(i,d)=>d.original_receipt.original_entry.creation_authority.original_connector_record.response_disposition="UNKNOWN");
 one("checker process guard omitted","all three continuation pre-process checks present",(i,d)=>delete d.original_receipt.continuation_authority_revalidations.official_checker);
 one("pre-process runtime altered","compile continuation exact full immutable revalidation",(i,d)=>d.original_receipt.continuation_authority_revalidations.compile.current_run_id="0");
 one("Root adopts wrong count","Root full Core row exact source object receipt and audits",(i,d)=>d.Root_adoption.source_results[0].invocations=0);
 one("archive original run substitution","compile_carrier exact native run immutable upload",(i,d)=>d.original_receipt.compile_carrier.run="53236064240");
 one("transport retry overwrite","final_carrier exact native run immutable upload",(i,d)=>d.original_receipt.final_carrier.immutable_overwrite=true);
 return out;
}
