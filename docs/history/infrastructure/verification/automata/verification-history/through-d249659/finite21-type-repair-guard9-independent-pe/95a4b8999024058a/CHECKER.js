function(I,H){
 const cs=[],ck=(id,ok)=>cs.push({id,ok:!!ok}),eq=(id,a,b)=>ck(id,H.equal(a,b));
 const A=JSON.parse(I.api.raw),A0=JSON.parse(I.old_api.raw),D=JSON.parse(I.inverse.raw),M=JSON.parse(I.map.raw),R=JSON.parse(I.receipt.raw),Q=JSON.parse(I.qualified.raw),T=JSON.parse(I.type_receipt.raw),P=JSON.parse(I.acceptance.raw);
 const audit=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),n="Agent107.FoldedTransducer.Word";
 for(const k of ["source","old_api","old_driver","driver","api","inverse","map","author_checks","stdout","receipt","qualified","type_receipt","acceptance"]){eq("identity:"+k,H.textPin(I[k].raw),I[k].pin);ck("readback:"+k,I[k].readback===true);}
 eq("inverse:before_pin",D.before,I.old_driver.pin);eq("inverse:after_pin",D.after,I.driver.pin);eq("inverse:before_text",D.before_text,I.old_driver.raw);eq("inverse:after_text",D.after_text,I.driver.raw);ck("inverse:four",D.operations.length===4);
 let forward=I.old_driver.raw;
 for(const op of D.operations){
  eq("span:"+op.offset_utf16+":old",forward.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);
  ck("span:"+op.offset_utf16+":bare",op.before==="Word");ck("span:"+op.offset_utf16+":qualified",op.after===n);
  forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);
  eq("span:"+op.offset_utf16+":new",forward.slice(op.offset_utf16,op.offset_utf16+op.after.length),op.after);
 }
 eq("inverse:complete_forward",forward,I.driver.raw);
 let back=I.driver.raw;for(const op of [...D.operations].reverse()){back=back.slice(0,op.offset_utf16)+op.before+back.slice(op.offset_utf16+op.after.length);}
 eq("inverse:complete_reverse",back,I.old_driver.raw);
 eq("repair:whole_only_four_qualifications",I.old_driver.raw.replace(/\bWord\b/g,n),I.driver.raw);ck("repair:four_qualified",(I.driver.raw.match(/Agent107\.FoldedTransducer\.Word/g)||[]).length===4);ck("repair:no_bare_word",!/\bWord\b/.test(I.driver.raw.replaceAll(n,"TYPE")));
 eq("source:unchanged",D.unchanged_source,I.source.pin);eq("source:whole_text",A.subject.source_text,I.source.raw);eq("source:pin",A.subject.source,I.source.pin);eq("source:all_subject_fields",A.subject,A0.subject);
 eq("source:all_public_contracts",A.own_declarations,A0.own_declarations);eq("source:all_private_contracts",A.private_declarations,A0.private_declarations);eq("source:all_ordered_audits",A.ordered_audits,A0.ordered_audits);
 for(const d of [...A.own_declarations,...A.private_declarations]){
  eq("contract:"+d.name+":source",d.source,I.source.pin);eq("contract:"+d.name+":header_hash",H.textPin(d.full_header),d.header_identity);eq("contract:"+d.name+":body_hash",H.textPin(d.full_declaration),d.declaration_identity);eq("contract:"+d.name+":extent",I.source.raw.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
 }
 ck("types:14",(I.driver.raw.match(/^example\b/gm)||[]).length===14);eq("types:api_count",A.imported_type_driver.public_type_count,14);eq("types:pin",A.imported_type_driver.source,I.driver.pin);eq("types:whole_driver",A.imported_type_driver.source_text,I.driver.raw);eq("types:old_pin",A0.imported_type_driver.source,I.old_driver.pin);
 const body=s=>s.split(/^example /m).slice(1).map(x=>x.split(":=")[1].split(/^\s*#print|^end/m)[0].trim());eq("types:all_same_terms",body(I.driver.raw),body(I.old_driver.raw));
 eq("types:audits_literal",audit(I.driver.raw),audit(I.old_driver.raw));eq("types:audits_api",audit(I.driver.raw),A.ordered_audits);eq("types:audits_driver_contract",audit(I.driver.raw),A.imported_type_driver.audits);ck("types:8_audits",audit(I.driver.raw).length===8);
 ck("types:noncomputable",/^noncomputable section$/m.test(I.driver.raw)&&/\nend\n$/.test(I.driver.raw));ck("types:only_import",I.driver.raw.startsWith("import P196.OriginalArithmeticGuard.GrowingOddWitnesses\n")&&(I.driver.raw.match(/^import /gm)||[]).length===1);
 ck("types:literal_original_alias",I.definition_context.numeric.raw.includes("abbrev Word := Agent107.FoldedTransducer.Word"));ck("types:actual_Word_structure",I.definition_context.defs.raw.includes("structure Word where"));
 const restored=JSON.parse(JSON.stringify(A));restored.schema=A0.schema;restored.status=A0.status;restored.imported_type_driver.source=A0.imported_type_driver.source;restored.imported_type_driver.source_text=A0.imported_type_driver.source_text;delete restored.measured_type_repair;eq("api:no_other_changes",restored,A0);
 eq("measured:inverse",A.measured_type_repair.inverse,I.inverse.pin);eq("measured:stdout",A.measured_type_repair.stdout,I.stdout.pin);eq("measured:source_receipt",A.measured_type_repair.source_receipt,I.receipt.pin);eq("measured:type_receipt",A.measured_type_repair.type_receipt,I.type_receipt.pin);
 ck("measured:run_job",D.original_run===52959955222&&D.original_job===163970103484);ck("measured:four_errors",(I.stdout.raw.match(/error: ambiguous, possible interpretations/g)||[]).length===4);ck("measured:two_Word_alternatives",(I.stdout.raw.match(/P196\.OriginalArithmeticGuard\.Word : Type/g)||[]).length===4&&(I.stdout.raw.match(/Agent107\.FoldedTransducer\.Word : Type/g)||[]).length===4);
 for(const line of [22,24,41,63])ck("measured:location:"+line,I.stdout.raw.includes("GrowingOddWitnesses.lean:"+line+":"));
 eq("measured:original_source",R.source,I.source.pin);ck("measured:source_PASS",R.status==="PASS"&&R.exit_code===0&&R.adoptable_object===true);eq("measured:object",D.object,R.candidate_object);eq("measured:source_clean_audits",R.printed_axioms.map(x=>x.declaration),A.ordered_audits);
 ck("measured:original_type_rejected",T.status==="REJECTED"&&T.exit_code===1);eq("measured:old_type_source",T.source,I.old_driver.pin);eq("measured:original_type_stdout",T.stdout,I.stdout.pin);eq("measured:original_qualified_source",Q.original,R);eq("measured:original_qualified_type",Q.imported_type_audit,T);ck("measured:still_quarantined",Q.status==="IMPORT_TYPE_AUDIT_REJECTED"&&Q.usable_fresh_object===false);
 eq("measured:Root_quarantine_source",P.quarantined.source,I.source.pin);eq("measured:Root_quarantine_object",P.quarantined.object,D.object);eq("measured:Root_quarantine_receipt",P.quarantined.qualified_receipt,I.qualified.pin);
 ck("policy:no_proof_replay",D.proof_replay===0&&A.measured_type_repair.source_recompilation_allowed===false);ck("policy:old_type_only",T.original_subject_proof_recompilations===0&&T.accepted_provider_source_invocations===0);
 const bag=Object.fromEntries(Object.values(I).filter(x=>x?.pin&&typeof x.raw==="string").map(x=>[x.pin.git_blob,x]));
 ck("map:six",M.entries.length===6);ck("map:unique",new Set(M.entries.map(x=>x.path)).size===6);
 for(const e of M.entries){const w=bag[e.sha];ck("map:present:"+e.path,!!w);if(w){eq("map:pin:"+e.path,w.pin,e.pin);eq("map:sha:"+e.path,e.sha,w.pin.git_blob);}}
 return {schema:"P196_FINITE21_DRIVER_INDEPENDENT_CHECKS_V1",checks:cs,count:cs.length,failed:cs.filter(x=>!x.ok),source_invocations:0,driver_invocations:0,provider_invocations:0,original_endpoint_requests:0};
}
