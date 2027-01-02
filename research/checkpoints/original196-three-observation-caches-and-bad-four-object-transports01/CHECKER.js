function checkFourOriginalZlibTransports(texts,H) {
 const canon=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b);
 const checks=[],q=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},get=n=>JSON.parse(texts[n].text);
 for(const[n,t]of Object.entries(texts))q("complete_text:"+n,eq(H(t.text),t.identity));
 const rows=get("rows"),basis=texts.basis_controller.text,wf=texts.basis_workflow.text,bm=get("basis_manifest");
 const cval=(c,n)=>{const m=c.match(new RegExp("^"+n+" = (.+)$","m"));if(!m)throw Error(n);return JSON.parse(m[1]);};
 const expected=[
 ["terminal","36a6d71bc5b83742319422d6bd15477a94f296ff","eec865ee6618cc2a44096c01385e08d77f28b07d","d21b6d01a553b097ea315ac6e437cbadc44b3249",18461779796,73,0],
 ["middle","b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6","9cf848ff16231eff93f6fa2bf622dd6e7a28214e","cc7698df410e71e4725a7998f4aa89f8ee1a5d6c",18463555048,148,0],
 ["start","196942d7e5039321c1b00cdd3105b292d8b4b915","210b89b3445bdf458cac27bbafe006f8353873c0","302d938dc0145573690d0ab01dbbaa076d572f72",18463765254,274,3],
 ["bad","f66276ad5134aef8292251d85c426f079b8e161d","2a990cf7bbf51419ebcf38387a65357113cc663b","c6cf8203e96d6f2c70cdccdd25bb90aa5c28f020",18460511940,11,11]];
 q("fixed_four_selection",eq(rows.map(r=>r.key),expected.map(e=>e[0])));
 q("distinct_four_prefixes",new Set(rows.map(r=>r.prefix)).size===4&&new Set(rows.map(r=>r.workflow_path)).size===4);
 q("executed_basis_controller",H(basis).git_blob==="f2da74f488b47e7a445ac3e43058a3e14379e122");
 q("executed_basis_workflow",H(wf).git_blob==="035ef604641994d73c07befc8766b93ee52a03fd");
 q("exact_prepared_basis",texts.basis_manifest.identity.git_blob==="484f050701a6465d93c4ae1d586523afe2a35eb2");
 q("exact_closed_basis_review",texts.basis_review.identity.git_blob==="63caa982c70b9fb9dca4c05ec0b19b4caeca18eb");
 q("successful_basis_transport",texts.basis_success.identity.git_blob==="8d15e73b9961686bb208afffcd7050a0ae289249"&&get("basis_success").status==="EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION");
 q("cache_adoption_pin",texts.cache_adoption.identity.git_blob==="a15f790582efc8d7cc28cd7f91b4d05da3fc9b85");
 q("bad_correction_adoption_pin",texts.bad_adoption.identity.git_blob==="f76a6d38d8b55514fe9e2788aade70dcf40ee5ad");
 const gen=Function(texts.generator.text+";return specializeObservationObjectTransport;")();
 const functions=c=>[...c.matchAll(/^(?:    )?def ([A-Za-z0-9_]+)\(/gm)].map(m=>m[1]),fn=functions(basis);
 for(let i=0;i<rows.length;i++){
  const row=rows[i],k=row.key,e=expected[i],r=get(k+"_receipt"),a=get(k==="bad"?"bad_adoption":"cache_adoption"),c=texts[k+"_controller"].text,w=texts[k+"_workflow"].text,m=get(k+"_manifest"),d=get(k+"_delta"),b=r.original_entry.binding,car=r.compile_carrier;
  const t=(n,p)=>q(k+":"+n,p);
  t("fixed_source_object_receipt",r.source.git_blob===e[1]&&r.object.git_blob===e[2]&&row.receipt.git_blob===e[3]&&row.artifact_id===e[4]);
  t("full_source_identity",eq(row.source,r.source)&&eq(H(r.exact_source_utf8),row.source));
  t("full_object_identity",eq(row.object,r.object));
  t("raw_original_receipt_pin",eq(row.receipt,texts[k+"_receipt"].identity));
  t("adoption_pin",eq(row.adoption,texts[k==="bad"?"bad_adoption":"cache_adoption"].identity));
  t("original_run_head_job",String(row.original_run)===car.run&&row.original_head===car.head&&row.original_head===r.source_commit&&String(b.run_id)===String(row.original_run)&&b.job_id===row.original_job&&b.head===row.original_head&&Number(a.run)===row.original_run&&Number(a.job)===row.original_job&&a.head===row.original_head);
  t("original_binding_source",eq(b.source,row.source)&&b.module===row.module&&r.module===row.module&&b.max_original_compiler_entries===1);
  t("one_original_invocation",r.invocations===1&&row.qualification.source_invocations===1&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
  t("all_three_original_processes_zero",Object.keys(r.stages).length===3&&["compile","official_checker","imported_axiom_audit"].every(n=>r.stages[n].exit_code===0&&r.stages[n].wall_timeout===false&&r.stages[n].process_created===true));
  t("source_and_original_preservation",eq(r.source_after,row.source)&&r.compile_preserved_before_checker===true&&r.provider_source_objects_unchanged===true);
  t("complete_compile_carrier",row.artifact_id===car.artifact_id&&row.artifact_name===car.artifact_name&&eq(row.outer_archive,car.outer_archive)&&eq(row.package,car.package)&&row.package_member===car.package_member&&car.immutable_overwrite===false);
  t("original_compile_upload_zero",car.transport.exit_code===0&&car.transport.wall_timeout===false&&eq(car.transport.package,row.package)&&car.transport.artifact_name===row.artifact_name);
  t("exact_member_paths",row.source_member==="source/"+row.module.replaceAll(".","/")+".lean"&&row.object_member==="object/"+row.module.replaceAll(".","/")+".olean");
  t("original_receipt_status_preserved",row.qualification.original_receipt_status===r.status&&row.qualification.original_receipt_unchanged===true);
  if(k!=="bad"){
   const ar=a.accepted.find(x=>x.module===row.module);
   t("actual_original_PASS",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status&&r.inline_axiom_audit.passed===true&&r.imported_axiom_audit.passed===true);
   t("complete_adopted_original_tuple",!!ar&&eq(ar.source,row.source)&&eq(ar.object,row.object)&&eq(ar.receipt,row.receipt)&&ar.compile_artifact===row.artifact_id&&ar.verification_status===r.status&&ar.type_count===e[5]&&ar.audit_count===e[6]&&ar.native_reentry_authorized===false);
   t("accepted_imported_scope",r.imported_api_type_checks.passed===true&&r.imported_api_type_checks.names.length===e[5]&&r.imported_axiom_audit.reports.length===e[6]);
  }else{
   t("raw_rejection_kept_literal",r.status==="IMPORTED_AXIOM_AUDIT_REJECTED"&&r.verification_status===r.status&&r.imported_axiom_audit.passed===false&&a.original_controller_status===r.status&&a.original_receipt_unchanged===true);
   t("distinct_corrected_adoption",a.status==="ACCEPTED_ORIGINAL_COMPILE_KERNEL_AND_EXACT_TYPED_IMPORTED_AXIOMS_WITH_METADATA_CORRECTION"&&row.qualification.root_adoption_status===a.status);
   t("corrected_same_original_tuple",eq(a.source,row.source)&&eq(a.object,row.object)&&eq(a.original_receipt,row.receipt)&&eq(a.compile_carrier,car));
   t("eleven_actual_wrapper_reports",a.exact_corrected_imported_audit.passed===true&&a.exact_corrected_imported_audit.reports.length===11&&eq(a.exact_corrected_imported_audit.expected,a.exact_corrected_imported_audit.reports.map(x=>x.name))&&a.exact_corrected_imported_audit.expected.every(n=>n.startsWith(row.module+"Audit."))&&a.full_type_assertions===11);
   t("same_object_no_recompile",a.all_original_process_exit_codes_zero===true&&a.official_same_object_kernel_pass===true&&a.provider_objects_and_runtime_unchanged===true&&a.source_invocations===1&&a.source_recompilations===0);
   t("closed_correction_peer",a.distinct_original_evidence_peer.git_blob==="3f4a9ef7f8378a074cc49ff61f4a48452cd587a5"&&a.peer_complete_API.git_blob==="c281979d48896d553076c5639a709ec30b083049"&&eq(row.qualification.correction_peer,a.distinct_original_evidence_peer)&&eq(row.qualification.correction_api,a.peer_complete_API));
   t("legacy_field_does_not_rewrite_raw_record",c.includes('"original_full_PASS_receipt": ORIGINAL_RECEIPT')&&cval(c,"ORIGINAL_RECEIPT").git_blob===e[3]&&cval(c,"ROOT_ADOPTION").git_blob===texts.bad_adoption.identity.git_blob);
  }
  const g=gen(basis,wf,bm,row,H);
  t("exact_generator_controller",g.controller===c);t("exact_generator_workflow",g.workflow===w);t("exact_generator_manifest",eq(g.manifest,m));t("exact_generator_delta",eq(g.delta,d));
  t("one_constant_block",d.controller_spans.length===1);
  const sp=d.controller_spans[0],p=sp.start_utf16;
  t("exact_forward_delta",basis.slice(p,p+sp.before.length)===sp.before&&basis.slice(0,p)+sp.after+basis.slice(p+sp.before.length)===c);
  t("exact_inverse_delta",c.slice(p,p+sp.after.length)===sp.after&&c.slice(0,p)+sp.before+c.slice(p+sp.after.length)===basis);
  t("all_runtime_bytes_literal",c.slice(c.indexOf("FRAME_PREFIX = "))===basis.slice(basis.indexOf("FRAME_PREFIX = "))&&c.slice(0,c.indexOf("PREFIX = "))===basis.slice(0,basis.indexOf("PREFIX = ")));
  t("all_function_inventory_literal",eq(functions(c),fn));
  t("all_request_process_limits_literal",eq(cval(c,"LIMITS"),bm.limits)&&eq(m.limits,bm.limits));
  t("output_caps_literal_except_exact_decoded_size",row.mode==="BOUNDED_ZLIB_GIT"&&eq(row.output_transport,{...bm.output_transport,maximum_decoded_bytes:row.object.bytes+1})&&eq(cval(c,"OUTPUT_TRANSPORT"),row.output_transport)&&eq(m.output_transport,row.output_transport));
  t("existing_archive_bounds",row.object.bytes+row.source.bytes+1048576<bm.limits.tar_bytes&&row.outer_archive.bytes<bm.limits.tar_bytes&&row.package.bytes<bm.limits.tar_bytes);
  t("actual_payload_honestly_pending",row.qualification.compressed_payload_identity===null&&row.qualification.actual_chunk_count===null&&row.qualification.raw_git_object_available===false);
  t("exact_manifest_keyset",eq(Object.keys(m).sort(),Object.keys(bm).sort()));
  t("prepared_not_frozen",m.status==="PREPARED_PENDING_DISTINCT_ROOT_TRANSPORT_REVIEW"&&m.distinct_root_review===null&&m.no_proof_execution===true);
  t("complete_current_identities",eq(m.controller,H(c))&&eq(m.workflow,H(w)));
  t("all_target_fields_exact",["prefix","workflow_path","original_run","original_head","artifact_id","artifact_name","outer_archive","package","package_member","object","object_member","source","output_transport"].every(n=>eq(m[n],row[n]))&&eq(m.original_receipt,row.receipt)&&eq(m.root_adoption,row.adoption));
  t("five_exact_archive_members",eq(m.allowed_members,[row.source_member,"compile_receipt.json","compile.stdout.txt","compile.stderr.txt",row.object_member].sort()));
  t("workflow_ACTIVATE_only_namespace",w.includes(row.prefix+"/ACTIVATE.json")&&w.includes("run: python3 "+row.prefix+"/transport.py")&&!w.includes(bm.prefix)&&!w.includes("workflow_dispatch")&&!w.includes("upload-artifact"));
  t("read_only_workflow_finite_job",w.includes("contents: read")&&w.includes("actions: read")&&w.includes("timeout-minutes: 6"));
  t("two_field_freeze",(()=>{const f=JSON.parse(JSON.stringify(m));f.status="ROOT_FROZEN_FOR_ONE_TRANSPORT";f.distinct_root_review={git_blob:"0".repeat(40),bytes:1,sha256:"0".repeat(64)};return Object.keys(m).filter(n=>!eq(m[n],f[n])).join(",")==="status,distinct_root_review";})());
 }
 return {schema:"P196_THREE_CACHES_BAD_ORIGINAL_ZLIB_TRANSPORT_CHECKS_V1",status:"PASS",count:checks.length,checks,function_inventory:fn,scope:"Pure-JS saved-record and constant-only integration review. No Python, payload, original endpoint, proof, native or ref action."};
}
