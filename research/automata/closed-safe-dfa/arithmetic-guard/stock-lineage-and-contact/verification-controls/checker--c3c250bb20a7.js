function reviewSaved59(x,H){
 const findings=[],groups={};let comparisons=0;
 const C=(g,k,v)=>{comparisons++;groups[g]=(groups[g]||0)+1;if(!v)findings.push({group:g,id:k});};
 const E=(a,b)=>H.canonical(a)===H.canonical(b),P=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const R=p=>{if(typeof x.texts[p.git_blob]!=="string")throw Error("Missing "+p.git_blob);return x.texts[p.git_blob];},D=p=>JSON.parse(R(p));
 const imports=t=>Array.from(t.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 const audits=t=>Array.from(t.matchAll(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g),m=>({declaration:m[1],axioms:m[2].split(",").map(v=>v.trim()).filter(Boolean)}));
 for(const t of x.references)C("identity",t.label,P(H.textPin(R(t.pin)),t.pin));
 const d=D(x.descriptor),iv=D(x.inverse),code=R(x.helper),old=R(iv.parent_helper),peer=D(x.parent_peer),m=D(d.original_manifest);
 const a=D(d.authorities.adoption),c=D(d.authorities.custody),i=D(d.authorities.inventory),b=D(d.authorities.batch),k=D(d.authorities.cache),r=D(d.authorities.runtime),obs=D(d.authorities.observation);
 const pool=D(x.actual59),oldPool=D(x.actual58),context=D(x.current962),oldDescriptor=D(d.parent_saved58.component),p=d.providers[0],q=a.source_and_type_admissions[0];
 C("inverse","closed-parent",peer.status==="CLOSED_UNCHANGED_COMPONENT_AND_DELIVERY_NO_EXECUTION"&&E(peer.author_findings,[]));
 C("inverse","parent-subject",P(peer.subject.helper,iv.parent_helper)&&P(peer.subject.descriptor,d.parent_saved58.component));
 C("inverse","whole-before-after",iv.whole_before===old&&iv.whole_after===code&&P(iv.current_helper,x.helper));
 C("inverse","exact70",iv.regions.length===70&&iv.final_binding_regions.length===6);
 let f=old;for(let j=0;j<iv.regions.length;j++){const z=iv.regions[j],n=z.offset_utf16;C("inverse","forward-"+j,f.slice(n,n+z.before.length)===z.before);f=f.slice(0,n)+z.after+f.slice(n+z.before.length);}
 C("inverse","forward-result",f===code);
 f=code;for(let j=iv.regions.length-1;j>=0;j--){const z=iv.regions[j],n=z.offset_utf16;C("inverse","reverse-"+j,f.slice(n,n+z.after.length)===z.after);f=f.slice(0,n)+z.before+f.slice(n+z.after.length);}
 C("inverse","reverse-result",f===old);
 C("descriptor","fixed-copy-scope",d.adoption_bound===true&&d.schema==="P196_GUARD37_ADOPTED_GUARD36_OBJECT_DESCRIPTOR_V1"&&d.status==="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS");
 C("parent","manifest",P(d.parent_saved58.manifest,d.original_manifest));
 C("parent","21literal-bindings",Object.keys(d.parent_saved58.manifest_bindings).length===21);
 for(const [n,v]of Object.entries(d.parent_saved58.manifest_bindings))C("parent",n,E(v,m[n]));
 C("parent","58literal-restoration-and-pool-rows",E(b.restored_original_cache,k.restored_rows)&&E(pool.providers.slice(0,58),oldPool.providers)&&E(b.restored_original_cache.slice(0,49),oldPool.providers.slice(0,49)));
 for(let n=49;n<58;n++){
  const rr=b.restored_original_cache[n],pp=oldPool.providers[n];
  const base=rr.index===n&&rr.module===pp.module&&P(rr.source,pp.source)&&P(rr.object,pp.object)&&E(rr.imports,pp.imports)&&P(rr.original_driver,pp.driver)&&P(rr.original_qualified_receipt,pp.evidence.qualified_receipt)&&rr.original_qualification_scope_unchanged===true&&rr.new_full_public_type_credit===0&&rr.source_compiler_invocations===0&&rr.provider_compiler_invocations===0&&rr.imported_type_audit_invocations===0&&rr.original_endpoint_requests===0&&rr.new_external_archive_acquisitions===0&&rr.old_archive_downloads===0&&rr.historical_registry_or_ledger_writes===0&&P(rr.retained_and_fully_emitted.pin,pp.object);
  const scope=n===49
   ?rr.original_public_types===pp.public_type_count&&E(rr.original_ordered_audits,pp.ordered_audits)&&E(rr.original_qualification_locator,{document:pp.qualification.document,path:pp.qualification.path})&&P(rr.original_qualification_digest,pp.qualification.whole_row_digest)
   :rr.original_public_types===pp.public_types&&E(rr.original_ordered_audits,pp.ordered_source_audits)&&E(rr.original_ordered_audits,pp.ordered_type_audits)&&P(rr.original_qualification_digest,H.textPin(H.canonical(n<54?D(x.prior32_adoption).source_and_type_admissions[n-50]:pp)+"\n"))&&rr.original_qualification_locator.document.git_blob===(n<54?"295c5232332309764bf13e666f6d58a4bcf4af63":"8d7e54643f08c145fe5b9e5702ddbc21e5cce80d")&&E(rr.original_qualification_locator.path,["source_and_type_admissions",n-(n<54?50:54)]);
  C("parent","normalized-scope-"+n,base&&scope);
 }
 C("parent","prior32-original-row-projection",[50,51,52,53].every(n=>{const pp=oldPool.providers[n],original=D(x.prior32_adoption).source_and_type_admissions[n-50],projected={...pp};delete projected.imports;return E(projected,original);}));
 C("parent","58object-bytes",b.restored_original_cache.length===58&&b.restored_original_cache.reduce((n,z)=>n+z.object.bytes,0)===38653904);
 const pairs=[
 ["adoption-schema",a.schema==="P196_GUARD36_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&a.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"],
 ["observation",a.comparisons===2957&&obs.comparisons===2957&&E(a.findings,[])&&E(obs.findings,[])],
 ["custody-schema",c.schema==="P196_ROOT_ORIGINAL36_CUSTODY_V1"&&c.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"],
 ["same-run",c.run_id===a.origin.run_id&&c.run_id===b.run_id&&c.job_id===a.origin.job_id&&c.activation_commit===a.origin.activation_commit&&c.activation_commit===b.head&&c.attempt===a.origin.attempt&&c.attempt===b.attempt&&c.attempt===1],
 ["complete-custody",c.root_authenticated_original_custody===true&&c.complete_output_inventory===true],
 ["partition",a.source_and_type_admissions.length===1&&a.rejected_sources.length===1&&a.consumed.length===2&&a.uninvoked.length===17],
 ["consumed",E(a.consumed,d.original_partition.consumed)],
 ["uninvoked",E(a.uninvoked.map(z=>z.source),d.original_partition.uninvoked_sources)&&E(b.uninvoked.map(z=>z.source),d.original_partition.uninvoked_sources)],
 ["batch-schema",b.schema==="P196_ORIGINAL_GUARD36_COMPLETE_BATCH_V1"&&k.schema==="P196_ORIGINAL_GUARD36_FRESH_CACHE_V1"],
 ["batch-order",E(b.results.map(z=>[z.index,z.status]),[[0,"PASS"],[1,"REJECTED"]])&&E(b.uninvoked.map(z=>z.index),Array.from({length:17},(_,j)=>j+2))],
 ["process-counts",b.source_compiler_invocations===2&&b.new_guard_source_compiler_invocations===2&&b.imported_type_audit_compiler_invocations===1&&b.restored_provider_compiler_invocations===0&&b.dependency_cache_compiler_invocations===0],
 ["cache",E(k.rows,[])&&k.verified_new_guard_objects.length===1],
 ["inventory-counts",E(i.counts,{files:402,chunks:889,raw_bytes:21052695,binary_files:22})&&i.files.length===402&&i.published_unique_blobs.length===352],
 ["runtime",E(r.archive,m.runtime.archive)&&E(r.executable,m.runtime.executable)&&E(r.hydration_receipt,m.runtime.hydration_pin)&&r.version_from_original===m.runtime.version&&r.version_probe_invocations===0],
 ["35zero-entry",E(d.historical35_pre_entry_snapshot,m.guard35_pre_entry_snapshot)],
 ["one-copy",d.providers.length===1&&d.original_targets.length===1&&p.index===58&&p.original_index===0&&q.index===0],
 ["qualified-locator",P(p.qualification.document,d.authorities.adoption)&&E(p.qualification.path,["source_and_type_admissions",0])&&P(H.textPin(H.canonical(q)+"\n"),p.qualification.whole_row_digest)],
 ["qualified-scope",q.status===p.qualification.status&&q.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&q.public_types===5&&p.public_type_count===5&&E(q.ordered_source_audits,p.ordered_audits)&&E(q.ordered_type_audits,p.ordered_audits)&&p.ordered_audits.length===4],
 ["copy-no-credit",p.kind==="ORIGINAL_GUARD36_SOURCE_AND_TYPES_PASS"&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0],
 ["current-boundary",P(d.current_actual59,x.actual59)&&P(d.current_consumption_context,x.current962)&&context.count===962&&E(pool.providers[58],q)],
 ["59total",d.counts.prior_qualified_objects===58&&d.counts.added_original_objects===1&&d.counts.added_object_bytes===278872&&d.counts.total_qualified_objects===59&&d.counts.total_object_bytes===38932776],
 ["payload-total",d.counts.total_payload_bytes===oldDescriptor.counts.total_payload_bytes+278872&&d.counts.fully_emitted_additional_objects===oldDescriptor.counts.fully_emitted_additional_objects+1&&d.counts.fully_emitted_additional_object_bytes===oldDescriptor.counts.fully_emitted_additional_object_bytes+278872],
 ["unchanged-external-scope",d.counts.root361_objects===oldDescriptor.counts.root361_objects&&d.counts.root361_object_bytes===oldDescriptor.counts.root361_object_bytes&&d.counts.old38_omission_payload_bytes===oldDescriptor.counts.old38_omission_payload_bytes&&d.counts.new_full_public_type_credit===0],
 ["native-plus-one",d.counts.native_and_affine_objects===oldDescriptor.counts.native_and_affine_objects+1&&d.counts.native_and_affine_object_bytes===oldDescriptor.counts.native_and_affine_object_bytes+278872]
 ];
 pairs.forEach(([n,v])=>C("authority",n,v));
 for(const n of ["custody","inventory"])C("authority","adoption-"+n,P(a[n],d.authorities[n]));
 C("authority","observation-reference",P(a.observer_result,d.authorities.observation)&&P(a.observer_peer,d.authorities.observer_peer));
 for(const n of ["inventory","batch","cache"])C("authority","custody-"+n,P(c[n],d.authorities[n]));
 C("authority","manifest-reference",P(c.manifest,d.original_manifest));
 for(const n of ["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"])C("authority","zero-"+n,c.execution_facts[n]===0);
 for(const n of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"])C("authority","batch-cache-zero-"+n,b[n]===0&&k[n]===0);
 for(const n of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","guard34_consumption_snapshot","saved_affine_snapshot"])C("snapshots",n,E(b[n],k[n])&&E(b[n],m[n]));
 const members=new Map(i.files.map(z=>[z.path,z.pin]));
 C("inventory","unique402",members.size===402);
 for(const [path,pin]of [["control_evidence/BATCH_RECEIPT.json",d.authorities.batch],["control_evidence/FRESH_CACHE_MANIFEST.json",d.authorities.cache],["control_evidence/RUNTIME.json",d.authorities.runtime]])C("inventory",path,P(members.get(path),pin));
 for(const z of p.original_members)C("inventory",z.path,P(members.get(z.path),z.pin));
 for(const n of ["module","source","object","driver","evidence"])C("provider",n,E(q[n],p[n]));
 C("provider","object-member",E(q.object_member,p.original_object_member));
 const consumed=D(p.evidence.consumed),started=D(p.evidence.started),orig=D(p.evidence.source_receipt),qualified=D(p.evidence.qualified_receipt),auditReceipt=D(p.evidence.type_receipt),entry=D(p.evidence.type_entry),target=d.original_targets[0];
 [
 ["exact-target",E(target,m.build_order[0])&&E(consumed.target,target)],
 ["consumed-status",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&consumed.unknown_outcome_requires_preservation===true],
 ["started",started.module===p.module&&P(started.source,p.source)&&started.pid>0&&started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0],
 ["qualified-is-not-source",p.evidence.qualified_receipt.git_blob!==p.evidence.source_receipt.git_blob&&E(qualified,b.results[0])&&E(qualified.original,orig)&&E(qualified.imported_type_audit,auditReceipt)],
 ["qualified-pass",qualified.module===p.module&&P(qualified.source,p.source)&&qualified.status==="PASS"&&qualified.usable_fresh_object===true],
 ["source-pass",orig.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&orig.status==="PASS"&&orig.exit_code===0&&P(orig.source,p.source)&&P(orig.candidate_object,p.object)&&orig.adoptable_object===true],
 ["source-counts",orig.original_invocations===1&&orig.new_guard_source_compiler_invocations===1&&orig.dependency_cache_compiler_invocations===0&&orig.historical_object_reused===false&&E(orig.limits,m.limits)],
 ["type-pass",E(auditReceipt,b.imported_type_audit_results[0])&&auditReceipt.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&auditReceipt.status==="PASS"&&auditReceipt.exit_code===0],
 ["driver",P(auditReceipt.source,p.driver)&&auditReceipt.public_type_count===5&&auditReceipt.structure_field_count===0&&E(auditReceipt.limits,m.limits)],
 ["type-no-recompile",auditReceipt.accepted_provider_source_invocations===0&&auditReceipt.original_subject_proof_recompilations===0],
 ["type-entry",entry.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&P(entry.source,p.driver)&&E(entry.command,auditReceipt.command)&&E(entry.limits,m.limits)&&entry.automatic_retry_allowed===false],
 ["imports",E(imports(R(p.source)),p.imports)&&E(imports(R(p.driver)),[p.module])],
 ["original-target",P(target.source,p.source)&&P(target.public_type_audit.source,p.driver)&&target.public_type_count===5]
 ].forEach(([n,v])=>C("evidence",n,v));
 for(const [label,receipt]of [["source",orig],["type",auditReceipt]]){
  const out=R(p.evidence[label+"_stdout"]),err=R(p.evidence[label+"_stderr"]);
  for(const [s,t]of [["stdout",out],["stderr",err]]){const h=H.textPin(t),want=receipt[s];C("streams",label+"-"+s,h.bytes===want.bytes&&h.sha256===want.sha256&&(!want.git_blob||h.git_blob===want.git_blob));}
  const rows=audits(out+err);C("streams",label+"-audits",E(rows,receipt.printed_axioms)&&E(rows.map(z=>z.declaration),p.ordered_audits));
  C("streams",label+"-clean",rows.length===4&&rows.every(z=>z.axioms.every(v=>["propext","Classical.choice","Quot.sound"].includes(v))));
 }
 const carrier=D(d.original_carrier_inventory),cat=D(x.old38_catalogue),expected=cat.rows.map(z=>({path:z.retained_path,pin:z.payload})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 C("omission","exact38",carrier.expected_count===38&&carrier.omitted_count===38&&carrier.complete===true&&E(carrier.missing,[])&&carrier.omitted_payload_bytes===20377817);
 C("omission","literal-catalogue",E(carrier.expected,expected)&&E(carrier.retained_and_omitted,expected)&&P(carrier.catalogue.pin,x.old38_catalogue));
 C("omission","no-new-omission",carrier.new_source_type_object_payloads_omitted===0&&carrier.first_carrier_objects===0&&p.retained_path==="saved_guard36/CarrySwitchOriginalFirstReserveLoss.olean"&&!expected.some(z=>z.path===p.retained_path)&&p.cloud_bytes==="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION");
 [
 ["single-function",code.startsWith("def restore_adopted_guard36(m, imports, ready, restored):")&&Array.from(code.matchAll(/^def /gm)).length===1],
 ["no-native-call",!/\b(?:Popen|subprocess|run_source|run_type_audit|os\.system|exec|eval)\s*\(/.test(code)],
 ["checks-before-object",code.indexOf('a["schema"]==')<code.indexOf('obj=get_blob(p["object"])')&&code.indexOf('audits(out.decode')<code.indexOf('obj=get_blob(p["object"])')],
 ["exclusive-install",code.includes('require(not dest.exists(),"Never replace an installed provider")')&&code.includes('with path.open("xb") as stream:')&&code.includes('os.fsync(stream.fileno())')&&code.includes('path.chmod(0o444);check(path.read_bytes(),p["object"]')],
 ["emit-before-ready",code.indexOf('emit_cloud_files(retained.parent)')<code.indexOf('ready[p["module"]]=')&&code.indexOf('p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES')<code.indexOf('ready[p["module"]]=')],
 ["zero-credit",code.includes('"new_full_public_type_credit":0,"source_compiler_invocations":0')&&code.includes('"provider_compiler_invocations":0,"imported_type_audit_invocations":0')&&code.includes('"new_external_archive_acquisitions":0,"original_endpoint_requests":0')],
 ["no-added-allowlist",code.includes('p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST')&&code.includes('p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES')],
 ["result-schema",code.includes('"schema":"P196_GUARD37_ADOPTED_GUARD36_COPY_RESULT_V1"')&&code.includes('save(OUT/"RESTORED_ADOPTED_GUARD36.json",result)')],
 ["no-execution",Object.values(d.execution).every(v=>v===0)&&iv.helper_execution===0&&iv.inherited58_helper_mutations===0]
 ].forEach(([n,v])=>C("code",n,v));
 return{schema:"P196_GUARD37_SAVED59_DISTINCT_COMPONENT_CHECKS_V1",comparisons,groups,findings,subject:{helper:x.helper,descriptor:x.descriptor,inverse:x.inverse},prior_peer:x.parent_peer,counts:{providers:59,object_bytes:38932776,added_provider:1,added_object_bytes:278872,original_types_retained:5,original_audits_retained:4,old_omission_paths:38},execution:{helper:0,source:0,type:0,provider:0,observer:0,binary_or_archive_acquisition:0,original_endpoint:0,ref:0}};
}