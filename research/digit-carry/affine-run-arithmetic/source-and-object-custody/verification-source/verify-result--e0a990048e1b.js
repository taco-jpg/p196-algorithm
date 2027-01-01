function verifyAffineArtifactResult(E, files, H, decodeBase64) {
  const checks=[], ck=(label,pass)=>checks.push({label,pass:!!pass});
  const by=new Map(files.map(f=>[f.path,f]));
  const eq=H.equal;
  function bytes(f){return f.encoding==="base64"?new Uint8Array(decodeBase64(f.content)):new Uint8Array(H.utf8(f.content));}
  function pinBytes(b){const h=new Uint8Array(H.utf8("blob "+b.length+"\0")),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:H.sha1(g),bytes:b.length,sha256:H.sha256(b)};}
  function file(p){const f=by.get(p);if(!f)throw Error("Missing original member "+p);return f;}
  function json(p){const f=file(p);if(f.encoding!=="utf-8")throw Error("Expected text "+p);return JSON.parse(f.content);}
  const r=json("RESULT.json"),inv=json("OUTPUT_INVENTORY.json"),c=json("ACTIVATION_CUSTODY.json");
  const m=json("MANIFEST.json"),a=json("AUTHORITY.json"),s=json("authority_inputs/SELECTION.json");
  const p=json("ARCHIVE_PROVENANCE.json"),req=json("ARCHIVE_REQUEST.json"),four=json("ORIGINAL_FOUR_RESTORE_RESULT.json");
  const src=json("source_0/RECEIPT.json"),aud=json("fresh_guards_audit/RECEIPT.json"),runtime=json("RUNTIME.json");
  ck("Unique actual emitted paths",by.size===files.length);
  for(const f of files)ck("Actual bytes "+f.path,eq(pinBytes(bytes(f)),f.pin));
  ck("Original terminal success",E.run.status==="completed"&&E.run.conclusion==="success"&&E.job.status==="completed"&&E.job.conclusion==="success");
  ck("Original run and head",E.run.id===53064314278&&E.job.id===164316522205&&E.job.run_id===E.run.id&&E.run.head_sha===E.head&&E.run.run_attempt===1);
  ck("Actual custody",c.run_id===E.run.id&&c.activation_commit===E.head&&c.stage_commit===E.stage&&c.run_attempt===1);
  for(const [k,path]of [["activation","ACTIVATE.json"],["authority","AUTHORITY.json"],["manifest","MANIFEST.json"],["selection","authority_inputs/SELECTION.json"]])ck("Exact control "+k,eq(file(path).pin,E.pins[k]));
  ck("Exact controller and workflow",eq(c.controller,E.pins.controller)&&eq(c.workflow,E.pins.workflow));
  ck("Whole literal selection",eq(s,E.selection));
  ck("No controller exception",!by.has("EXCEPTION.json"));
  ck("Exact success outcome",r.schema==="P196_AFFINE_ARTIFACT_RESTORATION_RESULT_V1"&&r.status==="FOUR_ORIGINAL_COPIES_AND_FRESH_GUARDS_ARTIFACT_READY");
  ck("Final input identities",eq(r.manifest,E.pins.manifest)&&eq(r.selection,E.pins.selection));
  ck("One original acquisition",r.original_archive_acquisitions===1&&p.archive_acquisitions===1&&req.archive_download_attempt===1&&inv.archive_download_attempts===1);
  ck("No original metadata or run requery",r.old_metadata_requeries===0&&p.old_metadata_requeries===0&&req.additional_old_metadata_requests===0&&req.old_run_job_log_requests===0);
  ck("Exact known original archive",p.artifact_id===17802523155&&p.original_run_id===51672306143&&p.original_job_id===159727422027&&p.original_run_attempt===1&&p.source_commit==="5489657dad776ea2b8241b3f4adad6cfe9c4189a");
  ck("Exact archive body identity",p.archive.bytes===m.archive.artifact_bytes&&p.archive.sha256===m.archive.zip_sha256&&eq(p.saved_metadata,m.saved_artifact_metadata));
  ck("Exact frozen authority archive",p.archive.bytes===a.archive.bytes&&p.archive.sha256===a.archive.sha256&&p.artifact_id===a.archive.artifact_id);
  ck("Only original ZIP body omitted",inv.only_artifact_only_path==="original_history289.zip"&&inv.files.filter(x=>!x.cloud_payload_required).length===1);
  ck("Complete original final inventory",inv.inventory_self_excluded===true&&inv.file_count===inv.files.length&&inv.files.length===files.length&&inv.files.length===52);
  for(const row of inv.files){if(row.cloud_payload_required)ck("Inventory original "+row.path,by.has(row.path)&&eq(by.get(row.path).pin,row.pin)&&row.artifact_retained===true);else ck("Retained original archive",row.path===inv.only_artifact_only_path&&row.artifact_retained===true&&eq(row.pin,p.archive));}
  ck("No extra emitted member",files.every(f=>f.path==="OUTPUT_INVENTORY.json"||inv.files.some(x=>x.path===f.path&&x.cloud_payload_required)));
  ck("Four original copies",r.original_copies.length===4&&four.objects===4&&four.status==="COMPLETE_EXACT_COPY_ONLY"&&eq(four.providers,r.original_copies));
  ck("Original copies have no execution credit",four.source_or_type_invocations===0&&four.ledger_writes===0&&four.new_full_public_type_credit===0&&four.new_mathematical_credit===0);
  const ready=new Set(["Std"]);
  for(let j=0;j<4;j++){
    const row=r.original_copies[j],expected=E.selection.copies[j];
    ck(row.module+" original scope",row.module===expected.module&&eq(row.source,expected.source)&&eq(row.imports,expected.imports)&&row.status==="EXACT_ORIGINAL_OBJECT_COPIED");
    ck(row.module+" original key",row.original_accepted_key===expected.expected_original_key&&row.recomputed_key===expected.expected_original_key);
    ck(row.module+" original object SHA",row.object.sha256===expected.expected_original_object_sha256);
    ck(row.module+" original ZIP provenance",eq(row.original_zip,p.archive));
    ck(row.module+" topological imports",row.imports.every(x=>ready.has(x)));
    ck(row.module+" no recompilation or new credit",row.source_or_type_invocations===0&&row.new_mathematical_credit===0&&row.new_full_public_type_credit===0&&row.ledger_entries_created_or_modified===false);
    const retained=Object.values(row.retained);
    for(const item of retained)ck(row.module+" retained "+item.path,by.has(item.path)&&eq(file(item.path).pin,item.pin));
    ck(row.module+" full source payload",retained.some(x=>x.path.endsWith(".lean")&&eq(x.pin,row.source)));
    ck(row.module+" full object payload",retained.some(x=>x.path.endsWith(".olean")&&eq(x.pin,row.object)));
    ck(row.module+" actual copy receipt",eq(json("original_copy_receipts/"+String(j).padStart(2,"0")+".json"),row));
    if(row.optional_trace)ck(row.module+" optional trace retained",retained.some(x=>x.path.endsWith(".trace")&&eq(x.pin,row.optional_trace)));
    ready.add(row.module);
  }
  for(const [name,expectedSHA]of Object.entries(m.metadata_members)){const f=file("original_archive_metadata/"+name);ck("Original archive metadata "+name,f.pin.sha256===expectedSHA&&eq(four.metadata[name],f.pin));}
  const g=r.fresh_guards,target=E.selection.build_target,started=json("source_0/PROCESS_STARTED.json"),consumed=json("source_0/SOURCE_CONSUMED.json");
  ck("Original consumed source exact",eq(consumed.target,target)&&consumed.reentry_allowed===false&&consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
  ck("One actual dependency process",started.pid>0&&started.dependency_cache_compiler_invocations===1&&started.new_guard_source_compiler_invocations===0&&eq(started.source,target.source));
  ck("Unchanged Guards full source",eq(file("source_0/SOURCE.lean.txt").pin,target.source)&&g.source_body_changes===0&&eq(g.source,target.source));
  ck("Guards topological import",target.imports.every(x=>ready.has(x)));
  ck("Guards exact successful build",src.status==="PASS"&&src.exit_code===0&&src.role==="dependency_cache_rebuild"&&src.dependency_cache_compiler_invocations===1&&src.new_guard_source_compiler_invocations===0&&src.adoptable_object===true&&eq(src.source,target.source));
  ck("No new old object identity assertion",g.original_object_identity===null&&g.fresh_object_original_key_equality_claimed===false&&g.historical_accepted_key===target.original_accepted_key);
  ck("Fresh Guards complete actual object",eq(file("source_0/Guards.olean").pin,src.candidate_object)&&eq(src.candidate_object,g.fresh_object));
  ck("Same actual source and audit receipts",eq(g.source_build_receipt,src)&&eq(g.named_artifact_audit,aud)&&eq(g.source_receipt.pin,file(g.source_receipt.path).pin)&&eq(g.artifact_audit_receipt.pin,file(g.artifact_audit_receipt.path).pin));
  ck("One fresh object audit",aud.status==="PASS"&&aud.exit_code===0&&eq(aud.source,E.selection.artifact_audit.source)&&aud.public_type_count===0&&aud.structure_field_count===0&&aud.accepted_provider_source_invocations===0&&aud.original_subject_proof_recompilations===0);
  ck("Exact audit driver payload",eq(file("fresh_guards_audit/AUDIT.lean.txt").pin,E.selection.artifact_audit.source));
  const auditEntry=json("fresh_guards_audit/AUDIT_ENTRY.json");
  ck("Same exact entered audit",eq(auditEntry.source,aud.source)&&eq(auditEntry.command,aud.command)&&auditEntry.automatic_retry_allowed===false);
  ck("Exact ordered five names",eq(aud.printed_axioms.map(x=>x.declaration),E.selection.artifact_audit.audits)&&aud.printed_axioms.length===5);
  ck("Only standard Lean axioms",aud.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  const stdout=file("fresh_guards_audit/STDOUT.txt").content;
  const parsed=Array.from(stdout.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g),x=>({declaration:x[1],axioms:x[2].trim()?x[2].split(",").map(y=>y.trim()):[]}));
  ck("Actual printed names and axioms",eq(parsed,aud.printed_axioms));
  for(const [folder,receipt]of [["source_0",src],["fresh_guards_audit",aud]])for(const stream of ["stdout","stderr"]){const f=file(folder+"/"+stream.toUpperCase()+".txt");ck(folder+" "+stream+" bytes",f.pin.bytes===receipt[stream].bytes&&f.pin.sha256===receipt[stream].sha256);}
  ck("Exact official runtime",eq(runtime.archive,m.runtime.archive)&&eq(runtime.executable,m.runtime.executable)&&eq(runtime.hydration_receipt,m.runtime.hydration_pin)&&runtime.version_from_original===m.runtime.version&&runtime.version_probe_invocations===0);
  ck("Strict count and credit summary",r.unchanged_guards_source_invocations===1&&r.fresh_guards_import_audit_attempts===1&&r.copied_provider_source_type_invocations===0&&r.new_mathematical_credit===0&&r.new_full_public_type_credit===0&&r.original_registry_or_ledger_writes===0&&r.guard27_changes===0&&r.automatic_retry_allowed===false);
  const findings=checks.filter(x=>!x.pass);
  return {schema:"P196_AFFINE_RESTORATION_ROOT_RESULT_VERIFICATION_V1",status:findings.length?"EVIDENCE_MISMATCH_NO_ADOPTION":"EXACT_FOUR_COPIES_AND_FRESH_GUARDS_ARTIFACT_VERIFIED",comparisons:checks.length,checks,findings,original_copies:r.original_copies,fresh_guards:g,original_archive:p.archive,new_mathematical_credit:0,new_full_type_credit:0};
}