function verifyControl010aOriginalProvenance(texts,pins,closure,intake,expectedControls){
 const require=(ok,msg)=>{if(!ok)throw Error(msg);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const json=path=>{require(typeof texts[path]==="string","Missing original JSON "+path);return JSON.parse(texts[path]);};
 const pin=path=>{require(!!pins[path],"Missing original member "+path);return {bytes:pins[path].bytes,sha256:pins[path].sha256};};
 const sha=(path,wanted)=>require(pin(path).sha256===wanted,"Original SHA mismatch "+path);
 for(const [name,p] of Object.entries(expectedControls))require(equal(pin("controls/"+name),{bytes:p.bytes,sha256:p.sha256}),"Frozen control changed "+name);
 const context=json("dependency-context.json");
 require(context.checker_source_commit===closure.runtime.checker_commit,"Checker source changed");
 for(const role of ["lean","checker"])require(context.toolchain[role].sha256===closure.toolchain[role].sha256,"Original native executable changed "+role);
 const originalStandards=Object.fromEntries(closure.standard_imports.map(x=>[x.module,x.sha256]));
 const actualStandards=Object.fromEntries(context.standard_imports.map(x=>[x.module,x.sha256]));
 require(equal(originalStandards,actualStandards),"Standard imports changed");
 sha("runtime_manifest.original.json",closure.runtime.manifest_sha256);
 require(equal(pin("runtime_manifest.original.json"),pin("actual-provider-files/runtime_manifest.json")),"Runtime manifest copied differently");
 const dependencies=[];
 for(const d of closure.modules){
  const actual=context.dependencies[d.module];require(!!actual,"Missing accepted import "+d.module);
  for(const role of ["source","object"])require(equal(actual[role],{bytes:d[role+"_bytes"],sha256:d[role+"_sha256"]}),"Accepted import pin mismatch "+d.module+"/"+role);
  require(equal(pin("original-import-traces/"+d.module+".trace"),{bytes:d.trace_bytes,sha256:d.trace_sha256}),"Original trace provenance mismatch");
  dependencies.push({module:d.module,source:actual.source,object:actual.object,original_accepted_key:d.original_accepted_key});
 }
 const two=json("original-two-imports.json");
 require(two.status==="REUSED_ORIGINAL_ACCEPTED_SOURCE_OBJECTS"&&two.source_object_files===4&&two.original_manifest_members_checked===66,"Original two-import receipt");
 require(two.original_archive_sha256===intake.archive.sha256&&two.original_manifest_sha256===intake.archive.manifest_sha256&&two.original_foundation_receipt_sha256===intake.foundation_acceptance.sha256,"Original two-import provenance");
 require(two.new_compilations===0&&two.new_replays===0&&two.new_mathematical_credit===0&&two.unused_original_f9_not_restored===true&&two.original_traces_kept_as_evidence_only===true&&two.ledger_written===false,"Unexpected original two-import work");
 require(equal(two.original_accepted_keys,Object.fromEntries(closure.modules.slice(0,2).map(x=>[x.module,x.original_accepted_key]))),"Original two-import keys");
 const temporal="P196.Agent119EightFamilies.TemporalResidues",spec=intake.temporal,reuse=json("original-temporal-import.json");
 require(reuse.status==="REUSED_ORIGINAL_CANONICAL_TEMPORAL_ACCEPTANCE"&&reuse.module===temporal,"Original Temporal receipt status");
 require(reuse.original_source_commit===spec.archive.source_commit&&reuse.original_run_id===spec.original_run_id&&reuse.original_job_id===spec.original_job_id&&reuse.original_attempt===1,"Original Temporal execution binding");
 require(reuse.original_archive_git_blob===spec.archive.git_blob&&reuse.original_archive_bytes===spec.archive.bytes&&reuse.original_archive_sha256===spec.archive.sha256&&reuse.original_manifest_sha256===spec.archive.manifest_sha256,"Original Temporal archive binding");
 require(reuse.original_members_checked===85&&reuse.original_receipt_sha256===spec.acceptance_sha256&&reuse.original_canonical_key===spec.original_accepted_key&&reuse.original_import_context_sha256===spec.import_context_sha256,"Original Temporal acceptance binding");
 require(reuse.original_source_object_trace_context_modules_matched===3&&reuse.source_object_files===2&&reuse.original_product_files_preserved===8&&reuse.original_native_stages_preserved===3,"Original Temporal preserved counts");
 require(reuse.canonical_provenance_reinterpreted_as_standalone===false&&reuse.new_compilations===0&&reuse.new_replays===0&&reuse.new_mathematical_credit===0&&reuse.new_trace_files===0&&reuse.new_ledger_entries===0&&reuse.original_trace_kept_as_evidence_only===true&&reuse.ledger_written===false,"Original Temporal proof rerun or relabeling");
 for(const [name,p] of Object.entries(spec.files))require(equal(pin("original-temporal/"+name),p),"Original Temporal product changed "+name);
 for(const s of spec.stages){
  for(const role of ["receipt","log","started"])sha("original-temporal/"+s[role+"_member"],s[role+"_sha256"]);
  const r=json("original-temporal/"+s.receipt_member);
  require(r.returncode===0&&r.timeout===false&&r.interrupted===false&&equal(r.command,s.command)&&r.cwd===s.cwd&&r.log_sha256===s.log_sha256,"Original Temporal stage changed "+s.name);
 }
 sha("original-temporal/"+spec.acceptance_member,spec.acceptance_sha256);
 sha("original-temporal/"+spec.checker_member,spec.checker_sha256);
 sha("original-temporal/"+spec.ledger_member,spec.ledger_sha256);
 sha("original-temporal/"+spec.import_context_member,spec.import_context_sha256);
 sha("original-temporal/"+spec.actual_original_audit_source.member,spec.actual_original_audit_source.sha256);
 const accepted=json("original-temporal/"+spec.acceptance_member);
 require(accepted.status===spec.acceptance_status&&accepted.module===temporal&&accepted.source_commit===spec.archive.source_commit,"Original Temporal actual acceptance");
 require(accepted.declaration_types_changed===false&&accepted.new_mathematical_credit===0&&accepted.ledger_manually_changed===false,"Original Temporal proof provenance");
 require(equal(accepted.observed_axioms,spec.original_observed_axioms)&&equal(accepted.files,spec.files)&&accepted.actual_replay_key===spec.original_accepted_key,"Original Temporal exact result");
 const checker=json("original-temporal/"+spec.checker_member);
 require(checker.source_commit===closure.runtime.checker_commit&&checker.executable_sha256===closure.toolchain.checker.sha256&&checker.toolchain==="leanprover/lean4:v4.19.0","Original Temporal checker identity");
 const ledger=json("original-temporal/"+spec.ledger_member);
 require(Object.keys(ledger).length===2&&!Object.prototype.hasOwnProperty.call(ledger,temporal),"Original Temporal ledger provenance");
 const actual=json("actual-run-identity.json");
 require(actual.source_commit==="d0016967b620b19ebba85ab8215a9b851cc5596a"&&actual.github_run_id==="51691265536"&&actual.github_run_attempt==="1"&&actual.mode==="standalone"&&actual.full_cohort_acceptance_present===true&&actual.canonical_verifier_invoked===false&&actual.canonical_ledger_written===false,"Original run binding");
 return {status:"ORIGINAL_CONTEXT_PROVENANCE_VERIFIED",dependencies,checker_source_commit:context.checker_source_commit,toolchain:context.toolchain,standard_imports:actualStandards,runtime_manifest_sha256:closure.runtime.manifest_sha256,original_temporal_acceptance_sha256:spec.acceptance_sha256,original_temporal_product_files:8,original_temporal_stages_preserved:3,old_native_calls:0,new_trace_files:0,new_ledger_entries:0};
}