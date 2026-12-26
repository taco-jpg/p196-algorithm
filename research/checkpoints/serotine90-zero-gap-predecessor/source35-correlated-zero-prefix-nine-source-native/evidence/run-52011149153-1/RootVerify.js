function verifyNative295(E) {
  const U=Function(E.byte_utility+";return P196RawDataBytes;")();
  const checks=[],check=(condition,label)=>{if(!condition)throw Error("Native295: "+label);checks.push(label);};
  const eq=(a,b,label)=>check(U.equalLosslessValues(a,b),label);
  const id=s=>U.rawIdentity(U.utf8Encode(s)),parse=s=>U.parseLosslessJSON(s).value;
  const R=parse(E.canonical_raw),A=parse(E.acceptance_raw),F=parse(E.imported_raw),I=parse(E.intake_raw),M=parse(E.manifest_raw);
  const run=JSON.parse(E.run_raw),jobs=JSON.parse(E.jobs_raw),provider=JSON.parse(E.provider_raw);
  const source="1f6499c8a51ac0b19f843897c4ef9e30724e27e6",base="8c3bdd72ef22870a3a1add6f2ed9f12616b02243";
  const version="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)";
  eq([run.id,run.run_attempt,run.head_sha,run.status,run.conclusion],[52011149153,1,source,"completed","success"],"actual terminal run");
  eq(jobs.total_count,1,"one job");const job=jobs.jobs[0];
  eq([job.id,job.run_id,job.run_attempt,job.head_sha,job.status,job.conclusion],[160813593027,52011149153,1,source,"completed","success"],"actual terminal job");
  for(let n=1;n<=13;n++){const s=job.steps.find(x=>x.number===n);check(s&&s.status==="completed"&&s.conclusion==="success","successful main stage "+n);}
  eq(provider.artifacts.length,1,"one output artifact");const artifact=provider.artifacts[0];
  eq([artifact.id,artifact.name,artifact.size_in_bytes,artifact.digest,artifact.expired,artifact.workflow_run.head_sha],
    [17936872470,"serotine90-source35-correlated-zero-prefix-nine-source-native-evidence-52011149153-1",2625312658,"sha256:bdc3083b3458bd5ed66e501152f42667418b37fe8241d3b84f740eb1d48cf1c8",false,source],"actual output artifact metadata");
  eq(provider.provider_acquisition,false,"current artifact not acquired");
  for(const [label,record,text] of [["manifest",A.manifest,E.manifest_raw],["canonical report",A.canonical_report,E.canonical_raw],["canonical log",A.canonical_log,E.canonical_log],["full imported audits",A.full_imported_audits,E.imported_raw],["intake",A.intake,E.intake_raw]])eq(id(text),record,label+" complete raw identity");
  eq(id(E.acceptance_raw),{bytes:342696,computed_git_blob:"8acc246e6a06b7103e65262999355218e9a5296e",sha256:"8c2355668b9e5cfbb70ecb10683ac17bb7f0c4cae92cc24e2854b7325ac17602"},"full acceptance raw identity");
  eq(id(E.manifest_raw).computed_git_blob,"dbc53975989fbfc24cbea18cece93f22d41da5ad","frozen bound manifest identity");
  eq(M.base_commit,base,"bound manifest base");
  const modules=M.targets.map(x=>x.module),endpoints=M.endpoints;
  eq([modules.length,endpoints.length,new Set(modules).size,new Set(endpoints).size],[9,10,9,10],"frozen unique target scope");
  eq(endpoints.map(e=>M.audit_explicit_argument_counts[e]),[10,9,13,24,13,24,13,11,13,13],"all full endpoint arities");
  eq(Object.values(M.audit_explicit_argument_counts).reduce((x,y)=>x+y,0),143,"full explicit argument count");
  eq([M.expected_new_modules,M.expected_new_builds,M.expected_first_replays,M.expected_full_endpoints,M.expected_explicit_arguments,M.expected_retained_modules,M.expected_retained_products,M.expected_final_products],[9,9,9,10,143,37,259,322],"manifest frozen counts");
  eq([R.schema,R.status,R.mode,R.source_commit,R.base,R.toolchain,R.compiler_version],[1,"passed","changed",source,base,"leanprover/lean4:v4.19.0",version],"canonical source/compiler binding");
  eq(R.errors,[],"canonical error list empty");
  eq(R.verification_script_sha256,"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9","unchanged canonical verifier");
  eq(R.verification_support_sha256["lean_source.py"],"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","unchanged source validator");
  eq([...R.requested_build_modules].sort(),[...modules].sort(),"exact requested build modules");
  eq(R.requested_audit_projects,[M.registry_key],"exact registry scope");
  for(const name of ["rules","build","kernel_replay","axioms"])eq(R.phases[name].status,"passed","canonical phase "+name);
  eq([R.phases.build.returncode,R.phases.build.selected_module_count],[0,9],"build passed exact selection");
  const K=R.phases.kernel_replay;
  eq([K.module_count,K.requested_replay_count,K.accepted_unchanged_count,K.incomplete_count,K.batch_size],[9,9,0,0,1],"nine FIRST replays without accepted replay shortcut");
  eq(K.errors,[],"kernel errors empty");eq(K.accepted_module_keys,A.accepted_module_keys,"actual FIRST keys match acceptance");
  eq(Object.keys(A.accepted_module_keys).sort(),[...modules].sort(),"complete nine current keys");
  const observed=R.endpoint_audits[M.registry_key];
  eq(observed.requested,endpoints,"all ten requested source endpoints");eq(A.full_source_endpoints,observed,"acceptance preserves complete original source audits");
  eq(Object.keys(observed.observed_axioms).sort(),[...endpoints].sort(),"all ten observed source audits");
  for(const endpoint of endpoints)check(observed.observed_axioms[endpoint].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"standard axioms only "+endpoint);
  eq(R.phases.axioms.endpoint_entries_checked,10,"ten source axiom audits");
  eq(E.sources.length,9,"complete source bodies available");eq(new Set(E.sources.map(x=>x.module)).size,9,"unique complete source bodies");
  for(const target of M.targets){
    const row=E.sources.find(x=>x.module===target.module);check(!!row,"source present "+target.module);
    const identity=id(row.body);eq(identity.computed_git_blob,target.git_blob,"source Git identity "+target.module);eq(identity.bytes,target.bytes,"source bytes "+target.module);
    eq(R.source_modules_sha256[target.module],identity.sha256,"canonical source digest "+target.module);
    eq(A.target_source_blobs[target.module],target.git_blob,"accepted source binding "+target.module);
    for(const endpoint of endpoints.filter(e=>e.startsWith(target.module+"."))){
      check(row.body.includes(M.audit_public_types[endpoint]+M.source_proof_delimiters[endpoint]),"literal complete public header "+endpoint);
    }
  }
  eq(A.complete_source_public_types,M.audit_public_types,"all complete public types preserved");
  eq(A.public_result_types,M.audit_result_types,"all result types preserved");
  eq(A.explicit_endpoint_argument_counts,M.audit_explicit_argument_counts,"all endpoint arities preserved");
  eq([A.schema,A.source_commit,A.base_commit,A.status,A.target_modules.length,A.new_builds,A.first_same_object_replays,A.full_source_audits,A.full_imported_examples,A.explicit_arguments],
     ["p196-next9-9-first-10-full-acceptance-v1",source,base,"NINE_FIRST_AND_TEN_FULL_STATEMENTS_ACCEPTED",9,9,9,10,10,143],"actual acceptance scope");
  eq([...A.target_modules].sort(),[...modules].sort(),"acceptance exact modules");
  check(E.canonical_log.includes("9 module(s) re-checked by lean4checker")&&E.canonical_log.includes("[axioms] 10 endpoints checked")&&E.canonical_log.includes("ALL CHECKS PASSED (changed files only, against "+base+")"),"canonical saved log records all current gates");
  eq([F.source_commit,F.status,F.full_example_count,F.accepted_input_compilations,F.kernel_replay_invocations],[source,"ALL_TEN_FULL_IMPORTED_EXAMPLES_PASSED",10,0,0],"full imported checker outcome");
  eq(F.inputs,M.imported_audit_inputs,"all complete imported inputs unchanged");eq([F.results.length,E.audits.length],[9,9],"nine full imported files");
  let examples=0;
  for(let n=0;n<F.inputs.length;n++){
    const input=F.inputs[n],result=F.results[n],row=E.audits[n],body=row.body,identity=id(body);
    eq(row.module,input.module,"ordered full audit module "+n);
    eq(identity.computed_git_blob,input.git_blob,"full audit Git identity "+n);eq(identity.bytes,input.bytes,"full audit byte length "+n);eq(result.source,identity,"executed audit exact bytes "+n);
    eq([result.module,result.source_git_blob,result.endpoints,result.explicit_arguments],[input.module,input.git_blob,input.endpoints,input.explicit_arguments],"full audit execution binding "+n);
    eq([result.returncode,result.timeout],[0,false],"full audit successful native result "+n);
    check(result.log.bytes===0 || /^#print axioms /m.test(body),"nonempty full audit log has an explicit axiom-print command "+n);
    eq(result.command.slice(0,3),["lake","env","lean"],"full audit Lean command "+n);
    eq([result.cleanup.parent_reaped,result.cleanup.group_absent,result.cleanup.output_pipe_complete],[true,true,true],"full audit cleanup "+n);
    for(let j=0;j<input.endpoints.length;j++){
      const endpoint=input.endpoints[j],header=M.audit_public_types[endpoint].replace(/^theorem\s+\S+/,"example");
      eq(input.full_example_headers[j],header,"full theorem/example interface "+endpoint);
      check(body.includes(header+input.proof_delimiters[j]),"full audit literal header "+endpoint);examples++;
    }
  }
  eq(examples,10,"all ten complete imported examples");
  eq(A.all259_retained_bytes_and_stat_fingerprints_unchanged,true,"hosted259 retained unchanged assertion");
  eq(A.all322_unchanged_across_full_imported_examples,true,"hosted322 unchanged assertion");
  eq([Object.keys(I.installed_dependency_fingerprints).length,Object.keys(A.all322_product_fingerprints).length,Object.keys(A.fresh_product_records).length],[259,322,63],"259 protected and322 final and63 fresh sets");
  const retainedPaths=Object.keys(I.installed_dependency_fingerprints).sort(),freshPaths=Object.keys(A.fresh_product_records).sort();
  eq([...retainedPaths,...freshPaths].sort(),Object.keys(A.all322_product_fingerprints).sort(),"exact disjoint retained and fresh product union");
  eq(I.fresh_products_absent.slice().sort(),freshPaths,"all63 fresh products absent before compilation");
  eq(I.installed_original_product_records,M.retained_product_records,"installed retained product identities equal manifest");
  eq(I.original_authority.product_records,M.retained_product_records,"original authority retains all259 raw identity records");
  for(const [path,fp] of Object.entries(I.installed_dependency_fingerprints)){
    eq(A.all322_product_fingerprints[path],fp,"lossless current protected fingerprint "+path);
    const raw=I.installed_original_product_records[path];eq([fp.bytes,fp.sha256,fp.size],[raw.bytes,raw.sha256,raw.bytes],"current retained bytes equal original "+path);
  }
  for(const [path,raw]of Object.entries(A.fresh_product_records)){
    const fp=A.all322_product_fingerprints[path];eq([fp.bytes,fp.sha256,fp.size],[raw.bytes,raw.sha256,raw.bytes],"current fresh product identity "+path);
  }
  eq(F.all322_product_fingerprints_before,A.all322_product_fingerprints,"lossless322 final versus before full audits");
  eq(F.all322_product_fingerprints_after,A.all322_product_fingerprints,"lossless322 final versus after full audits");
  eq(F.ledger_before,A.current_ledger,"whole current ledger before full audits");eq(F.ledger_after,A.current_ledger,"whole current ledger after full audits");
  eq(A.current_ledger,{bytes:16516,computed_git_blob:"d0df78fd7bdc8be9ce4820b145f0f8ce7164e864",sha256:"3eb5c1fd0d2285abf697b863f7655aa23a99c2440d3dbbe65de3181b4d17dce6"},"actual whole current ledger identity record");
  eq(A.genuine_parent_ledger,{bytes:15176,computed_git_blob:"d567914abde94a738116606b441fc40bf328b689",sha256:"1b6a3a71be45b8428a6b7841085ff0df55a0563e8f731359eb156036f3543c7e"},"actual whole inherited ledger identity record");
  eq(A.foundation_key_present_in_current_ledger,false,"Foundation absent from actual ledger");
  eq(I.genuine_parent_ledger,A.genuine_parent_ledger,"genuine parent ledger identity retained");eq(M.genuine_parent_ledger,A.genuine_parent_ledger,"genuine parent ledger bound by manifest");
  eq(Object.keys(A.retained_accepted_keys).length,37,"37 retained accepted descriptor keys");
  eq(A.retained_accepted_keys,M.retained_accepted_keys,"exact inherited descriptor keys");eq(I.accepted_module_keys,A.retained_accepted_keys,"intake inherited descriptor keys");
  check(modules.every(m=>!Object.hasOwn(A.retained_accepted_keys,m)),"fresh module keys disjoint from inherited keys");
  eq([I.source_commit,I.base_commit,I.status,I.retained_modules,I.retained_products,I.compiled_only_inputs,I.protected_products,I.installed_files_including_ledger],
     [source,base,"ACCEPTED37_259_PRODUCTS_READY_FOR9_FIRSTS",37,259,0,259,260],"current intake scope");
  eq(I.foundation_key_present_in_genuine_ledger,false,"Foundation absent from inherited ledger");
  eq(I.manifest,A.manifest,"intake manifest raw identity");
  eq(I.full_public_types,M.audit_public_types,"intake full public types");eq(I.full_result_types,M.audit_result_types,"intake full result types");eq(I.explicit_argument_counts,M.audit_explicit_argument_counts,"intake full endpoint arities");
  eq(I.requested_full_audits,endpoints,"intake exact ten endpoints");
  for(const field of ["accepted_input_compilations","accepted_input_replays","historical_controller_calls","ledger_entries_synthesized","source_overwrites"])eq(I[field],0,"zero intake "+field);
  for(const field of ["old_kernel_replays","old_source_compilations","historical_semantic_controller_calls","old_original_provider_acquisitions","original279_acquisitions","original285_acquisitions","separate_capsule_acquisitions","synthetic_ledger_entries"])eq(A[field],0,"zero current "+field);
  eq([A.original291_acquisitions,A.current_parent_acquisitions],[1,1],"one original291 acquisition only");
  eq(I.original_authority,A.original_authority,"same exact original authority record");
  const O=I.original_authority,C=M.current_acquisition_carrier,T=I.acquisition.transport;
  eq([O.source_commit,O.base_commit,O.tree,O.run_id,O.job_id,O.attempt,O.retained_modules,O.retained_products,O.status],
     [C.source_commit,C.base_commit,C.tree,C.run_id,C.job_id,C.attempt,37,259,"ACCEPTED37_259_BYTE_AUTHENTICATED_WITH_GENUINE_LEDGER"],"accepted actual291 immutable authority");
  eq([O.root_acceptance,O.independent_acceptance],["f0c83143ee5e0a677cefcaf6354b4f535e1fca8d","6a1b5446d45af752fd62bb0c29f8685513241c9e"],"actual291 admitted authority references");
  eq(O.accepted_module_keys,A.retained_accepted_keys,"complete original accepted keys preserved");eq(O.genuine_parent_ledger,A.genuine_parent_ledger,"whole original authority ledger identity");
  eq([O.accepted_compilations,O.accepted_replays,O.historical_semantic_controller_calls,O.old_provider_acquisitions,O.synthetic_ledger_entries,O.foundation_key_present_in_ledger],[0,0,0,0,0,false],"no original authority reexecution or synthetic acceptance");
  eq([O.historical252_before259_after_correspondence_verified,O.historical_stat_epochs_are_not_current_installation_stats],[true,true],"historical statistics distinguished from current installation epoch");
  eq(O.outer,T,"same complete original carrier transport");
  eq([T.payload_files,T.zip_files,T.raw_view_files,T.all_member_names_sizes_and_raw_identities_authenticated,T.complete_parent_retained,T.temporary_inner_closed_before_return,T.temporary_inner_materialization_only_for_raw_baseline,T.historical_semantic_controller_calls,T.old_provider_acquisitions],[459,460,460,true,true,true,true,0,0],"whole original291 carrier and bounded historical raw baseline");
  eq(T.archive,A.archive,"same acquired whole parent raw identity");eq(I.acquisition.archive,A.archive,"same intake whole parent raw identity");
  eq([A.archive.bytes,A.archive.sha256],[C.artifact.bytes,C.artifact.sha256],"whole original291 provider size and digest");
  eq(T.binding,C.binding,"whole original291 binding identity");
  eq([I.acquisition.current_parent_acquisitions,I.acquisition.original291_acquisitions,I.acquisition.original279_acquisitions,I.acquisition.original285_acquisitions,I.acquisition.old_original_provider_acquisitions,I.acquisition.separate_capsule_acquisitions,I.acquisition.historical_semantic_controller_calls],[1,1,0,0,0,0,0],"intake sole parent acquisition counters");
  eq([A.complete_parent_archive_present_and_authenticated,A.complete_parent_archive_retention_required_in_artifact],[true,true],"whole parent retained");
  eq(Object.keys(A.compiler_observations).sort(),["after-native","before-acquisition","before-installation"],"three compiler observations");
  const versionId=id(version+"\n");
  for(const [label,o] of Object.entries(A.compiler_observations)){eq([o.returncode,o.timeout_seconds],[0,30],"compiler observation status "+label);eq(o.stdout,versionId,"compiler complete stdout "+label);}
  eq([E.collector.copied_files,E.collector.current_parent_acquisitions,E.collector.original291_acquisitions,E.collector.original291_complete_zip_retained],[484,1,1,true],"complete current collector scope");
  eq(E.collector.missing,[],"collector no missing members");eq(E.collector.custody_errors,[],"collector no custody errors");eq(E.collector.unverified_diagnostic_files,{},"collector no unverified files");
  eq(E.collector.binding,{bytes:150457,computed_git_blob:"6ed4bec5c7058f2bd9fc6b617378147270916901",sha256:"5345d24cb714fc9b54bf8e23bea70a9b3df9e9d2d674987c8d4f09bebda5d7d5"},"artifact-only complete binding identity");
  return {schema:"p196-root179-actual295-evidence-review-v1",status:"PASS",passed:checks.length,checks,source_commit:source,base_commit:base,run_id:run.id,job_id:job.id,run_attempt:1,
    accepted_modules:modules,accepted_endpoints:endpoints,explicit_arguments:143,new_builds:9,first_replays:9,full_imported_examples:10,
    accepted_module_keys:A.accepted_module_keys,retained_modules:37,retained_products:259,final_modules:46,final_products:322,scope_previous_endpoints:271,scope_current_endpoints:281,
    qualifications:["No new Lean execution was performed by this receipt verifier.","Binary objects, nonempty imported command logs, raw current ledger, full after receipt and full binding remain in the original artifact; root validated their raw identity records and lossless consistency, not independently downloaded their bytes.","All complete original raw report, intake, acceptance, imported-audit and selected source/audit bodies are included. The saved canonical stdout is authenticated as the exact published record; its Lake messages are a retained tail, so visible build-line counts are not used to replace the complete build and product receipts.","P196 remains unresolved; original196 entry and a global nonpalindrome proof are not supplied."]};
}
