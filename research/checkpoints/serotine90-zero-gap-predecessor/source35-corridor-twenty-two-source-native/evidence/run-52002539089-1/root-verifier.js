function verifyNative291(E) {
  const U=Function(E.byte_utility+";return P196RawDataBytes;")();
  const checks=[], check=(condition,label)=>{if(!condition)throw Error("Native291: "+label);checks.push(label);};
  const eq=(a,b,label)=>check(U.equalLosslessValues(a,b),label);
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const parse=s=>U.parseLosslessJSON(s).value;
  const R=parse(E.canonical_raw),A=parse(E.acceptance_raw),F=parse(E.imported_raw),I=parse(E.intake_raw),M=parse(E.manifest_raw);
  const run=JSON.parse(E.run_raw),jobs=JSON.parse(E.jobs_raw),provider=JSON.parse(E.provider_raw);
  const source="3ef089d396eb3db62863e4e802ed070b3c17af2c",base="ebaf61089a8c73bacf1c347b93aab67cec7345c9";
  const version="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)";
  eq([run.id,run.run_attempt,run.head_sha,run.status,run.conclusion],[52002539089,1,source,"completed","success"],"actual terminal run");
  eq(jobs.total_count,1,"one job");const job=jobs.jobs[0];
  eq([job.id,job.run_id,job.run_attempt,job.head_sha,job.status,job.conclusion],[160785936659,52002539089,1,source,"completed","success"],"actual terminal job");
  for(let n=1;n<=13;n++){const s=job.steps.find(x=>x.number===n);check(s&&s.status==="completed"&&s.conclusion==="success","successful main stage "+n);}
  eq(provider.artifacts.length,1,"one output artifact");const artifact=provider.artifacts[0];
  eq([artifact.id,artifact.name,artifact.size_in_bytes,artifact.digest,artifact.expired,artifact.workflow_run.head_sha],
    [17933437945,"serotine90-source35-corridor-twenty-two-source-native-evidence-52002539089-1",2513322042,"sha256:9136766243fc9d469f1cdc336c1486f8d63a832226f45cf85829a0a4fac75bee",false,source],"actual output artifact metadata");
  eq(provider.provider_acquisition,false,"current artifact not acquired");
  for(const [label,record,text] of [["manifest",A.manifest,E.manifest_raw],["canonical report",A.canonical_report,E.canonical_raw],["canonical log",A.canonical_log,E.canonical_log],["full imported audits",A.full_imported_audits,E.imported_raw],["intake",A.intake,E.intake_raw]])eq(id(text),record,label+" complete raw identity");
  eq(id(E.acceptance_raw),{bytes:451607,computed_git_blob:"8c24e334c61da92d8a993ad1f97e3267a05bf1f4",sha256:"9bab0d191a600a9785b65a8c31778070a13bea05dc8f603b2693aabfc7c1f17c"},"full acceptance raw identity");
  eq(M.base_commit,base,"bound manifest base");
  const modules=M.targets.map(x=>x.module),endpoints=M.endpoints;
  eq([modules.length,endpoints.length,new Set(modules).size,new Set(endpoints).size],[22,24,22,24],"frozen unique target scope");
  eq(Object.values(M.audit_explicit_argument_counts).reduce((x,y)=>x+y,0),382,"full explicit argument count");
  eq([R.schema,R.status,R.mode,R.source_commit,R.base,R.toolchain,R.compiler_version],[1,"passed","changed",source,base,"leanprover/lean4:v4.19.0",version],"canonical source/compiler binding");
  eq(R.errors,[],"canonical error list empty");
  eq(R.verification_script_sha256,"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9","unchanged canonical verifier");
  eq(R.verification_support_sha256["lean_source.py"],"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","unchanged source validator");
  eq([...R.requested_build_modules].sort(),[...modules].sort(),"exact requested build modules");
  eq(R.requested_audit_projects,[M.registry_key],"exact registry scope");
  for(const name of ["rules","build","kernel_replay","axioms"])eq(R.phases[name].status,"passed","canonical phase "+name);
  eq([R.phases.build.returncode,R.phases.build.selected_module_count],[0,22],"build passed exact selection");
  const K=R.phases.kernel_replay;
  eq([K.module_count,K.requested_replay_count,K.accepted_unchanged_count,K.incomplete_count,K.batch_size],[22,22,0,0,1],"22 FIRST replays without accepted replay shortcut");
  eq(K.errors,[],"kernel errors empty");eq(K.accepted_module_keys,A.accepted_module_keys,"actual FIRST keys match acceptance");
  eq(Object.keys(A.accepted_module_keys).sort(),[...modules].sort(),"complete 22 current keys");
  const observed=R.endpoint_audits[M.registry_key];
  eq(observed.requested,endpoints,"all 24 requested source endpoints");
  eq(Object.keys(observed.observed_axioms).sort(),[...endpoints].sort(),"all 24 observed source audits");
  for(const endpoint of endpoints)check(observed.observed_axioms[endpoint].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"standard axioms only "+endpoint);
  eq(R.phases.axioms.endpoint_entries_checked,24,"24 source axiom audits");
  eq(E.sources.length,22,"complete source bodies available");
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
  eq([A.source_commit,A.base_commit,A.status,A.target_modules.length,A.new_builds,A.first_same_object_replays,A.full_source_audits,A.full_imported_examples,A.explicit_arguments],
     [source,base,"TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED",22,1,22,24,24,382],"actual acceptance scope");
  eq([...A.target_modules].sort(),[...modules].sort(),"acceptance exact modules");
  check(E.canonical_log.includes("Built P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput"),"repaired leaf actually built");
  eq((E.canonical_log.match(/\] Built /g)||[]).length,1,"one reported fresh build");
  check(E.canonical_log.includes("22 module(s) re-checked by lean4checker")&&E.canonical_log.includes("[axioms] 24 endpoints checked")&&E.canonical_log.includes("ALL CHECKS PASSED (changed files only, against "+base+")"),"canonical log records all current gates");
  eq([F.source_commit,F.status,F.full_example_count,F.accepted_input_compilations,F.kernel_replay_invocations],[source,"ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED",24,0,0],"full imported checker outcome");
  eq(F.inputs,M.imported_audit_inputs,"all complete imported inputs unchanged");eq([F.results.length,E.audits.length],[22,22],"22 full imported files");
  let examples=0;
  for(let n=0;n<F.inputs.length;n++){
    const input=F.inputs[n],result=F.results[n],body=E.audits[n].body,identity=id(body);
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
  eq(examples,24,"all 24 complete imported examples");
  eq(A.all252_preinstalled_bytes_and_stat_fingerprints_unchanged,true,"hosted 252 unchanged assertion");
  eq(A.all259_unchanged_across_full_imported_examples,true,"hosted 259 unchanged assertion");
  eq([Object.keys(I.installed_dependency_fingerprints).length,Object.keys(A.all259_product_fingerprints).length],[252,259],"252 protected and259 final sets");
  for(const [path,fp] of Object.entries(I.installed_dependency_fingerprints))eq(A.all259_product_fingerprints[path],fp,"lossless current protected fingerprint "+path);
  eq(F.all259_product_fingerprints_before,A.all259_product_fingerprints,"lossless 259 final vs before full audits");
  eq(F.all259_product_fingerprints_after,A.all259_product_fingerprints,"lossless 259 final vs after full audits");
  eq(F.ledger_before,A.current_ledger,"whole current ledger before full audits");eq(F.ledger_after,A.current_ledger,"whole current ledger after full audits");
  eq([A.current_ledger.bytes,A.current_ledger.sha256],[15176,"1b6a3a71be45b8428a6b7841085ff0df55a0563e8f731359eb156036f3543c7e"],"actual whole current ledger identity record");
  eq(A.foundation_key_present_in_current_ledger,false,"Foundation absent from actual ledger");
  eq(I.genuine_original279_ledger,A.genuine_original279_ledger,"genuine old ledger identity retained");
  eq([Object.keys(A.retained_accepted_keys).length,Object.keys(A.prior_compiled_only_module_keys).length],[15,21],"prior acceptance versus compile-only distinction");
  eq(A.retained_accepted_keys,M.retained_accepted_keys,"exact inherited descriptor keys");
  eq(I.compiled_only_module_keys,A.prior_compiled_only_module_keys,"compiled caches exact key map");
  for(const [module,key] of Object.entries(A.prior_compiled_only_module_keys))eq(A.accepted_module_keys[module],key,"FIRST replay accepted same cached object "+module);
  eq([I.source_commit,I.base_commit,I.status,I.retained_modules,I.retained_products,I.compiled_only_modules,I.compiled_only_products,I.protected_products,I.installed_files_including_ledger],
     [source,base,"ACCEPTED105_AND_COMPILED_ONLY147_READY_FOR22_FIRSTS",15,105,21,147,252,253],"current intake scope");
  for(const field of ["accepted_input_compilations","accepted_input_replays","historical_controller_calls","ledger_entries_synthesized","source_overwrites"])eq(I[field],0,"zero intake "+field);
  for(const field of ["old_kernel_replays","old_source_compilations","historical_semantic_controller_calls","old_original_provider_acquisitions","original279_acquisitions","separate_capsule_acquisitions","synthetic_ledger_entries"])eq(A[field],0,"zero current "+field);
  eq([A.original285_acquisitions,A.current_parent_acquisitions],[1,1],"one original285 acquisition only");
  eq([A.original_authority.failed_products_admitted,A.original_authority.fresh_acceptance_claimed],[0,false],"no failed cache or inherited fresh acceptance");
  eq(I.original_authority,A.original_authority,"same exact original authority record");
  for(const [label,o,payload,total] of [["outer285",I.acquisition.outer285,401,402],["inner279",I.acquisition.retained279_transport,255,256]]){
    eq([o.payload_files,o.zip_files,o.all_member_names_sizes_and_raw_identities_authenticated],[payload,total,true],"whole original carrier "+label);
  }
  eq([A.complete_parent_archive_present_and_authenticated,A.complete_parent_archive_retention_required_in_artifact],[true,true],"whole parent retained");
  eq(Object.keys(A.compiler_observations).sort(),["after-native","before-acquisition","before-installation"],"three compiler observations");
  const versionId=id(version+"\n");
  for(const [label,o] of Object.entries(A.compiler_observations)){eq([o.returncode,o.timeout_seconds],[0,30],"compiler observation status "+label);eq(o.stdout,versionId,"compiler complete stdout "+label);}
  eq([E.collector.copied_files,E.collector.current_parent_acquisitions,E.collector.original285_acquisitions,E.collector.original285_complete_zip_retained],[459,1,1,true],"complete current collector scope");
  eq(E.collector.missing,[],"collector no missing members");eq(E.collector.custody_errors,[],"collector no custody errors");eq(E.collector.unverified_diagnostic_files,{},"collector no unverified files");
  eq(E.collector.binding,{bytes:136849,computed_git_blob:"28130c28ecb88b4383c0af116fa64c86be15c78e",sha256:"48bfab697665ae418b1019b595d259d472bfde35417e51348a1f2e66f0125afb"},"artifact-only complete binding identity");
  return {schema:"p196-root179-actual291-evidence-review-v1",status:"PASS",passed:checks.length,checks,source_commit:source,base_commit:base,run_id:run.id,job_id:job.id,run_attempt:1,
    accepted_modules:modules,accepted_endpoints:endpoints,explicit_arguments:382,new_builds:1,first_replays:22,full_imported_examples:24,
    accepted_module_keys:A.accepted_module_keys,scope_previous_endpoints:247,scope_current_endpoints:271,
    qualifications:["No new Lean execution was performed by this receipt verifier.","Binary objects, nonempty imported command logs, raw current ledger, full after receipt and full binding remain in the original artifact; root validated their raw identity records and lossless consistency, not independently downloaded their bytes.","All complete original raw report, intake, acceptance, imported-audit and selected source/audit bodies are included.","P196 remains unresolved; original196 entry and a global nonpalindrome proof are not supplied."]};
}
