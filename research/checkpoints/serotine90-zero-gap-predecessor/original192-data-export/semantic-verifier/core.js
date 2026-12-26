function validateOriginal192SemanticRecords(C, files, options = {}) {
  const checks = [], runtime = "serotine90-nine-fifteen-central-zero-residual-controls";
  const assert = (ok, label, detail = null) => { checks.push({label, status:ok ? "PASS" : "FAIL", detail}); if (!ok) throw new Error("Original192 DATA: " + label); };
  const own = (x,k) => x !== null && typeof x === "object" && Object.prototype.hasOwnProperty.call(x,k);
  function same(a,b) {
    if(typeof a==="number" && (!Number.isSafeInteger(a)||Object.is(a,-0))) throw new Error("Original192 DATA: untagged non-safe comparison value");
    if(typeof b==="number" && (!Number.isSafeInteger(b)||Object.is(b,-0))) throw new Error("Original192 DATA: untagged non-safe comparison value");
    if(a === b) return true;
    if(a===null||b===null||typeof a!=="object"||typeof b!=="object") return false;
    if(Array.isArray(a)!==Array.isArray(b)) return false;
    if(Array.isArray(a)) return a.length===b.length && a.every((v,i)=>same(v,b[i]));
    const ka=Object.keys(a),kb=Object.keys(b);
    return ka.length===kb.length && ka.every(k=>own(b,k)&&same(a[k],b[k]));
  }
  const keys = x => Object.keys(x).sort();
  const seteq = (a,b) => same([...a].sort(),[...b].sort());
  const record = x => ({bytes:x.bytes,sha256:x.sha256});
  function file(path) {
    if(!own(files,path)) throw new Error("Missing recovered original DATA: "+path);
    const f=files[path],r=f.identity;
    if(!r||!Number.isSafeInteger(r.bytes)||r.bytes<0||!/^[0-9a-f]{64}$/.test(r.sha256)||!/^[0-9a-f]{40}$/.test(r.computed_git_blob))throw new Error("Invalid raw identity: "+path);
    return f;
  }
  const doc = path => { const f=file(path); if(!own(f,"value"))throw new Error("Missing lossless value: "+path); return f.value; };
  const at = suffix => runtime+"-"+suffix;
  const M=C.manifest,modules=C.target_modules,old=C.derived_source_maps.accepted_module_order,geom=C.compiled_prefix.failed_original_module,pending=C.compiled_prefix.selected_modules;
  const products = m => {const lib="lean/.lake/build/lib/lean/"+m.replaceAll(".","/"),ir="lean/.lake/build/ir/"+m.replaceAll(".","/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(s=>lib+s).concat([ir+".c",ir+".c.hash"]);};
  const oldPaths=old.flatMap(products),pendingPaths=pending.flatMap(products),newPaths=modules.flatMap(products),allPaths=oldPaths.concat(newPaths);
  assert(same(C.recovered_metadata.original,C.original),"Original source/run/job/attempt/artifact fixed by exact export manifest");
  for(const [path,identity] of Object.entries(C.recovered_metadata.selected_member_identities))assert(same(file(path).identity,identity),"Whole original raw identity matches fixed export metadata: "+path);
  const X=C.derived_source_maps;
  assert(seteq(Object.keys(files),C.selected_raw_members),"Exactly the ten recovered original members");
  const B=doc("artifact-bindings.json"),R=doc(at("verification.json")),I=doc(at("intake.json")),A=doc(at("acceptance.json")),U=doc(at("full-imported-audits.json")),PI=doc(at("compiled-prefix-intake.json")),PA=doc(at("compiled-prefix-after.json")),L=doc(C.genuine_baseline.path),H=doc(at("host-boundary.json"));
  assert(B.source_commit===C.original.source_commit && String(B.run_id)===String(C.original.run_id) && String(B.run_attempt)==="1","Original binding source/run/attempt");
  assert(same(B.missing,[])&&same(B.custody_errors,[])&&!own(B.files,"artifact-bindings.json")&&Object.keys(B.files).length===C.recovered_metadata.original_binding.bound_file_count,"Current original binding is complete and not self-bound");
  assert(same(B.preserved_original_view_prefixes,X.view_prefixes)&&B.compiled_prefix_original.source_commit===C.original_compiled_producer.source_commit&&B.compiled_prefix_original.run_id===C.original_compiled_producer.run_id&&B.compiled_prefix_original.artifact_id===C.original_compiled_producer.artifact.id&&B.compiled_prefix_original.reused_compiled_modules===6&&B.compiled_prefix_original.reused_products===42&&B.compiled_prefix_original.all_seven_FIRST_replays_required===true,"Binding retains exact original190 and nested donor views");
  for(const path of C.selected_raw_members.filter(p=>p!=="artifact-bindings.json"))assert(same(B.files[path],record(file(path).identity)),"Selected raw member bound exactly: "+path);
  for(const [path,id] of Object.entries(C.known_original_binding_records))assert(same(B.files[path],record(id)),"Pinned source/audit binding: "+path);
  const source=C.original.source_commit;
  assert([R.source_commit,I.carrier_commit,A.source_commit,U.source_commit,PI.source_commit,PA.source_commit,H.source_commit].every(s=>s===source),"Every original record identifies the original source, not recovery head");
  assert(R.schema===1&&R.toolchain===C.canonical.toolchain&&R.status==="passed"&&same(R.errors,[])&&R.mode==="changed"&&R.base===M.base_commit,"Canonical report schema/source/status/base");
  assert(seteq(R.allowed_axioms,C.canonical.allowed_axioms)&&R.verification_script_sha256===C.canonical.control_pins["tools/verify.py"]&&R.verification_support_sha256["lean_source.py"]===C.canonical.control_pins["tools/lean_source.py"],"Original verifier/parser and axiom policy");
  assert(C.canonical.phase_names.every(p=>R.phases[p].status==="passed"&&same(R.phases[p].errors||[],[]))&&R.phases.build.returncode===0,"All four official phases passed");
  const kr=R.phases.kernel_replay,ea=R.endpoint_audits[C.canonical.project],newKeys=kr.accepted_module_keys;
  assert(same(R.requested_build_modules,[...modules].sort())&&same(R.requested_audit_projects,[C.canonical.project])&&R.phases.build.selected_module_count===7&&R.phases.axioms.endpoint_entries_checked===9,"Exact selected7 and registered9 official scope");
  assert(kr.module_count===7&&kr.requested_replay_count===7&&kr.accepted_unchanged_count===0&&kr.incomplete_count===0&&seteq(keys(newKeys),modules)&&Object.values(newKeys).every(k=>/^[0-9a-f]{64}$/.test(k)),"Seven FIRST official keys, no unchanged/incomplete substitution");
  assert(same(ea.requested,C.endpoints)&&seteq(keys(ea.observed_axioms),C.endpoints)&&Object.values(ea.observed_axioms).every(xs=>Array.isArray(xs)&&xs.every(x=>C.canonical.allowed_axioms.includes(x))),"All nine exact axiom audits");
  assert(modules.every(m=>R.source_modules_sha256[m]===C.source_modules_sha256[m]),"All seven immutable fresh source SHA256 bindings");
  assert(I.schema===C.receipt_states.intake_schema&&I.status===C.receipt_states.intake_status&&I.candidate_base_commit===M.base_commit&&same(I.candidate_manifest,record(C.manifest_identity)),"Accepted34 restoration receipt and exact original manifest");
  assert(same(I.target_modules,modules)&&same(I.requested_new_audits,C.endpoints)&&same(I.explicit_endpoint_argument_counts,C.argument_counts)&&same(I.complete_source_public_types,C.full_public_types)&&same(I.public_result_types,C.result_types),"Restoration carries all nine unspecialized types and135 arguments");
  assert(same(I.accepted_module_keys,M.accepted_dependencies)&&same(I.imported_module_keys,M.imported_dependencies)&&same(I.dependency_donors,M.dependency_donors)&&same(I.retained_not_imported_modules,M.retained_not_imported_modules)&&same(I.provenance_only_modules,M.provenance_only_modules),"Original accepted34/imported26/retained8 authority");
  assert(["source_overwrites","ledger_entries_synthesized","compiler_invocations","lake_build_invocations","kernel_replay_invocations","new_mathematical_results"].every(k=>I[k]===0)&&I.target_ledger_entry_absent===true,"Restoration did not compile/replay/synthesize");
  assert(same(I.producers,X.producer_receipts)&&same(I.acceptance_authorities,X.APPLICATION_ACCEPTANCE_AUTHORITIES),"Three original producer receipts and all34 accepted-object authorities");
  const tags=["uniform","history","centralone"];
  assert(["used_original_files","original_producer_histories","original_bindings","original_raw_receipts"].every(k=>seteq(keys(I[k]),tags)),"All three original authority channels present");
  for(const tag of tags){
    assert(same(I.original_raw_receipts[tag],X.producer_raw_receipt_pins[tag])&&same(I.original_bindings[tag],X.producer_receipts[tag].binding_pin)&&same(B.files[X.view_prefixes[tag]+"artifact-bindings.json"],I.original_bindings[tag]),"Original raw receipt and binding pins: "+tag);
    assert(Object.entries(I.used_original_files[tag]).every(([name,id])=>same(B.files[X.view_prefixes[tag]+name],id)),"Every consumed original file remains byte-bound: "+tag);
    assert(Object.entries(I.original_raw_receipts[tag]).every(([name,id])=>same(B.files[X.view_prefixes[tag]+name],id)),"Every original raw receipt remains byte-bound: "+tag);
  }
  const helpers={};
  for(const [tag,row] of Object.entries(X.APPLICATION_AUTHORITY_HELPERS)){if(!B.files[row.path])throw new Error("Missing bound authority helper");helpers[tag]={...row,...B.files[row.path]};}
  assert(same(I.authority_helpers,helpers),"All five immutable authority helper paths/Git identities/byte records");
  const originalMaps={};
  for(const m of old){
    const paths=["lean/"+m.replaceAll(".","/")+".lean",...products(m)],tag=M.dependency_donors[m];
    originalMaps[m]=Object.fromEntries(paths.map(p=>[p,p]));
    assert(paths.every(p=>same(B.files[p],B.files[X.view_prefixes[tag]+p])),"Same original source and seven products: "+m);
  }
  assert(same(I.dependency_original_files,originalMaps),"Exact34 original source/product delivery maps");
  assert(seteq(keys(I.installed_dependency_fingerprints),oldPaths)&&seteq(keys(I.installed_original_files),oldPaths.concat([C.genuine_baseline.path]))&&same(I.validated_install_plan,I.installed_original_files)&&seteq(I.target_products_absent,newPaths),"Accepted238/installed239 and all49 target products initially absent");
  assert(same(I.installed_original_files[C.genuine_baseline.path],record(C.genuine_baseline))&&same(record(I.live_ledger),record(C.genuine_baseline))&&I.live_ledger.donor==="centralone"&&I.live_ledger.entries_synthesized===0&&I.foundation_entry_present_in_original_ledger===false&&!own(L,"P196.Foundations.LychrelDigitSums"),"Genuine6535 baseline identity and absent Foundation");
  assert(PI.schema===C.compiled_prefix.intake_schema&&PI.status===C.compiled_prefix.intake_status&&same(PI.current_manifest,record(C.manifest_identity))&&same(PI.current_accepted_intake,record(file(at("intake.json")).identity)),"Six-copy intake is bound to exact current original inputs");
  assert(PI.copied_products===42&&PI.compiler_invocations===0&&PI.kernel_replay_invocations===0&&PI.ledger_entries_synthesized===0&&same(PI.immutable_helpers,X.continuation_immutable_helpers),"Only42 existing compiled products copied through exact immutable helpers, no proof work");
  const ad=PI.admission,S=PI.snapshot,pr=PA.preservation;
  assert(ad.schema===C.compiled_prefix.admission_schema&&ad.status===C.compiled_prefix.admission_status&&same(ad.original_producer,C.original_compiled_producer)&&same(ad.selected_modules,pending)&&same(ad.accepted_module_keys_added,{})&&same(ad.first_replay_required_modules,modules),"Exact failed190 compiled-only producer and six pending modules");
  assert(seteq(keys(ad.original_pending_module_keys),pending)&&pending.every(m=>ad.original_pending_module_keys[m]===newKeys[m])&&same(ad.original_receipt_pins,C.compiled_prefix.original_raw_receipt_pins),"Same six original object keys become corresponding FIRST keys");
  assert(seteq(keys(ad.original_product_records),pendingPaths)&&same(PI.copy_plan_records,ad.original_product_records)&&!pendingPaths.some(p=>products(geom).includes(p)),"Six complete42 product sets exclude geometry");
  assert(same(ad.selected_source_git_blobs,Object.fromEntries(pending.map(m=>[m,C.source_git_blobs[m]])))&&seteq(keys(ad.selected_source_records),pending.map(m=>"lean/"+m.replaceAll(".","/")+".lean"))&&Object.entries(ad.selected_source_records).every(([p,id])=>same(id,B.files[p])&&same(id,B.files[X.view_prefixes.compiled190+p])),"All six unchanged compiled-source identities");
  assert(same(ad.original_fixed_files,X.original190_fixed_files)&&same(ad.original_binding,record(X.original190_binding_pin))&&same(ad.original_binding,B.files[X.view_prefixes.compiled190+"artifact-bindings.json"])&&ad.original_bound_member_count===16254&&same(ad.original_custody_errors,[]),"Original190 exact failed-producer controls and binding");
  assert(same(ad.original_nested_bindings,I.original_bindings)&&same(ad.original_nested_raw_receipts,I.original_raw_receipts)&&same(ad.original_producer_histories,I.original_producer_histories),"Original190 and current accepted authority histories agree");
  assert(ad.preserved_accepted_modules===34&&ad.preserved_accepted_products===238&&["source_overwrites","ledger_entries_synthesized","compiler_invocations","lake_build_invocations","kernel_replay_invocations","new_mathematical_results"].every(k=>ad[k]===0),"Original190 admission neither accepted nor replayed pending objects");
  assert(same(ad.original_genuine_ledger,{path:C.genuine_baseline.path,...record(C.genuine_baseline),entries_added:0,entries_synthesized:0}),"Original190 retained the genuine unmodified6535 ledger");
  assert(S.schema===C.compiled_prefix.snapshot_schema&&S.status===C.compiled_prefix.snapshot_status&&same(S.accepted_product_fingerprints,I.installed_dependency_fingerprints)&&seteq(keys(S.installed_pending_fingerprints),pendingPaths)&&same(S.original_product_records,ad.original_product_records)&&same(S.original_pending_module_keys,ad.original_pending_module_keys)&&same(S.genuine_ledger,record(C.genuine_baseline)),"Exact280 pre-native snapshot and pending provenance");
  assert(same(S.original_binding,ad.original_binding)&&same(S.expected_final_new_modules,modules)&&S.source_overwrites===0&&S.ledger_entries_synthesized===0&&same(S.protected_absent_agents_files,I.protected_absent_agents_files)&&Object.entries(I.protected_checkout_files).every(([p,id])=>same(S.protected_checkout_files[p],id)),"Snapshot retains original binding, pending scope and exact protected source records");
  assert(PI.before.status===C.compiled_prefix.before_status&&same(PI.before.final_new_module_keys,{})&&PI.before.preserved_accepted_products===238&&PI.before.preserved_compiled_pending_products===42&&same(PI.before.original_pending_module_keys,ad.original_pending_module_keys)&&same(PI.before.genuine_baseline_ledger,record(C.genuine_baseline))&&same(PI.before.current_ledger,record(C.genuine_baseline))&&PI.before.source_overwrites===0&&PI.before.ledger_entries_synthesized===0,"Snapshot verified before Lean, all FIRST keys still pending");
  assert(PA.schema===C.compiled_prefix.after_schema&&PA.status===C.compiled_prefix.after_status&&same(PA.intake_receipt,record(file(at("compiled-prefix-intake.json")).identity))&&same(PA.canonical_report,record(file(at("verification.json")).identity))&&same(PA.canonical_log,record(file(at("verification.log")).identity))&&same(PA.original_admission,ad),"After-record binds exact original report/log/intake bytes");
  assert(PA.original_compiled_modules===6&&PA.original_compiled_products_unchanged===42&&PA.accepted_products_unchanged===238&&PA.new_first_replays===7&&same(PA.unexpected_original_compilations,[])&&PA.geometry_source_git_blob===C.compiled_prefix.repaired_geometry_source&&PA.full_imported_example_acceptance==="CURRENT_CANONICAL_CHECKER_STILL_REQUIRED","Six compiles preserved, one repaired geometry, seven FIRSTs; later audit still separately required");
  assert(pr.status===C.compiled_prefix.preservation_after_status&&pr.preserved_accepted_products===238&&pr.preserved_compiled_pending_products===42&&same(pr.original_pending_module_keys,ad.original_pending_module_keys)&&same(pr.final_new_module_keys,newKeys)&&same(pr.genuine_baseline_ledger,record(C.genuine_baseline))&&same(pr.current_ledger,record(file(C.genuine_baseline.path).identity))&&pr.source_overwrites===0&&pr.ledger_entries_synthesized===0,"After-preservation and original pending/final replay keys agree");
  assert(U.schema===C.receipt_states.imported_schema&&U.status===C.receipt_states.imported_status&&same(U.inputs,M.imported_audit_inputs)&&U.full_example_count===9&&U.results.length===7&&U.accepted_input_compilations===0&&U.kernel_replay_invocations===0,"Seven imported files, nine complete examples");
  assert(seteq(keys(U.all287_product_fingerprints_before),allPaths)&&same(U.all287_product_fingerprints_before,U.all287_product_fingerprints_after)&&same(U.ledger_before,record(file(C.genuine_baseline.path).identity))&&same(U.ledger_after,U.ledger_before),"All287 final fingerprints and final raw ledger preserved");
  const all=U.all287_product_fingerprints_before;
  function integerLexeme(v){if(typeof v==="number"&&Number.isSafeInteger(v)&&v>=0)return String(v);if(v&&typeof v==="object"&&v.$p196_json_number==="unsafe-integer"&&/^[0-9]+$/.test(v.source))return v.source;throw new Error("Unsafe or noninteger fingerprint value");}
  for(const path of allPaths){const fp=all[path];for(const k of ["inode","device","size","mtime_ns","ctime_ns"])integerLexeme(fp[k]);assert(same(record(fp),B.files[path])&&fp.size===fp.bytes,"Final product identity/fingerprint: "+path);}
  for(const [path,fp]of Object.entries({...S.accepted_product_fingerprints,...S.installed_pending_fingerprints}))assert(same(fp,all[path]),"Preexisting stat/byte identity preserved: "+path);
  assert(oldPaths.every(p=>same(record(all[p]),I.installed_original_files[p]))&&pendingPaths.every(p=>same(record(all[p]),ad.original_product_records[p])),"Original238 and pending42 byte records match final fingerprints");
  for(let i=0;i<7;i++){const row=M.imported_audit_inputs[i],out=U.results[i],expected=C.known_original_binding_records[row.path];assert(out.returncode===0&&out.module===row.module&&same(out.endpoints,row.endpoints)&&same(out.explicit_arguments,row.explicit_arguments)&&out.source_git_blob===row.git_blob&&same(out.source,record(expected)),"Exact full imported result "+i);assert(Array.isArray(out.command)&&out.command.length===4&&same(out.command.slice(0,3),["lake","env","lean"])&&out.command[3].endsWith("/"+runtime+"-full-imported-audits/Audit"+i+".lean"),"No-output imported command "+i);assert(same(B.files["full-imported-audits/Audit"+i+".lean"],out.source)&&same(B.files["full-imported-audits/Audit"+i+".log"],out.log),"Bound audit source/log "+i);}
  assert(A.status===C.receipt_states.acceptance&&same(A.fresh_modules,modules)&&same(A.fresh_replay_keys,newKeys)&&same(A.audited_endpoints,C.endpoints)&&same(A.observed_axioms,ea.observed_axioms)&&same(A.explicit_endpoint_argument_counts,C.argument_counts)&&same(A.complete_source_public_types,C.full_public_types)&&same(A.public_result_types,C.result_types),"Complete original acceptance matches native report and exact types");
  assert(same(A.compiled_prefix_resume.intake,record(file(at("compiled-prefix-intake.json")).identity))&&same(A.compiled_prefix_resume.after,record(file(at("compiled-prefix-after.json")).identity))&&same(A.compiled_prefix_resume.complete_after,PA)&&same(A.compiled_prefix_resume.snapshot,S),"Acceptance embeds the exact280 preservation records");
  assert(same(A.full_imported_example_audits.receipt,record(file(at("full-imported-audits.json")).identity))&&A.full_imported_example_audits.files===7&&A.full_imported_example_audits.examples===9&&A.full_imported_example_audits.all287_products_unchanged===true&&same(A.full_imported_example_audits.inputs,M.imported_audit_inputs),"Acceptance binds exact full imported receipt");
  const links={original_producers:"producers",original_producer_histories:"original_producer_histories",original_bindings:"original_bindings",original_raw_receipts:"original_raw_receipts",original_authority_helpers:"authority_helpers",original_live_ledger:"live_ledger",known_absent_accepted_ledger_keys:"known_absent_accepted_ledger_keys",observed_ledger_membership:"observed_ledger_membership",absent_accepted_ledger_keys:"absent_accepted_ledger_keys",separately_accepted_keys_absent_from_live_ledger:"separately_accepted_keys_absent_from_live_ledger",shared_original_source_product_sets:"shared_original_source_product_sets",preserved_original_ledgers:"preserved_original_ledgers",foundation_entry_present_in_original_ledger:"foundation_entry_present_in_original_ledger"};
  assert(Object.entries(links).every(([ak,ik])=>same(A[ak],I[ik])),"All original authority/history/ledger receipt fields match intake");
  assert(seteq(keys(A.fresh_build_products),newPaths)&&newPaths.every(p=>same(A.fresh_build_products[p],B.files[p]))&&A.original_dependency_product_count===238&&A.original_dependency_products_and_stat_fingerprints_unchanged===true&&same(A.unexpected_dependency_build_log_lines,[]),"All49 fresh sets and accepted238 preservation in final acceptance");
  assert(modules.every(m=>L[m]===newKeys[m])&&!own(L,"P196.Foundations.LychrelDigitSums"),"Final raw ledger contains exact seven official FIRST keys");
  assert(same(I.known_absent_accepted_ledger_keys,M.known_absent_accepted_ledger_keys)&&seteq(keys(I.observed_ledger_membership),old),"Known and observed original partial-ledger membership retained");
  const absent=old.filter(m=>!own(L,m)),membership=Object.fromEntries(old.map(m=>[m,{present:own(L,m),accepted_key:M.accepted_dependencies[m]}]));
  assert(old.every(m=>!own(L,m)||L[m]===M.accepted_dependencies[m])&&same(I.observed_ledger_membership,membership)&&same(I.absent_accepted_ledger_keys,absent)&&same(I.separately_accepted_keys_absent_from_live_ledger,Object.fromEntries(absent.map(m=>[m,M.accepted_dependencies[m]]))),"Every accepted original membership/key agrees with final genuine ledger");
  const oldRecords={};
  for(const m of old){
    const sourcePath="lean/"+m.replaceAll(".","/")+".lean",id=B.files[sourcePath];
    if(!id)throw new Error("Missing bound accepted source: "+m);
    oldRecords[m]={source_sha256:id.sha256,accepted_key:M.accepted_dependencies[m],donor:M.dependency_donors[m],unchanged_file_count:8};
    if(own(M.imported_dependencies,m))assert(R.source_modules_sha256[m]===id.sha256,"Imported original source hash: "+m);
  }
  assert(same(A.dependency_identities_unchanged,oldRecords)&&same(A.imported_module_keys,M.imported_dependencies)&&same(A.retained_not_imported_modules,M.retained_not_imported_modules)&&same(A.provenance_only_modules,M.provenance_only_modules),"Acceptance preserves all34 source/key/donor identities and exact imported/retained/provenance scope");
  if(options.originalBaselineLedger!==undefined)assert(same(L,{...options.originalBaselineLedger,...newKeys})&&!modules.some(m=>own(options.originalBaselineLedger,m)),"Exact supplied authentic semantic baseline plus seven keys");
  const log=file(at("verification.log")).text;if(typeof log!=="string")throw new Error("Original canonical log text required");
  const escape=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
  const unexpected=log.split(/\r?\n/).filter(line=>["Built ","Rebuilt ","Building ","Compiling "].some(s=>line.includes(s))&&old.concat(pending).some(m=>new RegExp("(?<![A-Za-z0-9_.])"+escape(m)+"(?![A-Za-z0-9_.])").test(line)));
  assert(unexpected.length===0,"No accepted or reused original compilation in canonical log",unexpected);
  assert(H.status===C.receipt_states.host&&H.runner_environment==="github-hosted"&&H.runner_os==="Linux"&&H.shared_execution_host_materialization===false&&Number.isSafeInteger(H.disk_free_bytes)&&H.disk_free_bytes>=8*1024**3&&String(H.temp).startsWith("/home/runner/work/")&&String(H.workspace).startsWith("/home/runner/work/"),"Original isolated-host boundary");
  return {schema:"p196-original192-recovered-data-semantic-verdict-v1",status:"SAVED_NATIVE_RECORDS_SEMANTICALLY_CONSISTENT",source_commit:source,original_run_id:C.original.run_id,new_keys:newKeys,registered_endpoints:C.endpoints,argument_counts:C.argument_counts,observed_axioms:ea.observed_axioms,preexisting_products:280,final_products:287,checks,check_count:checks.length,original_baseline_semantic_equality_independently_checked:options.originalBaselineLedger!==undefined,original_job_id:C.original.job_id,original_attempt:C.original.run_attempt,source_metadata_git_blob:C.recovered_metadata.export_manifest_identity.computed_git_blob,actual_decoded_records_used:true,limits:["No checker, original reader, Lean or kernel replay was executed.","Raw transport authentication is supplied separately by root.","No omitted binary object or raw6535 baseline ledger was synthesized or rehashed.","This verdict validates source-bound saved native records; root owns final acceptance promotion."]};
}
