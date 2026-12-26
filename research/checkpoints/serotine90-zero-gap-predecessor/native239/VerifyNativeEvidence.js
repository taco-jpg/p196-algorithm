function verifyOriginal239(input,U){
  const checks=[];
  function ck(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error("Original239 check failed: "+name);}
  const same=(a,b)=>U.equalLosslessValues(a,b);
  function raw(name,text,pin){const bytes=U.utf8Encode(text);const actual=U.rawIdentity(bytes);ck(name+" complete raw identity",same(actual,{bytes:pin.bytes,computed_git_blob:pin.computed_git_blob,sha256:pin.sha256}));return U.parseLosslessJSON(text);}
  const vr=raw("canonical verification",input.verification_raw,input.receipt_pins[input.verification_member]);
  const fr=raw("full imported audits",input.full_audits_raw,input.receipt_pins[input.full_audits_member]);
  const v=vr.value,f=fr.value,m=JSON.parse(input.manifest_raw),a=input.compact_stdout_index;
  ck("manifest immutable git blob",U.rawIdentity(U.utf8Encode(input.manifest_raw)).computed_git_blob==="527ec830e379d11f4ceedc1659ff426e13fd88e0");
  ck("exact source/base",v.source_commit===input.source&&v.base===input.base&&m.base_commit===input.base&&a.source_commit===input.source&&a.base_commit===input.base&&f.source_commit===input.source);
  ck("canonical complete pass",v.status==="passed"&&same(v.errors,[]));
  ck("exact Lean compiler",v.toolchain==="leanprover/lean4:v4.19.0"&&v.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
  ck("only standard allowed axioms",same([...v.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
  for(const phase of ["rules","build","kernel_replay","axioms"])ck(phase+" passed",v.phases[phase].status==="passed"&&(!v.phases[phase].errors||v.phases[phase].errors.length===0));
  const modules=m.targets.map(t=>t.module),endpoints=m.endpoints;
  ck("18 distinct target modules",modules.length===18&&new Set(modules).size===18);
  ck("29 distinct full endpoints",endpoints.length===29&&new Set(endpoints).size===29);
  ck("321 declared explicit arguments",Object.values(m.audit_explicit_argument_counts).reduce((p,n)=>p+n,0)===321);
  ck("canonical exact selected build modules",same([...v.requested_build_modules].sort(),[...modules].sort())&&v.phases.build.selected_module_count===18&&v.phases.build.returncode===0);
  const rp=v.phases.kernel_replay;
  ck("18 first replays no incomplete",rp.requested_replay_count===18&&rp.module_count===18&&rp.accepted_unchanged_count===0&&rp.incomplete_count===0&&rp.batch_size===1);
  ck("18 exact accepted replay module keys",same(Object.keys(rp.accepted_module_keys).sort(),[...modules].sort())&&Object.values(rp.accepted_module_keys).every(k=>/^[0-9a-f]{64}$/.test(k)));
  ck("compact replay keys agree canonical",same(rp.accepted_module_keys,a.fresh_replay_keys));
  const ep=v.endpoint_audits[m.registry_key];
  ck("one requested audited project",same(v.requested_audit_projects,[m.registry_key])&&same(Object.keys(v.endpoint_audits),[m.registry_key]));
  ck("29 endpoint audit list exact",same(ep.requested,endpoints)&&v.phases.axioms.endpoint_entries_checked===29);
  ck("29 observed endpoint axiom rows exact",same(Object.keys(ep.observed_axioms).sort(),[...endpoints].sort())&&same(ep.observed_axioms,a.observed_axioms));
  for(const endpoint of endpoints)ck("allowed axioms "+endpoint,ep.observed_axioms[endpoint].every(x=>v.allowed_axioms.includes(x)));
  ck("18 complete source bodies",input.sources.length===18&&same(input.sources.map(s=>s.module).sort(),[...modules].sort()));
  for(const target of m.targets){
    const item=input.sources.find(s=>s.module===target.module),ident=U.rawIdentity(U.utf8Encode(item.body));
    ck("exact source "+target.module,ident.computed_git_blob===target.source_git_blob&&ident.sha256===v.source_modules_sha256[target.module]);
    ck("no proof holes or new axioms "+target.module,!/\b(?:sorry|admit|axiom)\b/.test(item.body.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
    for(const endpoint of target.endpoints)ck("complete public statement "+endpoint,item.body.includes(m.audit_public_types[endpoint]));
  }
  ck("full audit success 29",f.status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"&&f.full_example_count===29&&f.accepted_input_compilations===0&&f.kernel_replay_invocations===0);
  ck("18 exact full audit inputs",same(f.inputs,m.imported_audit_inputs)&&f.results.length===18);
  const found=[],counts={};
  for(let i=0;i<f.results.length;i++){
    const result=f.results[i],expected=m.imported_audit_inputs[i];
    ck("successful imported file "+i,result.returncode===0&&result.module===expected.module&&result.source_git_blob===expected.git_blob&&same(result.endpoints,expected.endpoints)&&same(result.explicit_arguments,expected.explicit_arguments));
    ck("actual lake env lean command "+i,same(result.command.slice(0,3),["lake","env","lean"])&&result.command.length===4&&result.command[3].endsWith("/Audit"+i+".lean"));
    result.endpoints.forEach((e,j)=>{found.push(e);counts[e]=result.explicit_arguments[j];});
  }
  ck("all full endpoint declarations covered once",same(found,endpoints)&&same(counts,m.audit_explicit_argument_counts)&&same(counts,a.explicit_endpoint_argument_counts));
  ck("441 exact fingerprint entries",Object.keys(f.all441_product_fingerprints_before).length===441&&Object.keys(f.all441_product_fingerprints_after).length===441);
  ck("all441 byte and integer stat fingerprints unchanged",same(f.all441_product_fingerprints_before,f.all441_product_fingerprints_after));
  ck("genuine 10148-byte ledger unchanged through full audits",same(f.ledger_before,f.ledger_after)&&same(f.ledger_after,{bytes:10148,sha256:"58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3"}));
  ck("compact acceptance qualifies itself",a.evidence_kind==="STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE"&&a.status==="EXACT_NEW_MODULES_ACCEPTED");
  ck("compact runtime scope",a.fresh_module_count===18&&a.first_official_replay_count===18&&a.audited_endpoint_count===29&&a.explicit_argument_total===321&&a.original_compiled_module_count===11&&a.remaining_source_compilation_count===7&&a.preserved_before_native_product_count===392&&a.incomplete_count===0);
  ck("compact preservation claims agree exact full receipt",a.all441_products_and_stat_fingerprints_unchanged===true&&same(a.full_imported_example_audits,{all441_products_unchanged:true,examples:29,files:18}));
  for(const [name,pin] of Object.entries(a.runtime_receipt_pins)){
    const expected=input.receipt_pins[pin.path];ck("original runtime pin agrees "+name,!!expected&&same(expected,{bytes:pin.bytes,computed_git_blob:pin.computed_git_blob,sha256:pin.sha256}));
  }
  ck("full acceptance explicitly artifact-only",a.full_acceptance_file.bytes===46854685&&a.full_acceptance_file.computed_git_blob==="de2c9dc1bfa37dcbac321600b2f8c8ed56a759d3"&&input.full_acceptance_raw_readback===false&&input.archive_acquisitions===0);
  return {schema:"p196-original239-native-and-full-audit-review-v1",status:"NATIVE_AND_FULL_STATEMENT_EVIDENCE_PASSED",source:input.source,base:input.base,run:input.run,job:input.job,attempt:1,checks,check_count:checks.length,modules:18,full_endpoints:29,explicit_arguments:321,raw_verification:input.receipt_pins[input.verification_member],raw_full_audits:input.receipt_pins[input.full_audits_member],original_log:input.original_log,accepted_replay_keys:rp.accepted_module_keys,full_acceptance_raw_readback:false,full_acceptance_artifact_pin:a.full_acceptance_file,archive_acquisitions:0,qualification:"Actual whole canonical report and complete full-statement receipt verified. Complete 46,854,685-byte acceptance and inherited product histories remain authoritative in the unacquired single original239 carrier. Compact stdout is an index, never a replacement for those bytes. No original196 entry or global nonpalindrome theorem follows."};
}