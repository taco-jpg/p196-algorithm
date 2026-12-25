function validateOriginal34(input, sha256, utf8, canonical) {
  const checks=[];
  const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,...(detail===null?{}:{detail})});if(!ok)throw new Error(name);};
  const file=new Map(input.files.map(x=>[x.relative_path,x]));
  const read=p=>{check("file-present:"+p,file.has(p));return file.get(p).text;};
  const json=p=>JSON.parse(read(p));
  for(const f of input.files){check("git-readback-sha:"+f.relative_path,sha256(f.text)===f.sha256);check("git-readback-bytes:"+f.relative_path,utf8(f.text).length===f.bytes);}
  const prior=json("accepted486_core.json"),core=json("accepted488_core.json");
  check("root-prior-core-pin",sha256(read("accepted486_core.json"))===input.prior_core_sha256);
  check("root-current-core-pin",sha256(read("accepted488_core.json"))===input.current_core_sha256);
  check("prior-size486",prior.pairs.length===486);check("new-size488",core.pairs.length===488);
  check("unique-module-identity",new Set(core.pairs.map(x=>x.module)).size===488);
  for(let i=0;i<486;i++)check("ordered-prior-tuple:"+i,canonical(core.pairs[i])===canonical(prior.pairs[i]));
  check("core-header",core.previous_accepted_count===486&&core.individual_passes===2&&core.individual_endpoint_audits===6&&core.whole_original_gate_passed===false&&core.original_artifact===17852346797&&core.original_artifact_sha256===input.artifact_sha256&&core.previous_core_sha256===input.prior_core_sha256);
  const pins=json("receipt_bindings.json");
  check("eleven-original-full-receipts",Object.keys(pins).length===11);
  for(const [p,pin] of Object.entries(pins)){const raw=read("original_receipts/"+p);check("original-stdout-pin:"+p,sha256(raw)===pin.sha256&&utf8(raw).length===pin.bytes&&file.get("original_receipts/"+p).blob===pin.blob);}
  const gate=json("original_receipts/new_target_gate/receipt.json"),intake=json("original_receipts/intake.json");
  check("original-gate-digest",sha256(read("original_receipts/new_target_gate/receipt.json"))===core.original_gate_receipt_sha256);
  check("original-intake-digest",sha256(read("original_receipts/intake.json"))===gate.intake_receipt_sha256);
  check("exact-prior-intake486",intake.status==="EXACT486_REUSED_ZERO_PROOF_EXECUTION"&&intake.reused_pair_count===486&&intake.observed_core_sha256===input.prior_core_sha256);
  for(const key of ["accepted_object_replays","accepted_source_compilations","endpoint_audits_executed","new_object_replays","new_source_compilations"])check("zero-prior-proof-action:"+key,intake[key]===0);
  check("original-whole-gate-failed",gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED");
  check("gate-partition-counts",gate.new_objects_checked===2&&gate.endpoint_audits_checked===6&&gate.failed_modules.length===4&&gate.blocked_modules.length===21&&gate.accepted_object_pairs_unchanged===486);
  check("zero-accepted-actions-in-target-gate",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0);
  const manifest=json("frozen_source_manifest.json"),endpoints=json("accepted_endpoint_statements.json");
  check("exact27target57audit-scope",manifest.targets.length===27&&manifest.new_module_count===27&&manifest.endpoint_audit_count===57&&gate.targets.length===27&&gate.requested_endpoint_audits===57);
  check("manifest-prior-core",manifest.accepted486_core_sha256===input.prior_core_sha256);
  const rows=new Map(manifest.targets.map(x=>[x.module,x]));
  const accepted=new Map(prior.pairs.map(x=>[x.module,x]));
  const passed=gate.targets.filter(x=>x.status==="PASSED"),failed=gate.targets.filter(x=>x.status==="FAILED_NOT_ACCEPTED"),blocked=gate.targets.filter(x=>x.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");
  check("partition-status-counts",passed.length===2&&failed.length===4&&blocked.length===21);
  check("pass-order",canonical(passed.map(x=>x.module))===canonical(core.pairs.slice(486).map(x=>x.module)));
  check("failed-list-exact",canonical(failed.map(x=>x.module))===canonical(gate.failed_modules));
  check("blocked-list-exact",canonical(blocked.map(x=>x.module))===canonical(gate.blocked_modules));
  const prefix="/home/runner/work/_temp/p196_exact486_completion34/";
  const relative=p=>{check("actual-path-prefix:"+p,p.startsWith(prefix));return p.slice(prefix.length);};
  const allow=new Set(["propext","Classical.choice","Quot.sound"]);
  const allEndpoints=[];
  for(let i=0;i<gate.targets.length;i++){
    const target=gate.targets[i],row=manifest.targets[i];check("frozen-target-order:"+i,target.module===row.module&&target.source_sha256===row.source_sha256);
    if(target.status!=="PASSED"){check("nonpass-never-added:"+target.module,!core.pairs.slice(486).some(x=>x.module===target.module));continue;}
    const raw=read("original_receipts/"+relative(target.builder_receipt)),receipt=JSON.parse(raw);
    check("builder-receipt-pin:"+target.module,sha256(raw)===target.builder_receipt_sha256);
    check("builder-pass-contract:"+target.module,receipt.passed===true&&receipt.source_unchanged===true&&receipt.axiom_audit_passed===true&&receipt.module===target.module&&receipt.source_sha256===row.source_sha256&&receipt.olean_sha256===target.object_sha256);
    check("pinned-tools:"+target.module,receipt.lean_sha256===input.lean_sha256&&receipt.checker_sha256===input.checker_sha256);
    check("exact-compile-replay-steps:"+target.module,receipt.steps.length===2&&receipt.steps[0].name==="compile"&&receipt.steps[1].name==="official_kernel_replay"&&receipt.steps.every(s=>s.exit_code===0));
    const compile=receipt.steps[0].command,replay=receipt.steps[1].command;
    check("compile-target-source-object:"+target.module,compile.includes("-j1")&&compile[compile.indexOf("-o")+1]===prefix+"lean/"+row.target_source_path.replace(/\.lean$/,".olean")&&compile.at(-1)===prefix+"lean/"+row.target_source_path);
    check("same-target-official-replay:"+target.module,replay.at(-1)===target.module&&/\/lean4checker$/.test(replay[0]));
    const source=read("original_sources/"+row.target_source_path);
    check("frozen-source-hash-size:"+target.module,sha256(source)===row.source_sha256&&utf8(source).length===row.source_utf8_bytes);
    const imports=[...source.matchAll(/^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(m=>m[1]);
    check("exact-source-imports:"+target.module,canonical(imports)===canonical(row.imports));
    for(const name of row.imports)check("actual-accepted-import:"+target.module+"<-"+name,accepted.has(name)||name==="Init"||name.startsWith("Lean."));
    check("exact-registered-endpoints:"+target.module,canonical(target.endpoints)===canonical(row.endpoints)&&canonical(Object.keys(receipt.axioms).sort())===canonical([...row.endpoints].sort())&&canonical(Object.keys(target.imported_endpoint_axioms).sort())===canonical([...row.endpoints].sort()));
    for(const e of row.endpoints){
      check("exact-public-statement:"+e,typeof endpoints[e]==="string"&&source.includes(endpoints[e]));
      check("builder-allowed-axioms:"+e,Array.isArray(receipt.axioms[e])&&receipt.axioms[e].every(x=>allow.has(x)));
      check("imported-allowed-axioms:"+e,Array.isArray(target.imported_endpoint_axioms[e])&&target.imported_endpoint_axioms[e].every(x=>allow.has(x)));
      check("original-audits-agree:"+e,canonical(receipt.axioms[e])===canonical(target.imported_endpoint_axioms[e]));
      allEndpoints.push(e);
    }
    check("imported-audit-success:"+target.module,target.imported_endpoint_audit.exit_code===0&&target.imported_endpoint_audit.error_class===null&&target.imported_endpoint_audit.command.includes("-j1"));
    const pair={module:target.module,source_sha256:target.source_sha256,object_sha256:target.object_sha256,imports:row.imports};
    check("exact-new-tuple:"+target.module,canonical(pair)===canonical(core.pairs.find(x=>x.module===target.module)));accepted.set(pair.module,pair);
  }
  check("six-public-endpoints-only",allEndpoints.length===6&&new Set(allEndpoints).size===6&&canonical(Object.keys(endpoints).sort())===canonical([...allEndpoints].sort()));
  const root=json("root_acceptance.json");
  check("root-result-agreement",root.accepted_before===486&&root.accepted_after===488&&root.individual_passes===2&&root.individual_endpoint_audits===6&&canonical(root.new_pairs)===canonical(core.pairs.slice(486)));
  return {schema:"ffba-original34-independent-acceptance-data-validation-v1",status:"PASS",checks:checks.length,all_pass:checks.every(x=>x.pass),results:checks,original_run:51794174954,original_job:160122233004,accepted_before:486,accepted_after:488,original_individual_passes:2,original_endpoint_audits:6,original_failed:4,original_blocked:21,whole_gate_passed:false,compiler_calls:0,checker_calls:0,intake_calls:0,object_member_reads:0,original_job_log_refetches:0,original_log_framing:"ADOPTED_FROM_ROOT_PUBLISHED_ORIGINAL_FRAMES",archive_receipt_member_crosscheck:"PENDING_METADATA_ONLY_READER",public_type_evidence:"EXACT_REVIEWED_SOURCE_BYTES; #print axioms is an axiom audit, not a separate type-equivalence theorem"};
}
