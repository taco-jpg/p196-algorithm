// Independent saved-evidence review; no provider, archive, controller, Python or Lean execution.
const RECOVERY291_RECORD_PINS = {
  "run": "1d3513852dfb25970306092dc8b868639ae8afae",
  "jobs": "e28c92de5c09b57af73f0742b28c2ba24570371a",
  "log": "e42c9d78677a6526c51669d0d9b7a18a4d6a53de",
  "canonical": "f3753bcef847ea69f7902ac60135a1e7ab16827e",
  "acceptance": "8c24e334c61da92d8a993ad1f97e3267a05bf1f4",
  "imported": "128bc16f070ca05dec5ede73a86802e88b87cf3f",
  "intake": "b71566f744692c1da3322e248bd4ae340f7ff94f",
  "extraction": "8148e353f031738e375be6d56f251cf1ae042908",
  "manifest": "5c8a2e8d0c535e5add3ab18f4f17b2402ba28d16",
  "provider": "c86f62ad61c66f07c994a4f555dc34833f444fe6"
};

function verifyRecovery291Evidence(input) {
  const U = Function(input.byte_utility.content + ";return P196RawDataBytes;")();
  const checks = [];
  function ck(id, condition, evidence) {
    checks.push({id, status:condition === true ? "PASS" : "FAIL", ...(evidence === undefined ? {} : {evidence})});
  }
  const eq = (a,b) => a !== undefined && b !== undefined && U.equalLosslessValues(a,b);
  const sorted = a => [...a].sort();
  const sameSet = (a,b) => eq(sorted(a),sorted(b));
  const rawId = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const recEqual = (a,b) => a && b && a.bytes === b.bytes && a.computed_git_blob === b.computed_git_blob && a.sha256 === b.sha256;
  const occurrence = (s,t) => typeof s === "string" && t.length > 0 ? s.split(t).length - 1 : 0;
  const parsed = {}, ids = {};
  ck("input.scope",input.schema === "p196-recovery291-independent-saved-evidence-input-v1");
  ck("input.utility",rawId(input.byte_utility.content).computed_git_blob === "1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  ck("input.saved-record-set",sameSet(Object.keys(input.records),Object.keys(RECOVERY291_RECORD_PINS)));
  for (const [name,pin] of Object.entries(RECOVERY291_RECORD_PINS)) {
    const r = input.records[name];
    ids[name] = rawId(r.content);
    ck("raw."+name,r.git_blob === pin && ids[name].computed_git_blob === pin);
    if(name !== "log") parsed[name] = U.parseLosslessJSON(r.content);
  }
  const context = {U,checks,ck,eq,sorted,sameSet,rawId,recEqual,occurrence,parsed,ids,input,
    C:parsed.canonical.value,A:parsed.acceptance.value,I:parsed.imported.value,
    N:parsed.intake.value,M:parsed.manifest.value,E:parsed.extraction.value,
    source:"3ef089d396eb3db62863e4e802ed070b3c17af2c",
    base:"ebaf61089a8c73bacf1c347b93aab67cec7345c9",
    compiler:"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
    toolchain:"leanprover/lean4:v4.19.0",
    foundation:"P196.Foundations.LychrelDigitSums"};
  recovery291TransportAndRun(context);
  recovery291SourcesAndStatements(context);
  recovery291CanonicalAndImports(context);
  recovery291ProductsAndLedger(context);
  recovery291ControllerBoundaries(context);
  ck("review.no-runtime-or-provider-action",
    input.review_boundary.provider_calls === 0 && input.review_boundary.archive_acquisitions === 0
    && input.review_boundary.lean_or_python_execution === 0
    && input.review_boundary.original_log_acquisitions_by_reviewer === 0);
  ck("review.authorship-disclosed",input.review_boundary.source_authorship_disclosure.length === 3
    && input.review_boundary.source_authorship_disclosure[0].includes("2c399ec02dad05f5b9f517e1357cb39e7523aa12")
    && input.review_boundary.source_authorship_disclosure[1].includes("d109"));
  const failed=checks.filter(c=>c.status!=="PASS");
  return {
    schema:"p196-recovery291-independent-saved-evidence-results-v1",
    status:failed.length ? "FAIL" : "PASS",
    check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,
    observed_scope:{new_builds:1,first_same_object_replays:22,full_imported_endpoints:24,
      explicit_arguments:382,retained_modules:15,retained_products:105,
      initially_unaccepted_cache_modules:21,initially_unaccepted_cache_products:147,
      protected_products:252,final_products:259,source_nodes:37,mathematical_closure_nodes:35},
    complete_raw_transport:{files:4,chunks:48,raw_bytes:2215761,canonical_log:context.canonicalLogIdentity},
    qualification:"Saved receipt and source review only. Current ZIP, product binaries, ledger bodies, after receipt and full binding remain artifact-only. Hosted whole-ledger and live-product predicates are read in the exact controller and reported by the complete acceptance; their binary inputs were not independently acquired here. Foundation has a retained object key but is explicitly absent from both ledgers.",
    source_authorship_disclosure:input.review_boundary.source_authorship_disclosure,
    checks
  };
}

function recovery291TransportAndRun(x) {
  const {U,ck,eq,sameSet,rawId,recEqual,parsed,ids,input,E,A,M,source,base}=x;
  const run=parsed.run.value,jobs=parsed.jobs.value,provider=parsed.provider.value;
  ck("run.exact-terminal",run.id===52002539089 && run.head_sha===source && run.run_attempt===1
     && run.status==="completed" && run.conclusion==="success" && run.path===M.workflow_path);
  ck("job.exact-terminal",jobs.total_count===1 && jobs.jobs.length===1
     && jobs.jobs[0].id===160785936659 && jobs.jobs[0].run_id===run.id
     && jobs.jobs[0].head_sha===source && jobs.jobs[0].run_attempt===1
     && jobs.jobs[0].status==="completed" && jobs.jobs[0].conclusion==="success");
  const steps=jobs.jobs[0].steps;
  ck("job.all-steps-completed-success",steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
  const step=n=>steps.find(s=>s.number===n);
  for (const n of [3,4,6,7,8,9,10,11,12,13]) ck("job.stage."+n,!!step(n));
  ck("job.compiler-and-preflight-before-intake",step(3).completed_at<=step(7).started_at
    &&step(4).completed_at<=step(7).started_at&&step(6).completed_at<=step(7).started_at);
  ck("job.native-phase-order",[7,8,9,10,11,12].every(n=>step(n).completed_at<=step(n+1).started_at));
  ck("provider.saved-metadata-only",provider.provider_acquisition===false
     &&provider.run_id===run.id&&provider.source_commit===source&&provider.attempt===1
     &&provider.artifacts.length===1);
  const art=provider.artifacts[0];
  ck("provider.artifact",art.id===17933437945&&art.size_in_bytes===2513322042
     &&art.digest==="sha256:9136766243fc9d469f1cdc336c1486f8d63a832226f45cf85829a0a4fac75bee"
     &&art.name==="serotine90-source35-corridor-twenty-two-source-native-evidence-52002539089-1"
     &&art.expired===false&&art.workflow_run.id===run.id&&art.workflow_run.head_sha===source);
  const lines=input.records.log.content.split("\n");
  const bomLines=[];
  const clean=lines.map((s,i)=>{
    if(s.startsWith("\uFEFF")){bomLines.push(i+1);s=s.slice(1);}
    return s.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,"");
  });
  ck("transport.observed-BOM-only",eq(bomLines,[1,557])
    &&eq(E.parser_transport_fix.transport_BOM_lines,bomLines)
    &&E.parser_transport_fix.observed_BOM_code_point===65279
    &&E.parser_transport_fix.original_log_bytes_unchanged===true);
  ck("transport.extraction-boundary",E.original_log===ids.log.computed_git_blob
    &&E.raw_files===4&&E.chunk_count===48&&E.total_raw_bytes===2215761
    &&E.original_log_acquisitions===1&&E.current_artifact_acquisitions===0
    &&eq(E.visibility,[])&&eq(E.malformed_json_lines,[]));
  const roles={canonical_report:"canonical",full_acceptance:"acceptance",
    full_imported_audits:"imported",current_intake:"intake"};
  ck("transport.roles",sameSet(E.files.map(f=>f.role),Object.keys(roles)));
  const observedChunks=[];
  const jsonLines=[];
  for(let i=0;i<clean.length;i++){
    if(!clean[i].startsWith("{"))continue;
    let obj;try {obj=U.parseLosslessJSON(clean[i]).value;}catch(_){continue;}
    jsonLines.push({line:i+1,value:obj});
    if(obj.schema==="p196-corridor22-raw-current-chunk-v1")observedChunks.push({line:i+1,value:obj});
  }
  ck("transport.exact-observed-chunk-count",observedChunks.length===48);
  const importedRows=jsonLines.filter(r=>r.value.cleanup&&r.value.module&&r.value.source_git_blob);
  ck("log.all-22-imported-rows-match-whole-receipt",importedRows.length===22
    &&eq(importedRows.map(r=>r.value),x.I.results));
  const compilerRows=jsonLines.filter(r=>r.value.schema==="COMPACT_CORRIDOR22_COMPILER_OBSERVATION_V1");
  ck("log.compiler-before-intake-observation",compilerRows.length===1&&compilerRows[0].line===358
    &&compilerRows[0].value.compiler_version===x.compiler
    &&compilerRows[0].value.source_commit===source
    &&compilerRows[0].value.acceptance_claimed===false
    &&compilerRows[0].value.status==="EXACT_COMPILER_VERSION_PASSED"
    &&eq(compilerRows[0].value.observation,A.compiler_observations["before-acquisition"].receipt));
  let total=0,partCount=0;
  const selectedLines=[];
  for(const file of E.files){
    const recordName=roles[file.role], body=U.utf8Encode(input.records[recordName].content,U.LIMITS.logical_record_bytes);
    ck("transport.file."+file.role,recEqual(file.identity,ids[recordName])
       &&file.parts.length===file.part_count&&file.part_count===Math.ceil(body.length/49152)
       &&eq(file.lossless_statistics,parsed[recordName].statistics));
    const assembled=new Uint8Array(body.length);
    let offset=0;
    for(let j=0;j<file.parts.length;j++){
      const part=file.parts[j],row=observedChunks.find(r=>r.line===part.log_line);
      ck("transport.chunk-locator."+file.role+"."+j,!!row&&part.index===j&&part.offset===offset);
      if(!row)continue;
      const q=row.value,bytes=U.decodeCanonicalBase64(q.data);
      ck("transport.chunk-identity."+file.role+"."+j,
        q.role===file.role&&q.path===file.path&&q.part_index===j&&q.part_count===file.part_count
        &&q.offset===offset&&q.encoding==="base64"&&q.acceptance_claimed===false
        &&q.raw_json_reserialized===false&&recEqual(q.whole,file.identity)
        &&recEqual(U.rawIdentity(bytes),part.raw)&&recEqual(q.raw_part,part.raw)
        &&recEqual(rawId(q.data),part.transport)&&recEqual(q.transport,part.transport)
        &&bytes.length===Math.min(49152,body.length-offset)
        &&U.encodeCanonicalBase64(bytes)===q.data);
      assembled.set(bytes,offset);offset+=bytes.length;selectedLines.push(part.log_line);partCount++;
    }
    ck("transport.full-raw-bytes."+file.role,
      offset===body.length&&assembled.every((b,i)=>b===body[i])&&recEqual(U.rawIdentity(assembled),file.identity));
    total+=body.length;
  }
  ck("transport.no-omitted-or-duplicated-parts",partCount===48&&total===2215761
      &&new Set(selectedLines).size===48&&sameSet(selectedLines,observedChunks.map(r=>r.line)));
  const compactRows=jsonLines.filter(r=>r.value.schema==="COMPACT_CORRIDOR22_ACCEPTANCE_V1");
  ck("log.single-compact-acceptance",compactRows.length===1&&compactRows[0].line===512);
  const compact=compactRows[0].value;
  x.compact=compact;
  ck("log.compact-identities",compact.source_commit===source&&compact.base_commit===base
    &&recEqual(compact.acceptance,ids.acceptance)&&recEqual(compact.canonical_report,ids.canonical)
    &&recEqual(compact.full_imported_audits,ids.imported)&&recEqual(compact.intake,ids.intake));
  const collectors=jsonLines.filter(r=>r.value.copied_files!==undefined&&r.value.binding!==undefined);
  ck("log.single-current-collector",collectors.length===1&&collectors[0].line===524);
  const coll=collectors[0].value;
  ck("custody.collector-reported-complete",
    coll.copied_files===459&&eq(coll.missing,[])&&eq(coll.custody_errors,[])
    &&eq(coll.unverified_diagnostic_files,{})&&coll.original285_complete_zip_retained===true
    &&coll.current_parent_acquisition_count_known===true&&coll.current_parent_acquisitions===1
    &&coll.original285_acquisitions===1&&coll.acceptance_claimed===false);
  ck("custody.binding-artifact-only-identity",coll.binding.bytes===136849
    &&coll.binding.computed_git_blob==="28130c28ecb88b4383c0af116fa64c86be15c78e"
    &&coll.binding.sha256==="48bfab697665ae418b1019b595d259d472bfde35417e51348a1f2e66f0125afb");
  const canonicalLog=clean.slice(397,464).join("\n")+"\n";
  x.canonicalLog=canonicalLog;x.canonicalLogIdentity=rawId(canonicalLog);
  ck("log.complete-canonical-byte-reconstruction",recEqual(x.canonicalLogIdentity,A.canonical_log)
     &&x.canonicalLogIdentity.bytes===5240
     &&x.canonicalLogIdentity.computed_git_blob==="60bdcac53dc96b6ccfc633b10462287796a6ca68");
  ck("log.exact-canonical-completion",canonicalLog.includes("[build] OK\n")
    &&canonicalLog.includes("[kernel replay] 22 module(s); 0 unchanged since lean4checker last accepted them; 22 to re-check\n")
    &&canonicalLog.includes("[kernel replay] 22 module(s) re-checked by lean4checker in 0.9 min\n")
    &&canonicalLog.includes("[axioms] 24 endpoints checked\n")
    &&canonicalLog.endsWith("ALL CHECKS PASSED (changed files only, against "+base+")\n"));
  const built=[...canonicalLog.matchAll(/\b(?:Built|Building) (P196\.[A-Za-z0-9_.]+)/g)].map(m=>m[1]);
  ck("log.only-observed-new-build",eq(built,M.new_build_modules));
  ck("log.no-accepted-build-token",built.every(m=>!M.retained_modules.includes(m)));
  ck("log.cached-Lake-replay-distinguished",canonicalLog.includes(" Replayed ")
    &&x.C.phases.kernel_replay.requested_replay_count===22);
}

function recovery291SourcesAndStatements(x) {
  const {ck,eq,sameSet,rawId,recEqual,occurrence,input,M,N,C,A}=x;
  const modules=M.targets.map(t=>t.module),graph=new Map(M.source_graph.map(r=>[r.module,r]));
  ck("sources.complete-pools",Object.keys(input.sources).length===37&&Object.keys(input.audits).length===22
    &&sameSet(Object.keys(input.sources),M.source_graph.map(r=>r.module))
    &&sameSet(Object.keys(input.audits),modules));
  ck("sources.manifest-target-order",modules.length===22&&new Set(modules).size===22
    &&eq(A.target_modules,modules)&&eq(N.target_modules,modules));
  ck("sources.exact-math-and-custody-counts",M.expected_mathematical_source_closure===35
    &&M.expected_custody_source_graph===37&&M.source_graph.length===37&&M.compile_closure.length===35);
  const actualImports={};
  for(const row of M.source_graph){
    const body=input.sources[row.module],id=rawId(body);
    actualImports[row.module]=[...body.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    ck("source.identity."+row.module,id.computed_git_blob===row.git_blob&&id.bytes===row.bytes);
    ck("source.imports."+row.module,eq(actualImports[row.module],row.imports));
    ck("source.canonical-native-binding."+row.module,C.source_modules_sha256[row.module]===id.sha256
      &&recEqual(N.protected_sources.files[row.path],id));
  }
  const seen=new Set(),active=new Set();let cycle=false,missing=false;
  function visit(m){
    if(m==="Std")return;
    if(active.has(m)){cycle=true;return;}
    if(seen.has(m))return;
    if(!graph.has(m)){missing=true;return;}
    active.add(m);for(const d of actualImports[m])visit(d);active.delete(m);seen.add(m);
  }
  for(const m of modules)visit(m);
  ck("graph.full-closure",!cycle&&!missing&&seen.size===35&&sameSet([...seen],M.compile_closure));
  const extras=M.source_graph.map(r=>r.module).filter(m=>!seen.has(m));
  ck("graph.retained-native2-not-added-imports",sameSet(extras,Object.keys(N.retained_native2_keys))
    &&extras.length===2&&extras.every(m=>M.retained_modules.includes(m)));
  for(let i=0;i<M.targets.length;i++){
    const row=M.targets[i],body=input.sources[row.module],id=rawId(body);
    ck("target.source-input."+row.module,row.git_blob===graph.get(row.module).git_blob
      &&row.bytes===id.bytes&&row.canonical_path===graph.get(row.module).path
      &&A.target_source_blobs[row.module]===id.computed_git_blob
      &&recEqual(N.protected_sources.files[row.path],id));
    const deps=actualImports[row.module].filter(d=>modules.includes(d));
    ck("target.dependency-order."+row.module,eq(M.fresh_module_dependencies[row.module],deps)
       &&deps.every(d=>modules.indexOf(d)<i));
  }
  function headerParts(header){
    let s=header.replace(/^(?:theorem\s+\S+|example)/,""),p=0,count=0;
    while(/\s/.test(s[p]||""))p++;
    while("({[".includes(s[p]||"\0")){
      const open=s[p],close={"(":")","{":"}","[":"]"}[open],start=p;
      let depth=0,end=-1;
      for(let j=p;j<s.length;j++){if(s[j]===open)depth++;if(s[j]===close&&--depth===0){end=j;break;}if(s[j]!==close&&s[j]!==open){}}
      if(end<0)throw new Error("Unbalanced binder in checked public header");
      if(open==="("){
        const inside=s.slice(start+1,end),colon=inside.indexOf(":");
        if(colon<0)throw new Error("Untyped explicit binder in checked public header");
        count+=inside.slice(0,colon).trim().split(/\s+/).filter(Boolean).length;
      }
      p=end+1;while(/\s/.test(s[p]||""))p++;
    }
    if(s[p]!==":")throw new Error("Missing public result delimiter");
    return {count,result:s.slice(p+1).trim(),example:header.replace(/^theorem\s+\S+/,"example")};
  }
  const endpointInputs=M.imported_audit_inputs.flatMap(r=>r.endpoints);
  ck("statements.exact-24-endpoint-order",M.endpoints.length===24&&eq(endpointInputs,M.endpoints)
    &&eq(A.full_source_endpoints.requested,M.endpoints));
  ck("statements.literal-type-records",eq(M.audit_public_types,A.complete_source_public_types)
    &&eq(M.audit_public_types,N.full_public_types)
    &&eq(M.audit_result_types,A.public_result_types)&&eq(M.audit_result_types,N.full_result_types)
    &&eq(M.audit_explicit_argument_counts,A.explicit_endpoint_argument_counts)
    &&eq(M.audit_explicit_argument_counts,N.explicit_argument_counts));
  let argumentTotal=0;
  for(const row of M.imported_audit_inputs){
    const audit=input.audits[row.module],id=rawId(audit);
    ck("audit.identity."+row.module,id.computed_git_blob===row.git_blob&&id.bytes===row.bytes
       &&recEqual(N.protected_sources.files[row.path],id));
    ck("audit.module-import."+row.module,
      [...audit.matchAll(/^import\s+([^\r\n]+)/gm)].some(m=>m[1].trim()===row.module));
    ck("audit.endpoint-map."+row.module,eq(M.source_audit_declarations[row.module],row.endpoints)
      &&row.full_example_headers.length===row.endpoints.length
      &&row.proof_delimiters.length===row.endpoints.length);
    for(let j=0;j<row.endpoints.length;j++){
      const e=row.endpoints[j],h=M.audit_public_types[e],p=headerParts(h),delimiter=M.source_proof_delimiters[e];
      ck("statement.full-source."+e,occurrence(input.sources[row.module],h+delimiter)===1
        &&h.startsWith("theorem "+e.split(".").at(-1))
        &&p.count===M.audit_explicit_argument_counts[e]&&p.result===M.audit_result_types[e]);
      ck("statement.full-imported."+e,p.example===row.full_example_headers[j]
        &&occurrence(audit,row.full_example_headers[j]+row.proof_delimiters[j])===1
        &&row.proof_delimiters[j]===M.audit_proof_delimiters[e]
        &&row.explicit_arguments[j]===p.count);
      argumentTotal+=p.count;
    }
  }
  ck("statements.exact-arities",argumentTotal===382
    &&eq(M.endpoints.map(e=>M.audit_explicit_argument_counts[e]),
      [24,9,22,9,10,30,13,22,20,9,20,19,9,21,9,13,11,13,20,9,24,13,20,13]));
  for(const support of M.full_support_literals)
    ck("support.literal."+support.name,support.matching_source_modules.length>0
      &&support.matching_source_modules.every(m=>occurrence(input.sources[m],support.full_literal)===1));
  ck("support.complete-count",M.full_support_literals.length===11);
  ck("repair.only-selected-new-build",eq(M.new_build_modules,[
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput"])
    &&graph.get(M.new_build_modules[0]).git_blob==="d109976d9f33b38c40453a4758911400c616c729"
    &&input.sources[M.new_build_modules[0]].includes("OverflowNormalizationNine.outer_large_overflow")
    &&!input.sources[M.new_build_modules[0]].includes("NormalizationBridge.outer_large_overflow"));
  ck("sources.owner-record-count",M.retained_owner_pins.length===6
    &&sameSet(M.retained_owner_pins.flatMap(r=>r.modules),M.retained_modules));
  for(const owner of M.retained_owner_pins)
    ck("sources.owner-reported-pin."+owner.project,N.protected_sources.files[owner.path]?.computed_git_blob===owner.git_blob);
  for(const [m,pin] of Object.entries(M.retained_source_pins))
    ck("sources.retained-pin."+m,graph.get(m)?.git_blob===pin.git_blob&&graph.get(m)?.path===pin.path
       &&graph.get(m)?.bytes===pin.bytes);
  ck("sources.controls-count",M.protected_control_paths.length===5&&Object.keys(N.protected_sources.files).length===134
    &&N.protected_sources.absent_instruction_files.length===17);
  for(const [path,sha] of Object.entries(M.protected_control_sha256))
    ck("sources.control-sha."+path,N.protected_sources.files[path]?.sha256===sha);
  for(const [name,pin] of Object.entries(M.helper_blobs))
    ck("sources.helper-pin."+name,N.protected_sources.files[M.packet+"/"+name]?.computed_git_blob===pin);
  ck("sources.current-registry",N.protected_sources.files[M.registry_path]?.computed_git_blob===M.helper_blobs["Registry.json"]);
  x.targetModules=modules;
}

function recovery291CanonicalAndImports(x) {
  const {U,ck,eq,sameSet,rawId,recEqual,M,C,A,N,I,input,compact,source,base,compiler,toolchain}=x;
  const modules=M.targets.map(t=>t.module);
  ck("canonical.complete-success",C.schema===1&&C.status==="passed"&&eq(C.errors,[])
    &&C.source_commit===source&&C.base===base&&C.mode==="changed"
    &&C.toolchain===toolchain&&C.compiler_version===compiler);
  ck("canonical.rules-build-axioms",C.phases.rules.status==="passed"&&eq(C.phases.rules.errors,[])
    &&C.phases.build.status==="passed"&&C.phases.build.returncode===0
    &&C.phases.build.selected_module_count===22
    &&C.phases.axioms.status==="passed"&&C.phases.axioms.endpoint_entries_checked===24
    &&eq(C.phases.axioms.errors,[]));
  ck("canonical.exact-selected-scope",eq(C.requested_build_modules,[...modules].sort())
    &&eq(C.requested_audit_projects,[M.registry_key])&&C.kernel_replay_batch_size===1);
  const replay=C.phases.kernel_replay;
  ck("canonical.full-22-FIRST",replay.status==="passed"&&eq(replay.errors,[])&&replay.module_count===22
    &&replay.requested_replay_count===22&&replay.accepted_unchanged_count===0
    &&replay.incomplete_count===0&&replay.batch_size===1&&Object.keys(replay.accepted_module_keys).length===22
    &&eq(replay.accepted_module_keys,A.accepted_module_keys)
    &&sameSet(Object.keys(replay.accepted_module_keys),modules));
  ck("canonical.no-old-kernel-replay",M.retained_modules.every(m=>!(m in replay.accepted_module_keys))
    &&M.retained_modules.every(m=>!C.requested_build_modules.includes(m)));
  ck("canonical.engine-and-parser",C.verification_script_sha256===M.protected_control_sha256["tools/verify.py"]
    &&eq(C.verification_support_sha256,{"lean_source.py":M.protected_control_sha256["tools/lean_source.py"]})
    &&N.protected_sources.files["tools/verify.py"].computed_git_blob===M.canonical_verifier.git_blob
    &&N.protected_sources.files["tools/lean_source.py"].computed_git_blob===M.source_validator.git_blob);
  function pythonSortedJSON(v){
    if(Array.isArray(v))return "["+v.map(pythonSortedJSON).join(", ")+"]";
    if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+": "+pythonSortedJSON(v[k])).join(", ")+"}";
    return JSON.stringify(v);
  }
  ck("canonical.full-source-tree-hash",rawId(pythonSortedJSON({
     modules:C.source_modules_sha256,registry:C.registry_sha256,toolchain:C.toolchain})).sha256===C.source_tree_sha256
    &&Object.keys(C.source_modules_sha256).length===7109);
  const allowed=["Classical.choice","Quot.sound","propext"];
  ck("canonical.exact-axiom-allowance",eq(C.allowed_axioms,allowed)
     &&sameSet(Object.keys(C.endpoint_audits),[M.registry_key]));
  const audit=C.endpoint_audits[M.registry_key];
  ck("canonical.exact-source-endpoints",eq(audit.requested,M.endpoints)
     &&sameSet(Object.keys(audit.observed_axioms),M.endpoints)
     &&eq(audit.observed_axioms,compact.observed_axioms)&&eq(A.full_source_endpoints,audit));
  for(const e of M.endpoints)
    ck("axioms."+e,Array.isArray(audit.observed_axioms[e])
      &&audit.observed_axioms[e].every(a=>allowed.includes(a))
      &&new Set(audit.observed_axioms[e]).size===audit.observed_axioms[e].length);
  ck("acceptance.success-and-source",A.schema==="p196-corridor22-22-first-24-full-acceptance-v1"
    &&A.status==="TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED"
    &&A.source_commit===source&&A.base_commit===base&&M.base_commit===base);
  for(const [field,value] of Object.entries({new_builds:1,first_same_object_replays:22,
      full_source_audits:24,full_imported_examples:24,explicit_arguments:382,
      old_source_compilations:0,old_kernel_replays:0,synthetic_ledger_entries:0,
      old_original_provider_acquisitions:0,current_parent_acquisitions:1,
      original279_acquisitions:0,original285_acquisitions:1,
      historical_semantic_controller_calls:0,separate_capsule_acquisitions:0}))
    ck("acceptance.scope."+field,A[field]===value);
  for(const [field,key] of [["manifest","manifest"],["intake","intake"],["canonical_report","canonical"],["full_imported_audits","imported"]])
    ck("acceptance.raw-link."+field,recEqual(A[field],x.ids[key]));
  ck("acceptance.complete-original-and-preservation",
    A.complete_parent_archive_present_and_authenticated===true
    &&A.complete_parent_archive_retention_required_in_artifact===true
    &&A.all252_preinstalled_bytes_and_stat_fingerprints_unchanged===true
    &&A.all259_unchanged_across_full_imported_examples===true
    &&eq(A.original_authority,N.original_authority));
  ck("imported.complete-success",I.schema==="p196-source35-corridor22-full-imported-audits-v1"
    &&I.status==="ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED"&&I.source_commit===source
    &&I.full_example_count===24&&I.results.length===22&&eq(I.inputs,M.imported_audit_inputs)
    &&I.accepted_input_compilations===0&&I.kernel_replay_invocations===0);
  const empty=rawId("");
  for(let i=0;i<I.results.length;i++){
    const r=I.results[i],d=M.imported_audit_inputs[i],auditId=rawId(input.audits[d.module]);
    ck("imported.result."+i,r.module===d.module&&r.source_git_blob===d.git_blob
      &&eq(r.endpoints,d.endpoints)&&eq(r.explicit_arguments,d.explicit_arguments)
      &&recEqual(r.source,auditId)&&r.returncode===0&&r.timeout===false);
    ck("imported.command."+i,eq(r.command,["lake","env","lean",
      "/home/runner/work/_temp/"+M.runtime+"-full-imported-audits/Audit"+i+".lean"]));
    ck("imported.cleanup."+i,r.cleanup.group_absent===true&&r.cleanup.parent_reaped===true
      &&r.cleanup.output_pipe_complete===true&&r.cleanup.term_sent===false&&r.cleanup.kill_sent===false
      &&Number.isSafeInteger(r.cleanup.pid)&&r.cleanup.pid>0&&r.cleanup.pgid===r.cleanup.pid);
    const elapsed=r.elapsed_seconds;
    const num=typeof elapsed==="number"?elapsed:Number(elapsed?.source);
    ck("imported.duration-and-log-identity."+i,Number.isFinite(num)&&num>=0&&num<60
      &&Number.isSafeInteger(r.log.bytes)&&r.log.bytes>=0
      &&/^[0-9a-f]{40}$/.test(r.log.computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.log.sha256)
      &&(r.log.bytes!==0||recEqual(r.log,empty)));
  }
  ck("imported.log-visibility-partition",I.results.filter(r=>r.log.bytes===0).length===9
    &&I.results.filter(r=>r.log.bytes>0).length===13);
  ck("imported.literal-arity-total",I.results.reduce((n,r)=>n+r.explicit_arguments.reduce((s,v)=>s+v,0),0)===382);
  ck("compiler.phases",sameSet(Object.keys(A.compiler_observations),
      ["before-acquisition","before-installation","after-native"])
    &&N.compiler_version_observation===compiler
    &&eq(N.compiler_observation_record,A.compiler_observations["before-installation"]));
  const stdout=rawId(compiler+"\n");
  for(const phase of Object.keys(A.compiler_observations)){
    const q=A.compiler_observations[phase];
    ck("compiler.observation."+phase,q.returncode===0&&q.timeout_seconds===30
      &&recEqual(q.stdout,stdout)&&q.receipt.bytes>0
      &&/^[0-9a-f]{40}$/.test(q.receipt.computed_git_blob)&&/^[0-9a-f]{64}$/.test(q.receipt.sha256));
  }
  ck("compiler.stderr-qualified",A.compiler_observations["before-acquisition"].stderr.bytes===164
    &&recEqual(A.compiler_observations["before-installation"].stderr,empty)
    &&recEqual(A.compiler_observations["after-native"].stderr,empty));
}

function recovery291ProductsAndLedger(x) {
  const {ck,eq,sameSet,recEqual,M,N,A,I,C,compact,foundation}=x;
  function paths(module){
    const stem=module.replace(/\./g,"/");
    return [
      "lean/.lake/build/lib/lean/"+stem+".olean",
      "lean/.lake/build/lib/lean/"+stem+".olean.hash",
      "lean/.lake/build/lib/lean/"+stem+".ilean",
      "lean/.lake/build/lib/lean/"+stem+".ilean.hash",
      "lean/.lake/build/lib/lean/"+stem+".trace",
      "lean/.lake/build/ir/"+stem+".c",
      "lean/.lake/build/ir/"+stem+".c.hash"
    ];
  }
  const targets=M.targets.map(r=>r.module),old=M.retained_modules,cache=M.compiled_cache_modules;
  const oldPaths=old.flatMap(paths),cachePaths=cache.flatMap(paths),targetPaths=targets.flatMap(paths);
  const protectedPaths=[...oldPaths,...cachePaths],finalPaths=[...oldPaths,...targetPaths];
  const buildPaths=M.new_build_modules.flatMap(paths);
  ck("products.partition-modules",old.length===15&&cache.length===21&&targets.length===22
    &&new Set([...old,...cache]).size===36&&new Set([...old,...targets]).size===37
    &&sameSet(cache,targets.filter(m=>!M.new_build_modules.includes(m))));
  ck("products.partition-counts",oldPaths.length===105&&cachePaths.length===147&&targetPaths.length===154
     &&protectedPaths.length===252&&finalPaths.length===259&&buildPaths.length===7);
  ck("intake.status-and-scope",N.schema==="p196-corridor22-105-accepted-147-compiled-intake-v1"
    &&N.status==="ACCEPTED105_AND_COMPILED_ONLY147_READY_FOR22_FIRSTS"
    &&N.source_commit===x.source&&N.base_commit===x.base
    &&N.retained_modules===15&&N.retained_products===105&&N.compiled_only_modules===21
    &&N.compiled_only_products===147&&N.protected_products===252&&N.installed_files_including_ledger===253);
  ck("intake.no-proofs-or-synthetic-keys",N.accepted_input_compilations===0&&N.accepted_input_replays===0
    &&N.ledger_entries_synthesized===0&&N.source_overwrites===0&&N.historical_controller_calls===0);
  ck("intake.complete-absence-records",sameSet(N.initial_target_products_absent,targetPaths)
    &&sameSet(N.fresh_products_absent,buildPaths)&&sameSet(M.compiled_cache_product_paths,cachePaths));
  ck("intake.initially-unaccepted-cache-status",
    N.compiled_only_status==="COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"
    &&A.prior_compile_cache_scope==="21_UNACCEPTED_MODULES_BEFORE_CURRENT22_FIRSTS"
    &&M.compiled_cache_authority==="WHOLE285_BOUND_BYTES_AND_SAME_SOURCE_GRAPH;NO_PRIOR_ACCEPTANCE");
  ck("products.exact-raw-record-sets",sameSet(Object.keys(M.retained_product_records),oldPaths)
    &&sameSet(Object.keys(N.installed_original_product_records),protectedPaths)
    &&sameSet(Object.keys(N.installed_dependency_fingerprints),protectedPaths)
    &&sameSet(Object.keys(A.fresh_product_records),targetPaths)
    &&sameSet(Object.keys(A.all259_product_fingerprints),finalPaths));
  ck("products.complete-imported-sets",sameSet(Object.keys(I.all259_product_fingerprints_before),finalPaths)
    &&sameSet(Object.keys(I.all259_product_fingerprints_after),finalPaths));
  const fields=["bytes","ctime_ns","device","inode","mtime_ns","sha256","size"];
  const taggedInteger=v=>v&&v.$p196_json_number==="unsafe-integer"&&/^[0-9]{16,}$/.test(v.source);
  for(const path of finalPaths){
    const fp=A.all259_product_fingerprints[path],record=A.fresh_product_records[path]||N.installed_original_product_records[path];
    ck("fingerprint.final-and-imported."+path,sameSet(Object.keys(fp),fields)
      &&Number.isSafeInteger(fp.bytes)&&fp.bytes>=0&&fp.size===fp.bytes
      &&fp.bytes===record.bytes&&fp.sha256===record.sha256
      &&taggedInteger(fp.mtime_ns)&&taggedInteger(fp.ctime_ns)
      &&Number.isSafeInteger(fp.inode)&&fp.inode>0&&Number.isSafeInteger(fp.device)&&fp.device>0
      &&eq(fp,I.all259_product_fingerprints_before[path])&&eq(fp,I.all259_product_fingerprints_after[path]));
  }
  for(const path of protectedPaths){
    const original=N.installed_original_product_records[path],dest=N.destinations[path];
    ck("fingerprint.protected-current-epoch."+path,
       eq(N.installed_dependency_fingerprints[path],A.all259_product_fingerprints[path])
       &&dest.newly_installed===true&&recEqual(dest.record,original)
       &&(M.retained_product_records[path]===undefined||recEqual(M.retained_product_records[path],original)));
  }
  ck("intake.destination-scope",Object.keys(N.destinations).length===253
    &&sameSet(Object.keys(N.destinations),[...protectedPaths,"lean/.lake/kernel-replay-ok.json"]));
  ck("keys.retained-15-objects",sameSet(Object.keys(A.retained_accepted_keys),old)
    &&eq(A.retained_accepted_keys,M.retained_accepted_keys)
    &&eq(A.retained_accepted_keys,N.accepted_module_keys)
    &&eq(A.retained_accepted_keys,N.original_authority.accepted_module_keys)
    &&Object.values(A.retained_accepted_keys).every(k=>/^[0-9a-f]{64}$/.test(k)));
  ck("keys.cached-21-FIRST-correspondence",sameSet(Object.keys(N.compiled_only_module_keys),cache)
    &&eq(N.compiled_only_module_keys,A.prior_compiled_only_module_keys)
    &&eq(N.compiled_only_module_keys,N.original_authority.compiled_only_module_keys)
    &&cache.every(m=>N.compiled_only_module_keys[m]===A.accepted_module_keys[m]));
  ck("keys.new-22-authority-records",sameSet(Object.keys(A.accepted_module_keys),targets)
    &&eq(A.accepted_module_keys,C.phases.kernel_replay.accepted_module_keys)
    &&eq(A.accepted_module_keys,compact.accepted_module_keys)
    &&Object.values(A.accepted_module_keys).every(k=>/^[0-9a-f]{64}$/.test(k)));
  ck("keys.native2-retained",Object.keys(N.retained_native2_keys).length===2
    &&eq(N.retained_native2_keys,A.retained_native2_keys)&&eq(N.retained_native2_keys,compact.retained_native2_keys)
    &&Object.entries(N.retained_native2_keys).every(([m,k])=>A.retained_accepted_keys[m]===k));
  ck("trace.cache-record-set",sameSet(Object.keys(N.compiled_only_trace_records),cache)
    &&eq(N.compiled_only_trace_records,A.prior_compiled_only_trace_records)
    &&eq(N.compiled_only_trace_records,N.original_authority.compiled_only_trace_records));
  for(const module of cache)
    ck("trace.cache-byte-record."+module,
      recEqual(N.compiled_only_trace_records[module],
        N.installed_original_product_records["lean/.lake/build/lib/lean/"+module.replace(/\./g,"/")+".trace"]));
  const oldLedger={bytes:11937,computed_git_blob:"d1401645fbccca16fdcdcf471bc17ab906fa9c43",
    sha256:"e8580bc815c70f07d9a616686e68c52aa3fdf2b217c8c8b695bab443ff08ee77"};
  const newLedger={bytes:15176,computed_git_blob:"d567914abde94a738116606b441fc40bf328b689",
    sha256:"1b6a3a71be45b8428a6b7841085ff0df55a0563e8f731359eb156036f3543c7e"};
  ck("ledger.exact-old-raw-identity",recEqual(oldLedger,N.genuine_original279_ledger)
    &&recEqual(oldLedger,A.genuine_original279_ledger)
    &&recEqual(oldLedger,M.genuine_current279_baseline_ledger)
    &&recEqual(oldLedger,N.original_authority.genuine_original279_ledger)
    &&recEqual(oldLedger,N.original_authority.accepted279_authority.genuine_original279_ledger)
    &&recEqual(oldLedger,N.destinations["lean/.lake/kernel-replay-ok.json"].record)
    &&N.destinations["lean/.lake/kernel-replay-ok.json"].newly_installed===true);
  ck("ledger.exact-current-raw-identity",recEqual(newLedger,A.current_ledger)
    &&recEqual(newLedger,I.ledger_before)&&recEqual(newLedger,I.ledger_after)
    &&recEqual(newLedger,compact.current_ledger));
  ck("ledger.Foundation-object-not-ledger-membership",foundation in A.retained_accepted_keys
    &&N.foundation_key_present_in_genuine_ledger===false
    &&N.original_authority.foundation_key_present_in_ledger===false
    &&N.original_authority.accepted279_authority.foundation_key_present_in_ledger===false
    &&A.foundation_key_present_in_current_ledger===false&&compact.foundation_key_present===false);
  ck("ledger.whole-old-plus-only-22-hosted-claim",compact.genuine_current279_ledger_plus_22_actual_first_keys===true
    &&M.ledger_policy==="COPY_CURRENT279_RAW;ADD_ONLY_22_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT"
    &&compact.synthetic_keys===0&&A.synthetic_ledger_entries===0);
  ck("intake.current-not-historical-stat-epoch",N.original_authority.historical_stat_epochs_are_not_current_installation_stats===true
    &&N.original_authority.accepted279_authority.historical_stats_are_not_current_installation_stats===true);
  const h=N.original_authority;
  ck("authority.retained-historical-qualification",h.accepted_modules===15&&h.accepted_products===105
    &&h.compiled_only_products===147&&h.failed_products_admitted===0&&h.fresh_acceptance_claimed===false
    &&h.pending_first_replays===22&&h.pending_full_imported_examples===24
    &&h.accepted_compilations===0&&h.accepted_replays===0&&h.synthetic_ledger_entries===0
    &&eq(h.protected_product_records,N.installed_original_product_records));
  ck("authority.actual285",h.source_commit==="b36eb89c0e307a72a113fda418a4e5722a0d23ed"
    &&h.run_id===51995312297&&h.job_id===160762692899
    &&h.base_commit==="19efdc558725ef265f5e2a63e03f96a36b866a4c");
  const ac=N.acquisition,outer=ac.outer285,inner=ac.retained279_transport;
  ck("authority.one285-no279-provider",ac.current_parent_acquisitions===1&&ac.original285_acquisitions===1
    &&ac.original279_acquisitions===0&&ac.old_original_provider_acquisitions===0
    &&ac.separate_capsule_acquisitions===0&&ac.historical_semantic_controller_calls===0);
  ck("authority.complete285-into279-records",outer.payload_files===401&&outer.raw_view_files===401&&outer.zip_files===402
    &&outer.all_member_names_sizes_and_raw_identities_authenticated===true&&outer.complete_original285_retained===true
    &&outer.retained_inner_member==="original/original279.zip"
    &&outer.inner_archive_materialized_only_for_local_read===true
    &&inner.payload_files===255&&inner.raw_view_files===255&&inner.zip_files===256
    &&inner.all_member_names_sizes_and_raw_identities_authenticated===true&&inner.complete_original279_retained===true
    &&inner.inner_archive_separately_materialized===false&&recEqual(outer.retained_inner_record,inner.archive)
    &&recEqual(ac.archive,outer.archive)&&recEqual(A.archive,outer.archive));
  ck("authority.compiler-before-acquisition",eq(ac.compiler_before_acquisition,A.compiler_observations["before-acquisition"]));
  ck("lossless.timestamp-counts",x.parsed.acceptance.statistics.tagged_numbers===518
    &&x.parsed.imported.statistics.tagged_numbers===1058&&x.parsed.intake.statistics.tagged_numbers===505
    &&x.parsed.canonical.statistics.tagged_numbers===0);
}

function recovery291ControllerBoundaries(x) {
  const {ck,rawId,input,M,N,occurrence}=x;
  const core=input.controllers.core,checker=input.controllers.checker,collector=input.controllers.collector;
  ck("controller.exact-core",rawId(core).computed_git_blob==="13c72a90d46f987b8653aa9e043eca76b231b31b"
    &&M.restorer_source_git_blob==="13c72a90d46f987b8653aa9e043eca76b231b31b");
  ck("controller.exact-checker",rawId(checker).computed_git_blob===M.helper_blobs["check.py"]
    &&M.helper_blobs["check.py"]==="db86496fe6c1f85fa3b86189eec91c53f645b4ee"
    &&checker.includes('manifest["restorer_source_git_blob"]')&&checker.includes("t.finish_after_and_check()"));
  ck("controller.exact-collector",rawId(collector).computed_git_blob===M.helper_blobs["collect_evidence.py"]
    &&M.helper_blobs["collect_evidence.py"]==="a2461b23bab748f519ef371411895c2c96e3a1fa");
  const anchors={
    "fresh-authority-after":'authority = a.authenticate_inputs(root, remaining)',
    "live-intake":'a.require_live_authority(authority)',
    "raw-product-recheck":'require(regular_bytes(root, name) == data, "An original product changed: " + name)',
    "live-current-stat":'fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)',
    "key-olean":'h.update(regular_bytes(root, stem + ".olean"))',
    "key-trace":'h.update(regular_bytes(root, stem + ".trace"))',
    "exact-whole-ledger":'and ledger == {**parent["ledger"], **keys}',
    "no-Foundation-entry":'require(FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger,',
    "preexisting-FiveTwo-retained":'and ledger.get(FIVE_TWO) == FIVE_TWO_KEY',
    "no-cache-key-change":'== parent["cache_keys"]',
    "22-FIRST":'replay["requested_replay_count"] == 22',
    "no-unchanged-or-incomplete":'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0',
    "no-old-build":'require(unexpected == [], "An accepted old source was compiled")',
    "all-259-imported":'require(before == after == canonical["final_fingerprints"] and len(after) == 259,',
    "same-imported-ledger":'receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])',
    "final-252-same-epoch":'require(old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 252,',
    "complete-imported-command":'row["command"] == ["lake", "env", "lean", str(work / ("Audit" + str(ordinal) + ".lean"))]',
    "owned-cleanup":'cleanup["parent_reaped"] is True and cleanup["group_absent"] is True',
    "log-truncation-honest":'"displayed_build_log_may_be_truncated": True',
    "failure-not-acceptance":'"acceptance_claimed": False',
    "no-current-authority-from-manifest":'"current_runtime_authority":'
  };
  for(const [id,text] of Object.entries(anchors))
    ck("controller.guard."+id,core.includes(text));
  ck("controller.raw-export-bounds",collector.includes("cap, total_cap, chunk_size = 8 * 1024 * 1024, 16 * 1024 * 1024, 49152")
    &&collector.includes('require(c.record(raw) == pin, "Exported raw current bytes changed")')
    &&collector.includes('"raw_json_reserialized": False'));
  ck("controller.whole-parent-retention",collector.includes('output_path("original/original285.zip")')
    &&collector.includes('"retained_original279_member_in_original285": SPEC["retained_inner"]["member"]')
    &&collector.includes('"acceptance_claimed": False'));
  ck("controller.exact-resource-contract",JSON.stringify(M.resource_limits)===JSON.stringify({
    restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,
    imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1}));
  ck("manifest.inactive-authority-fields-not-promoted",M.current_runtime_authority.ready===false
    &&["source_commit","run_id","job_id","receipt","keys"].every(k=>M.current_runtime_authority[k]===null));
}
