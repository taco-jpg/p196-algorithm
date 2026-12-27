"use strict";
function reviewA0Consumer25IndependentSource(input, U) {
  const checks = [];
  const check = (label, ok, details) => checks.push({label, pass:!!ok, ...(ok || details === undefined ? {} : {details})});
  const canonical = x => Array.isArray(x) ? x.map(canonical) : x && typeof x === "object" ? Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])) : x;
  const equal = (a,b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  const norm = r => ({bytes:r.bytes, computed_git_blob:r.computed_git_blob || r.git_blob || r.git_blob_identity, sha256:r.sha256});
  const identity = body => U.rawIdentity(U.utf8Encode(body,16777216));
  const inverse = input.inverse, pool = inverse.pool, refs = inverse.refs;
  const body = ref => pool[ref].body;
  const json = ref => JSON.parse(body(ref));
  const refsExpected = {
    controller:"b5958bebc2cab6a3dc424e3c3837adc16b37759c",
    scope:"27536e0efefdad42b9f2862750c263f943280f0e",
    binding:"9e3fcfa852f8d975c85fa4acca20b72f4855ca37",
    source_interface:"2bc74d85e9f568071867834f8096db7db5145c3b",
    api:"e1c5c8b7e4a7f5766edb08bf16222d25d35d887b",
    output_contract:"4c6ceaf1b1b88b6c66e9946f3190593929811633",
    source:"83c8c006dca051780069838832fac7f66665802c",
    audit:"3ba9f2c02d782c0d1fa148f42fe5a8f139ee2896",
    plan:"03fb8fe47919ff97f3233b634f0c9e0cebce384f",
    accepted38_manifest:"163645b38f5a7d3783e1928714eaebfd6b0848b4",
    accepted38_admission:"85df2ef728375d40b92b3fde8a6e0df5310d5461",
    accepted38_publication_index:"07733ce19c0dcf4db1673582fa765524e3550b33",
    adoption399:"013d2e9b0ca67af8319e961f829375a7b59cd75c",
    "engine-baseline":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    "exporter-baseline":"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"
  };
  for (const [role,pin] of Object.entries(refsExpected)) check("Exact selected role: "+role, refs[role]===pin);
  check("Complete input has 12 runtime files", input.runtime.length===12);
  check("Complete inverse has 7 pairs, 23 stages and 23 positions", inverse.pair_count===7 && inverse.stage_count===23 && inverse.position_count===23);
  check("Complete body pool has 77 original/draft/selected bodies", Object.keys(pool).length===77);
  for (const [git,item] of Object.entries(pool)) check("Complete pooled bytes: "+git, equal(identity(item.body),norm(item.record)) && norm(item.record).computed_git_blob===git);
  check("Exact original whole inverse serialization", equal(identity(JSON.stringify(inverse,null,2)+"\n"), norm(input.inverse_record)));
  let stages=0, positions=0;
  for (const p of inverse.pairs) {
    let current=body(p.before_ref);
    check("Inverse initial state: "+p.name, !p.before_absent || current==="");
    for (let n=0;n<p.stages.length;n++) {
      const st=p.stages[n], before=body(st.before_ref), after=body(st.after_ref);
      check("Inverse chain before: "+p.name+"/"+n, current===before);
      const spans=st.spans.slice().sort((a,b)=>b.position_code_units-a.position_code_units);
      let forward=before;
      for(const sp of spans) {
        check("Exact positioned source span: "+p.name+"/"+n+"/"+sp.label,
          Number.isSafeInteger(sp.position_code_units) && sp.position_code_units>=0 &&
          before.slice(sp.position_code_units,sp.position_code_units+sp.old_text.length)===sp.old_text &&
          U.utf8Encode(before.slice(0,sp.position_code_units),16777216).length===sp.position_utf8_bytes);
        forward=forward.slice(0,sp.position_code_units)+sp.new_text+forward.slice(sp.position_code_units+sp.old_text.length);
        positions++;
      }
      check("Complete forward source transform: "+p.name+"/"+n,forward===after);
      let reverse=after, delta=0;
      const reverseSpans=st.spans.slice().sort((a,b)=>a.position_code_units-b.position_code_units).map(sp=>{
        const r={...sp,afterPosition:sp.position_code_units+delta}; delta+=sp.new_text.length-sp.old_text.length;return r;
      }).reverse();
      for(const sp of reverseSpans) {
        check("Exact inverse source span: "+p.name+"/"+n+"/"+sp.label,
          reverse.slice(sp.afterPosition,sp.afterPosition+sp.new_text.length)===sp.new_text);
        reverse=reverse.slice(0,sp.afterPosition)+sp.old_text+reverse.slice(sp.afterPosition+sp.new_text.length);
      }
      check("Complete reverse source transform: "+p.name+"/"+n,reverse===before);
      current=after; stages++;
    }
    check("Inverse final complete body: "+p.name,current===body(p.after_ref));
  }
  check("Observed inverse counts equal declared counts",stages===23&&positions===23);
  for (const row of input.runtime) check("Runtime row closes over pooled full body: "+row.path,
    !!pool[row.body_ref]&&equal(norm(row.record),norm(pool[row.body_ref].record)));
  const C=body(refs.controller), S=json(refs.scope), B=json(refs.binding), A=json(refs.api),
    O=json(refs.output_contract), SI=json(refs.source_interface), P=json(refs.plan),
    M=json(refs.accepted38_manifest), Pub=json(refs.accepted38_publication_index),
    Old=json(refs.accepted38_admission), G=json(refs.adoption399), E=body(refs["engine-baseline"]),
    X=body(refs["exporter-baseline"]), src=body(refs.source), audit=body(refs.audit);
  const target=S.targets[0], module=target.module, namespace=target.namespace;
  const expectedCounts={accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,accepted_sidecar_files:38,
    new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,final_context_objects:40,final_context_files:81,
    new_modules:1,new_endpoints:2,explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0};
  check("One literal target, no infrastructure",S.targets.length===1 && S.infrastructure.length===0);
  check("Exact accepted/initial/final counts",equal(S.counts,expectedCounts));
  check("Output/API counts join the same scope",equal(O.counts,expectedCounts)&&equal(SI.counts,expectedCounts));
  check("Mathematical namespace separate from P196 import module",module==="P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion"&&namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion");
  check("Unchanged target source/audit identities",norm(target.source).computed_git_blob===refs.source&&norm(target.audit).computed_git_blob===refs.audit);
  const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  const query=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("Target source import list literal",equal(imports(src),target.imports));
  check("Imported full audit imports only selected target",equal(imports(audit),[module]));
  check("Exact source and audit query names",equal(query(src),target.source_query_tokens)&&equal(query(audit),target.audit_query_tokens));
  check("Both query endpoints namespace-qualified",equal(target.endpoints,target.source_axiom_endpoints)&&equal(target.endpoints,target.audit_axiom_endpoints));
  check("Two endpoints/full13+12/25 arguments",target.endpoints.length===2&&equal(target.audit_example_arities,[13,12])&&target.primary_explicit_arguments===25&&target.supplemental_statements.length===0);
  for (const [i,t] of target.full_statements.entries()) {
    const prefix=t.public_header.slice(0,t.public_header.indexOf(" :\n"));
    const args=[...prefix.matchAll(/\(([^():]+)\s*:\s*[^()]*\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
    check("Literal public header once: "+i,src.split(t.public_header+" := by").length===2);
    check("Literal complete imported caller once: "+i,audit.split(t.full_block).length===2);
    check("Explicit argument names and arity: "+i,equal(args,t.argument_names)&&args.length===[13,12][i]&&t.explicit_arguments===[13,12][i]);
    check("Complete full call uses every supplied argument: "+i,t.full_call==="exact "+t.endpoint.split(".").at(-1)+" "+t.argument_names.join(" "));
    check("Audit header preserves full public type: "+i,t.full_header==="example"+t.public_header.slice(t.public_header.indexOf("\n")));
  }
  check("First result retains TwelfthFront and same width",target.full_statements[0].public_header.endsWith("carry (columnSum b W) W = 0 ∧ W = V"));
  check("Second keeps hs and hE and actual existential b/W",target.full_statements[1].public_header.includes("(hs : 6 ≤ s) (hE : EleventhFront s J v p r z u a U V)")&&target.full_statements[1].public_header.includes("∃ (b : Nat → Nat) (W : Nat)"));
  check("Target and audit have no proof placeholders/new axioms",!/\bsorry\b|\badmit\b|^\s*(?:axiom|unsafe)\b/m.test(src+"\n"+audit));
  check("Target and audit retain strict source options",[src,audit].every(t=>t.includes("set_option autoImplicit false")&&t.includes("set_option Elab.async false")));
  check("Original plan selects identical source/audit/full13+12",P.source===refs.source&&P.audit===refs.audit&&equal(P.public_arities,[13,12])&&P.total_explicit_arguments===25);
  check("Original plan exactly one compile/audit/replay and no support/history",P.source_calls===1&&P.audit_calls===1&&P.official_replays===1&&P.support_calls===0&&P.history_calls===0);
  check("Stage order literal from original plan",equal(S.stage_order.map(r=>r.name),P.jobs.map(r=>r.id))&&equal(S.stage_order.map(r=>r.kind),["compile","audit","replay"]));
  check("No extra/version/support/history process",S.extra_native_processes===0&&S.compiler_version_processes===0&&S.support_calls===0&&S.history_calls===0&&O.compiler_version_calls===0);
  const approved={},sidecars={},oldModules=[];
  for (const r of M.records) {
    oldModules.push(r.module); const base=r.module.replaceAll(".","/");
    approved[base+".lean"]=norm(r.source);
    const os=r.objects.filter(o=>o.path.endsWith(".olean")),is=r.objects.filter(o=>o.path.endsWith(".ilean"));
    check("Manifest has one source/object/sidecar: "+r.module,os.length===1&&is.length===1&&r.objects.length===2);
    approved[base+".olean"]=norm(os[0]);sidecars[base+".ilean"]=norm(is[0]);
  }
  check("Historical38 manifest has exact76 source/object and38 sidecar paths",M.source_count===38&&M.object_file_count===76&&oldModules.length===38&&new Set(oldModules).size===38&&Object.keys(approved).length===76&&Object.keys(sidecars).length===38);
  check("Historical38 scoped admission literal schema/no global claim",Old.schema==="ROOT365_A0_LATE_ELEVENTH_TWELFTH_ACTUAL_ADMISSION"&&Old.global_resolution===false);
  check("Data publication binds manifest and no native credit",Pub.schema==="p196-exact38-data-recovery-publication-v1"&&Pub.selection.manifest===refs.accepted38_manifest&&Pub.selection.files===114&&Pub.selection.modules===38&&Pub.verification.native_calls===0&&Pub.verification.new_lean_acceptance===false);
  const pubPaths=[];
  for (const r of Pub.selection.records) {
    const path=r.module.replaceAll(".","/")+"."+r.extension;pubPaths.push(path);
    check("Published original member identity: "+path,equal(norm(r),r.extension==="ilean"?sidecars[path]:approved[path]));
  }
  check("Publication rows form exact114-member bijection",pubPaths.length===114&&new Set(pubPaths).size===114&&equal(pubPaths.slice().sort(),[...Object.keys(approved),...Object.keys(sidecars)].sort()));
  const gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay", gb=gm.replaceAll(".","/");
  check("Existing generic399 Root and peer admission selected",G.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"&&G.accepted_modules.includes(gm)&&G.independent_review!=null);
  approved[gb+".lean"]=norm(G.accepted_context[gb+".lean"]);
  approved[gb+".olean"]=norm(G.accepted_context[gb+".olean"]);
  check("Exact accepted generic399 source/object",approved[gb+".lean"].computed_git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&approved[gb+".olean"].computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f");
  const project=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,norm(v)]));
  check("Accepted39 context is exactly old38 plus generic pair",equal(project(S.accepted_context),approved)&&Object.keys(approved).length===78);
  check("All38 sidecars exact and no invented generic ilean",equal(project(S.accepted_sidecar_custody),sidecars)&&!Object.keys(sidecars).some(p=>p.startsWith(gb+".")));
  check("Native context excludes all ileans",Object.keys(S.accepted_context).every(p=>p.endsWith(".lean")||p.endsWith(".olean")));
  check("Exact117 direct input paths",S.direct_input_count===117&&equal(S.direct_input_paths.slice().sort(),[...Object.keys(approved).map(p=>"context/"+p),...Object.keys(sidecars).map(p=>"sidecars/"+p),"authority/host-input-validation.json"].sort()));
  check("API accepts same direct117 and complete identities",A.direct_input_count===117&&equal(A.direct_input_paths,S.direct_input_paths)&&equal(project(A.accepted_context),approved));
  const sourceMap=SI.source_bodies, graph={}, graphRows=[];
  let projectEdges=0,stdEdges=0;
  for (const [m,w] of Object.entries(sourceMap)) {
    check("Complete closure source bytes: "+m,equal(identity(w.body),norm(w.record)));
    const im=imports(w.body);graph[m]=im;
    graphRows.push({module:m,imports:im,source:norm(w.record)});
    for(const d of im) if(d.startsWith("P196.")) projectEdges++; else {stdEdges++;check("Only Std external import: "+m,d==="Std");}
    const expected=S.imports.find(r=>r.module===m);
    check("Scope import row matches literal source: "+m,!!expected&&equal(expected.imports,im)&&equal(norm(expected.source),norm(w.record)));
    if(m!==module)check("Closure accepted source already in context: "+m,equal(approved[m.replaceAll(".","/")+".lean"],norm(w.record)));
  }
  const visited=new Set(), pending=[module];
  while(pending.length){const m=pending.pop();if(visited.has(m))continue;visited.add(m);for(const d of graph[m]||[])if(d.startsWith("P196."))pending.push(d);}
  check("Complete40/61/3Std dependency graph",Object.keys(graph).length===40&&projectEdges===61&&stdEdges===3&&SI.closure.project_nodes===40&&SI.closure.project_edges===61&&SI.closure.standard_edges===3);
  check("All40 project sources reachable and supplied",visited.size===40&&[...visited].every(m=>Object.hasOwn(graph,m))&&SI.closure.reachable_project_nodes===40);
  check("Plan graph count preserved",P.project_nodes===40&&P.project_edges===61&&P.required_pairs_before_activation===39);
  check("Source interface carries same whole audit",SI.audit.body===audit&&equal(norm(SI.audit.record),norm(target.audit)));
  const limits=S.limits;
  check("Original180 active budget and0.2 headroom",limits.aggregate_active_seconds===P.limits.aggregate_active_seconds&&limits.aggregate_active_seconds===180&&limits.active_stop_headroom_seconds===0.2);
  check("Original3GiB sampledRSS/8GiBAS/5s cleanup/50ms",limits.sampled_rss_bytes===3221225472&&limits.virtual_memory_bytes===8589934592&&limits.cleanup_wall_seconds===5&&limits.sample_interval_seconds===0.05);
  check("Conservative CPU180/oneCPU/one thread/default stack",limits.overall_cpu_seconds===180&&limits.one_cpu===true&&limits.threads===1&&limits.default_stack_unchanged===true);
  check("Prior consumer cost zero",equal(S.prior_native_costs,{attempts:0,active_seconds:0}));
  const coreRole={lean:P.runtime,lean_shared:P.runtime_shared,official_checker:P.checker};
  check("Exact original Runtime36 three core identities mandatory",S.runtime.required_original_core.length===3&&S.runtime.required_original_core.every(r=>equal(norm(r),norm(coreRole[r.role]))));
  check("Official checker commit preserved",S.runtime.checker_commit===P.checker_source_commit&&A.runtime_input.checker_commit===P.checker_source_commit);
  check("Full fixed R95 manifest and4672 files mandatory",S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&S.runtime.regular_file_count===4672);
  check("Runtime compatibility is not inferred by API",A.runtime_input.full_runtime_compatibility_not_inferred===true&&S.runtime.compatibility_qualification.includes("no broad cross-runtime compatibility"));
  check("Runtime authority/current native results remain NULL",["future_current_execution","future_physical_transport","future_runtime_authority","future_native_result","future_native_acceptance"].every(k=>S[k]===null));
  check("Inactive state cannot satisfy executable active guard",B.state==="INACTIVE_SOURCE_ONLY_CURRENT_INPUT_AND_EXECUTION_UNBOUND"&&A.active_binding_state==="ROOT_BOUND_EXACT39_AND_RUNTIME_FOR_A0_CONSUMER25"&&B.state!==A.active_binding_state);
  check("Binding exact22 keys and API equality",Object.keys(B).length===22&&equal(Object.keys(B).sort(),S.binding_keys.slice().sort())&&equal(A.binding_keys,S.binding_keys));
  const nullFields=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_source_review","current_host_source_review","input_root","runtime_root","host_input_validation_record","physical_transport_record","custody_files"];
  check("All14 current binding fields NULL",nullFields.every(k=>B[k]===null));
  check("Inactive scope/controller exact identity and zero accepted work",equal(norm(B.scope_record),norm(pool[refs.scope].record))&&equal(norm(B.controller_record),norm(pool[refs.controller].record))&&B.accepted_dependency_native_calls===0&&B.provider_requests_by_component===0&&B.current_native_prior_attempts===0);
  check("Exact22 host validation keys and schema",S.host_input_validation.required_fields.length===22&&S.host_input_validation.schema==="p196-a0-consumer25-exact39-local-input-validation-v1"&&equal(A.host_input_validation,S.host_input_validation));
  const groups={
    "Current authority/env before constructor":["check_binding(binding, scope)","super().__init__(scope, scope_raw, binding, binding_raw)",'os.environ.get("GITHUB_REPOSITORY") == scope["repository"]','os.environ.get("GITHUB_SHA") == binding["source_commit"]','os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])','("job_name", "GITHUB_JOB")','pin(binding["controller_record"]) == pin(g.file_record(Path(__file__), 2 * 1024 ** 2))'],
    "Exact input/custody and epoch preparation":['exact_files(self.inputs) == set(s["direct_input_paths"])','g.regular_path(g.root_directory(str(proposed.parent)), proposed.name)','g.require_identity(observed, pin(item["record"]), "whole externally authorized custody")','self.protected_inputs[str(path)] = observed','self.runtime_records, runtime_raw, runtime_id = g.runtime_inventory(s, self.runtime, full=True)','"compatibility_inferred": False','self.evidence / "accepted-sidecars"','self.parent_snapshot = self.context_snapshot()','self.parent_objects = dict(self.objects)','len(self.parent_snapshot) == 78 and len(self.objects) == 39','len(initial) == 80 and len(self.objects) == 39'],
    "Exact scoped three commands":['row == self.scope["targets"][0]','require(module not in self.objects','"-DwarningAsError=true", "-DElab.async=false"','"-o", str(self.context / row["context_object"]), "-i", str(sidecar)','"-o", str(object_path), "-i", str(sidecar), row["context_audit"]','command = [str(self.checker), "--verbose", module]','len(self.stage_records) == 1','len(self.stage_records) == 2','for number, declared in enumerate(self.scope["stage_order"], 1):'],
    "Source/full audit/object checks":['g.observed_axioms(stdout + b"\\n" + stderr, row["source_axiom_endpoints"]','g.observed_axioms(stdout + b"\\n" + stderr, row["audit_axiom_endpoints"]','require(observed["compile"] == observed["audit"]','require(after == before, "Imported audit changed','require(after == before, "Official replay changed','all(after[path] == old for path, old in before.items())','len(self.objects) == 40 and len(final) == 81','all(self.objects[module] == old for module, old in self.parent_objects.items())'],
    "Original active/RSS/cleanup bounds":['left = self.limits["aggregate_active_seconds"] - self.active_seconds','timeout = min(wall - self.limits["active_stop_headroom_seconds"], stage_limit)','self.attempted_native_calls += 1','start_new_session=True','preexec_fn=lambda: self.child_limits(cpu, inherited_mask)','self.sample_owned_group_rss(proc.pid)','sampled > self.limits["sampled_rss_bytes"]','time.sleep(min(self.limits["sample_interval_seconds"], left))','cleanup_started = time.monotonic()','deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]','self.active_seconds += active_elapsed','cleanup_elapsed > self.limits["cleanup_wall_seconds"]','and not rss_exceeded','and not residual_group','self.measured_costs()["aggregate_measured_child_cpu_seconds"] <= 180'],
    "Auxiliary custody/failure/export guards":['require(actual_products == expected_products','require(g.file_record(path)["bytes"] > 0','self.protected_inputs[str(path)] = g.file_record(path)','after, axioms, failure, aux_records = None, None, None, {}','require(failure is None, "Consumer stage rejected','"partial_objects_are_not_acceptance": True','"FAILED_NO_A0_CONSUMER25_ACCEPTANCE"','require(not self.export_errors and not self.raw_exporter.missing_members','len(self.raw_exporter.completed) == 24','"canonical_ledger_written": False']
  };
  for(const [group,tokens] of Object.entries(groups))check("Manual-source boundary reproduced: "+group,tokens.every(t=>C.includes(t)),tokens.filter(t=>!C.includes(t)));
  check("Exactly one selected Popen launch site",C.split("subprocess.Popen(").length===2);
  check("Only the target stage launches that native process",C.split("self.process(").length===2&&C.includes('self.process(name, command, self.limits["aggregate_active_seconds"])'));
  check("Inherited child limits preserve affinity/AS and explicit stack qualification",E.includes("os.sched_setaffinity(0, {self.cpu})")&&E.includes("resource.RLIMIT_AS")&&E.includes("resource.RLIMIT_CPU"));
  check("Same immutable raw exporter handles native24",X.includes("class RawStageExporter")&&S.exporter_limits.raw_export_max_files===24&&S.exporter_limits.raw_export_chunk_bytes===32768);
  const suffixes=["started.json","process-result.json","stdout.bin","stderr.bin"], members=[];
  for(const r of S.stage_order){for(const suf of suffixes)members.push("stages/"+r.name+"/"+suf);members.push("stage-inputs/"+r.name+".json","stage-results/"+r.name+".json");}
  members.push("a0-consumer25-parent-validation.json","runtime-original-validation.json","a0-consumer25-acceptance.json","attempt-result.json","auxiliary-products/01_compile_consumer.json","auxiliary-products/02_full13_full12_audit.json");
  check("Exact24 successful original names and uniqueness",O.success_original_count===24&&equal(O.success_originals.map(r=>r.member),members)&&new Set(members).size===24);
  check("No compiler observation/version files invented",O.compiler_native_observations===0&&O.compiler_version_calls===0&&!members.some(m=>m.includes("compiler-version")));
  check("Three context epochs explicit",equal(O.context_progression,[{phase:"accepted_parent",objects:39,files:78},{phase:"before_new_compile",objects:39,files:80},{phase:"after_compile_audit_replay",objects:40,files:81}]));
  check("Three original auxiliary output names remain outside context",S.auxiliary_products.retained_ilean_files===38&&S.auxiliary_products.retained_ilean_context_installations===0&&["compile_ilean","audit_olean","audit_ilean"].every(k=>S.auxiliary_products[k].startsWith("auxiliary-products/")));
  check("Failure contracts reject every incomplete triple",["pre_constructor","after_constructor","failed_process","failed_compile","failed_audit","failed_replay","raw_export_failure"].every(k=>typeof O.failure_boundaries[k]==="string"&&O.failure_boundaries[k].length>30));
  check("No prospective native/current object/admission fabricated",O.current_execution===null&&O.current_original_log===null&&O.current_object===null&&O.current_final_admission===null);
  check("Pure source packet declares no prohibited invocation",["python_invocations","lean_invocations","official_replay_invocations","actual_verifier_invocations","synthetic_output_invocations","provider_requests","archive_acquisitions","original_log_acquisitions","ref_changes","accepted_dependency_native_calls"].every(k=>input.operations[k]===0));
  const failed=checks.filter(r=>!r.pass);
  return {schema:"p196-a0-consumer25-independent-source-checks-v1",
    status:failed.length?"FAIL_INDEPENDENT_SOURCE_CHECK":"PASS_INDEPENDENT_SOURCE_ONLY_INACTIVE_A0_CONSUMER25",
    checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failed_checks:failed,check_records:checks,
    selected:Object.fromEntries(["controller","scope","binding","source","audit","api","output_contract"].map(k=>[k,norm(pool[refs[k]].record)])),
    source_only:true,source_correction_required:failed.length!==0,
    external_requirements:{exact39_binary_materialization:"UNOBSERVED",complete_R95_compatibility:"OUTSTANDING_NOT_INFERRED_FROM_RUNTIME36_CORE",current_runtime_authority:null,current_execution:null,activation_authorized:false},
    operations:{new_independent_source_checker_invocations:1,author1287_invocations:0,historical_gates:0,python:0,lean:0,actual_readers:0,decoders:0,fixtures:0,original_provider_requests:0,archive_requests:0,refs:0},
    new_native_acceptance:false};
}
