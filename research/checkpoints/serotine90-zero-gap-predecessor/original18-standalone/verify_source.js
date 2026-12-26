function verifyOriginal18StandaloneSource(I) {
  "use strict";
  const checks=[];
  function ck(label,condition,evidence=null){checks.push({label,pass:!!condition,evidence});}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function sets(a,b){return same([...a].sort(),[...b].sort());}
  const J=I.inverse,pool=J.source_pool;
  const U=new Function(pool[I.byte_utility.git_blob]+";return P196RawDataBytes;")();
  const L=new Function(pool[I.parser.git_blob]+";return {maskComments,declaration,binders,normalized,parseExpression};")();
  const idMemo=new Map();
  function id(s){if(idMemo.has(s))return idMemo.get(s);const x=U.rawIdentity(U.utf8Encode(s));const r={git_blob:x.computed_git_blob,bytes:x.bytes,sha256:x.sha256};idMemo.set(s,r);return r;}
  function byteMatch(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&(!b.git_blob||a.git_blob===b.git_blob)&&(!b.computed_git_blob||a.git_blob===b.computed_git_blob);}
  const C=pool[I.controller_ref],S=JSON.parse(pool[I.scope_ref]),B=JSON.parse(pool[I.binding_ref]);
  ck("controller selected exact source",I.controller_ref==="b2144948e8a16ce4a37393a21ea4fc3558b8e50b");
  ck("scope and inactive template exact identities",I.scope_ref==="e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f"&&I.binding_ref==="82fb9dea81f8ead8b823f0cd92408b496b67205a");
  for(const [sha,body] of Object.entries(pool))ck("full source-pool identity "+sha,id(body).git_blob===sha);
  ck("complete whole-pair count",J.file_count===46&&J.files.length===46);
  ck("unchanged copies and new creations",J.unchanged_exact_copies===38&&J.new_file_creations===7);
  let stages=0,positions=0,unchanged=0,created=0;
  const seenPaths=new Set();
  for(const f of J.files){
    ck("unique publication file "+f.filename,!seenPaths.has(f.filename));seenPaths.add(f.filename);
    ck("full after bytes "+f.filename,byteMatch(id(pool[f.after_ref]),f.after));
    let cur=f.before_ref===null?"":pool[f.before_ref],start=cur;
    if(f.before_ref===f.after_ref)unchanged++;
    if(f.before_ref===null)created++;
    for(let k=0;k<f.stages.length;k++){
      const st=f.stages[k];stages++;
      ck("stage before full bytes "+f.filename+"/"+k,st.before_ref===null?cur==="":cur===pool[st.before_ref]);
      if(st.kind==="whole_creation"){ck("empty whole creation "+f.filename,st.before_ref===null&&cur==="");cur=pool[st.after_ref];}
      else {
        positions++;
        ck("positioned old span "+f.filename+"/"+k,cur.slice(st.offset_utf16,st.offset_utf16+st.old.length)===st.old);
        cur=cur.slice(0,st.offset_utf16)+st.new+cur.slice(st.offset_utf16+st.old.length);
      }
      ck("stage after full bytes "+f.filename+"/"+k,cur===pool[st.after_ref]);
    }
    ck("full forward "+f.filename,cur===pool[f.after_ref]);
    for(let k=f.stages.length-1;k>=0;k--){
      const st=f.stages[k];
      if(st.kind==="whole_creation")cur="";
      else {ck("positioned inverse new span "+f.filename+"/"+k,cur.slice(st.offset_utf16,st.offset_utf16+st.new.length)===st.new);cur=cur.slice(0,st.offset_utf16)+st.old+cur.slice(st.offset_utf16+st.new.length);}
      ck("inverse full stage "+f.filename+"/"+k,st.before_ref===null?cur==="":cur===pool[st.before_ref]);
    }
    ck("whole inverse "+f.filename,cur===start);
  }
  ck("actual positioned-stage totals",stages===20&&positions===13&&stages===J.stage_count&&positions===J.literal_position_count,{stages,positions,unchanged,created});
  ck("actual classification totals",unchanged===38&&created===7);
  const files=Object.fromEntries(I.input_files.map(f=>[f.path,f]));
  ck("complete exact local text inputs",I.input_files.length===42&&Object.keys(files).length===42);
  for(const f of I.input_files)ck("input source identity "+f.path,byteMatch(id(pool[f.body_ref]),f));
  const nodes=Object.fromEntries(S.source_nodes.map(n=>[n.module,n]));
  ck("25 source nodes exactly",Object.keys(nodes).length===25&&S.source_nodes.length===25);
  const edges=[];const order=Object.fromEntries(S.topological_order.map((n,k)=>[n,k]));
  ck("complete declared topological set",sets(Object.keys(nodes),S.topological_order)&&S.topological_order.length===25);
  for(const n of S.source_nodes){
    const body=pool[n.git_blob];
    ck("source canonical physical path "+n.module,n.canonical_path==="lean/"+n.module.replaceAll(".","/")+".lean"&&n.context_path===n.module.replaceAll(".","/")+".lean"&&n.input_path==="sources/"+n.context_path);
    ck("literal source bytes "+n.module,byteMatch(id(body),n)&&files[n.input_path]?.body_ref===n.git_blob);
    const imports=[...L.maskComments(body).matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    ck("all actual imports "+n.module,same(imports,n.imports));
    for(const d of imports){if(d==="Std")continue;edges.push([n.module,d]);ck("closed earlier dependency "+n.module+" -> "+d,!!nodes[d]&&order[d]<order[n.module]);}
    ck("no fabricated proof commands "+n.module,!/\b(?:sorry|admit|unsafe|axiom)\b/.test(L.maskComments(body).replace(/#print axioms/g,"")));
  }
  ck("37 project-source edges",edges.length===37);
  const accepted=S.accepted_dependencies.map(n=>n.module),infra=S.infrastructure.map(n=>n.module),fresh=S.targets.map(n=>n.module);
  ck("15/4/6 disjoint source partition",accepted.length===15&&infra.length===4&&fresh.length===6&&new Set([...accepted,...infra,...fresh]).size===25&&sets([...accepted,...infra,...fresh],Object.keys(nodes)));
  ck("explicit P196Research82 paths without Lake mutation",same(S.module_identity.outside_lake_glob,["P196Research82.Source35OriginalRowIdentification","P196Research82.Source35RetainedDonorFifth"])&&same(S.module_identity.lake_globs,["P196.+"])&&S.module_identity.lakefile_changed===false&&C.includes('"--root=" + str(self.context)'));
  ck("selected f2aad only",nodes["P196Research82.Source35OriginalRowIdentification"].git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&!S.source_nodes.some(n=>n.git_blob.startsWith("babc3348")));
  ck("selected e725 comment-only supplier",nodes["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture"].git_blob==="e725e8b9a0f19376ba57db2c086706f04b4d803c"&&I.source_union_assessment.documentation_overlay!==null);
  const counts={new_modules:0,new_endpoints:0,new_arguments:0,infra_endpoints:0,infra_arguments:0};
  const endpointRows=[];
  for(const row of S.targets){
    counts.new_modules++;const src=pool[row.git_blob],audit=pool[row.audit.git_blob];
    ck("target audit member "+row.module,files[row.audit_input]?.body_ref===row.audit.git_blob&&byteMatch(id(audit),row.audit));
    ck("target literal paths "+row.module,row.context_source===row.module.replaceAll(".","/")+".lean"&&row.context_object===row.module.replaceAll(".","/")+".olean"&&files[row.source_input]?.body_ref===row.git_blob);
    ck("target endpoints and source prints "+row.module,same(row.endpoints,row.full_statements.map(x=>x.endpoint))&&sets(row.source_axiom_endpoints,row.endpoints));
    const execAudit=audit+(row.audit_print_suffix||"");
    ck("exact imported execution identity "+row.module,byteMatch(id(execAudit),row.audit_execution||row.audit));
    const printNames=[...L.maskComments(execAudit).matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1].trim());
    ck("all imported endpoint axiom prints "+row.module,printNames.length===row.endpoints.length&&row.endpoints.every(e=>printNames.includes(e)||printNames.includes(e.slice(e.lastIndexOf(".")+1))));
    for(const ep of row.full_statements){
      counts.new_endpoints++;counts.new_arguments+=ep.explicit_arguments;endpointRows.push({module:row.module,endpoint:ep.endpoint,arguments:ep.explicit_arguments,full_header:ep.full_header,result:ep.result,audit_kind:ep.audit_kind});
      ck("literal full source header "+ep.endpoint,src.includes(ep.full_header+" := by")||src.includes(ep.full_header+":= by"));
      ck("full explicit source binders "+ep.endpoint,same(L.binders(ep.full_header),ep.arguments)&&ep.arguments.length===ep.explicit_arguments);
      ck("literal full imported header "+ep.endpoint,audit.includes(ep.audit_header.replace(/^theorem __audit[0-9]+/,"example")+" := by")||audit.includes(ep.audit_header.replace(/^theorem __audit[0-9]+/,"example")+":= by"));
      ck("full imported application "+ep.endpoint,L.normalized(audit).includes(L.normalized(ep.audit_application)));
      ck("full imported argument list "+ep.endpoint,ep.arguments.every(a=>new RegExp("\\b"+a.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b").test(ep.audit_application)));
      ck("audit matched supplied whole file "+ep.endpoint,ep.audit_git_blob===row.audit.git_blob);
      ck("no native or erased audited statement "+ep.endpoint,!/\b(?:native_decide|sorry|admit)\b/.test(L.maskComments(audit)));
    }
  }
  ck("all eight full caller arities",same(endpointRows.map(e=>e.arguments),[7,17,17,14,9,10,18,18]));
  ck("six/eight/110 full statement scope",counts.new_modules===6&&counts.new_endpoints===8&&counts.new_arguments===110);
  ck("guarded u17c condition preserved",S.targets.slice(-2).every(r=>r.full_statements.every(e=>e.full_header.includes("u17c = 0 →")&&!e.arguments.some(a=>a.type==="u17c = 0"))));
  const gen=new Function(pool[I.infrastructure_audit_generator.git_blob]+";return generateInfrastructureAudits;")();
  const regenerated=gen(Object.fromEntries(S.source_nodes.map(n=>[n.module,pool[n.git_blob]])),pool[I.parser.git_blob],infra);
  for(let k=0;k<S.infrastructure.length;k++){
    const r=S.infrastructure[k],g=regenerated[k],source=pool[r.source.git_blob],audit=pool[r.audit.git_blob];
    ck("infra source unchanged "+r.module,r.source.git_blob===nodes[r.module].git_blob&&byteMatch(id(source),r.source));
    ck("infra whole generated audit "+r.module,g.audit===audit&&files[r.audit_input]?.body_ref===r.audit.git_blob);
    ck("infra declarations exact "+r.module,same(g.declarations,r.full_statements));
    ck("infra zero new mathematical credit "+r.module,r.new_mathematical_endpoint_credit===0&&r.canonical_replay_key===null);
    counts.infra_endpoints+=g.declarations.length;counts.infra_arguments+=g.declarations.reduce((a,x)=>a+x.arguments.length,0);
    for(const d of g.declarations){
      ck("infra literal whole source header "+d.endpoint,source.slice(d.source_offset_utf16,d.source_offset_utf16+d.full_header.length)===d.full_header);
      ck("infra qualified direct application "+d.endpoint,audit.includes("exact @"+d.endpoint+(d.arguments.length?" "+d.arguments.map(a=>a.name).join(" "):"")+"\n"));
      ck("infra full header retained "+d.endpoint,audit.includes(d.full_header.replace(/^theorem\s+[A-Za-z0-9_'.]+/,"example")+" := by"));
    }
    ck("infra source print list supported "+r.module,r.source_axiom_endpoints.every(x=>g.declarations.some(d=>d.endpoint===x)));
  }
  ck("39 established full interfaces /199 arguments",counts.infra_endpoints===39&&counts.infra_arguments===199);
  ck("all four expected historical object identities remain distinct from generated output",S.infrastructure.every(r=>r.historical.expected_object.bytes>0&&/^[a-f0-9]{64}$/.test(r.historical.expected_object.sha256))&&C.includes('"historical_expected_object": row["historical"]["expected_object"]')&&C.includes('"object_reuses_historical_bytes":'));

  ck("only missing full18 print added to supplied audit",S.targets.filter(r=>r.audit_print_suffix).length===1&&S.targets.at(-1).audit_print_suffix==="\n#print axioms "+S.targets.at(-1).endpoints[0]+"\n"&&J.derived_execution_files===1);
  ck("controller verifies derived audit identity before installation",C.includes('body += row.get("audit_print_suffix", "").encode("utf-8")')&&C.includes('require_identity(byte_identity(body), row.get("audit_execution", row["audit"]),'));
  const p=S.current291,raws={};
  for(const r of S.exact_input_texts){ck("exact raw authority route "+r.path,files[r.path]?.body_ref===r.git_blob&&byteMatch(id(pool[r.git_blob]),r));raws[r.path]=pool[r.git_blob];}
  const A=U.parseLosslessJSON(raws[p.acceptance_path]).value,CR=U.parseLosslessJSON(raws[p.canonical_path]).value,F=U.parseLosslessJSON(raws[p.imported_path]).value,T=U.parseLosslessJSON(raws[p.intake_path]).value;
  ck("actual291 source/base exact",A.source_commit===p.source_commit&&A.base_commit===p.base_commit&&p.source_commit==="3ef089d396eb3db62863e4e802ed070b3c17af2c");
  ck("actual291 whole native status",A.status==="TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED"&&CR.status==="passed"&&F.status==="ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED");
  for(const phase of ["rules","build","kernel_replay","axioms"])ck("actual291 phase "+phase,CR.phases[phase].status==="passed");
  ck("actual291 admitted22/full24/382",A.first_same_object_replays===22&&A.full_imported_examples===24&&A.explicit_arguments===382&&A.synthetic_ledger_entries===0);
  const keys={...A.retained_accepted_keys,...A.accepted_module_keys};
  ck("all37 key map exactly",Object.keys(keys).length===37&&Object.keys(A.retained_accepted_keys).length===15&&Object.keys(A.accepted_module_keys).length===22&&Object.keys(A.accepted_module_keys).every(k=>!(k in A.retained_accepted_keys))&&sets(Object.keys(keys),Object.keys(p.all_37_accepted_keys))&&Object.keys(keys).every(k=>keys[k]===p.all_37_accepted_keys[k]));
  ck("raw current ledger descriptor15176 and Foundation absence",A.current_ledger.bytes===15176&&byteMatch({git_blob:A.current_ledger.computed_git_blob,bytes:A.current_ledger.bytes,sha256:A.current_ledger.sha256},p.ledger)&&A.foundation_key_present_in_current_ledger===false&&p.foundation_key_must_remain_absent===true&&p.whole_raw_ledger_unchanged===true);
  ck("lossless historical ledger and259 epochs",U.equalLosslessValues(F.ledger_before,F.ledger_after)&&U.equalLosslessValues(F.all259_product_fingerprints_before,F.all259_product_fingerprints_after)&&U.equalLosslessValues(F.all259_product_fingerprints_after,A.all259_product_fingerprints));
  ck("no raw current ledger body invented",!(p.ledger.git_blob in pool)&&!(p.ledger.computed_git_blob in pool));
  for(const d of S.accepted_dependencies){
    const r=A.all259_product_fingerprints[d.original_member],n=nodes[d.module],old=T.protected_sources.files[n.canonical_path];
    ck("accepted dependency current source "+d.module,old.computed_git_blob===n.git_blob&&old.sha256===n.sha256);
    ck("accepted dependency object bytes "+d.module,r.bytes===d.object.bytes&&r.sha256===d.object.sha256&&/^[a-f0-9]{40}$/.test(d.object.git_blob));
    ck("accepted dependency full key "+d.module,d.accepted_key===keys[d.module]);
    ck("accepted dependency canonical route "+d.module,d.original_member==="lean/.lake/build/lib/lean/"+d.module.replaceAll(".","/")+".olean"&&d.object_input==="current291/"+d.original_member&&d.context_object===d.module.replaceAll(".","/")+".olean");
    ck("accepted dependency no fresh credit "+d.module,d.new_mathematical_credit===0);
  }
  const dependencyClosure=S.accepted_dependencies.every(d=>nodes[d.module].imports.every(m=>m==="Std"||accepted.includes(m)));
  ck("15 retained objects dependency-closed",dependencyClosure);
  const availability=new Set(accepted);
  for(const r of S.infrastructure){ck("infra direct imports available before regeneration "+r.module,r.source.imports.every(x=>x==="Std"||availability.has(x)));availability.add(r.module);}
  for(const r of S.targets){ck("fresh direct imports available before compilation "+r.module,r.imports.every(x=>x==="Std"||availability.has(x)));availability.add(r.module);}
  ck("complete final25 object graph",availability.size===25);
  const rt=S.runtime,origin=JSON.parse(pool[I.r95_runtime_origin.git_blob]),provider=pool[I.r95_provider.git_blob];
  ck("runtime exact known toolchain/checker identity",rt.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&rt.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&rt.regular_file_count===4672);
  ck("runtime immutable source descriptor",id(pool[I.r95_runtime_origin.git_blob]).git_blob==="972c878632bfa1c254125b0b30098a9bd23f99af"&&JSON.stringify(origin).includes(rt.manifest_sha256));
  ck("runtime Lean and checker exact hashes",rt.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&rt.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  for(const key of ["checker_commit","p196_compilations","p196_replays","files"])ck("historical provider runtime manifest key "+key,provider.includes('manifest["'+key+'"]')&&C.includes('mf["'+key+'"]'));
  for(const key of ["path","type","bytes","sha256","target"])ck("historical provider runtime member key "+key,provider.includes('item["'+key+'"]'));
  ck("no invented literal runtime manifest availability",I.qualification.includes("manifest is not held")&&I.author_boundary.native_execution===false);
  const closedInputs=[...I.input_files.map(f=>f.path),...S.accepted_dependencies.map(d=>d.object_input),p.ledger_input];
  ck("exact58 required default local files",closedInputs.length===58&&new Set(closedInputs).size===58);
  for(const path of closedInputs)ck("safe required local route "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===""||x==="."||x===".."));
  ck("default historical missing object bytes not required",B.supplier_mode==="REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES"&&C.includes('if self.mode == "REUSE_ALL_FOUR_EXACT_HISTORICAL_OBJECTS":'));
  ck("root binding inactive",B.state==="UNBOUND_INACTIVE"&&["source_commit","base_commit","run_id","job_id","attempt","input_root","runtime_root","input_origin","whole_current_carrier_custody","root_input_review","historical_compatibility_record"].every(k=>B[k]===null));
  ck("scope future authorities NULL",Object.values(S.current).every(x=>x===null));
  ck("binding rejects missing active state",C.includes('b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"'));
  ck("exact current repository and run attempt guards",C.includes('os.environ.get("GITHUB_REPOSITORY") == REPOSITORY')&&C.includes('REPOSITORY = "taco-jpg/p196-algorithm"')&&C.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
  ck("forbid original291 reacquisition",p.forbidden_new_intake_artifact_id===17933437945&&C.includes('origin.get("artifact_id") != scope["current291"]["forbidden_new_intake_artifact_id"]'));
  ck("input/output root separation both directions",["not self.inputs.is_relative_to(self.work)","not self.runtime.is_relative_to(self.work)","not self.work.is_relative_to(self.inputs)","not self.work.is_relative_to(self.runtime)"].every(s=>C.includes(s)));
  ck("whole child carrier identity and retention guarded",C.includes('self.carrier_record = file_record(self.carrier_path, custody["bytes"])')&&C.includes('require_identity(self.carrier_record, custody, "whole authorized child carrier")')&&C.includes('require(file_record(self.carrier_path, old["bytes"]) == old, "Whole carrier changed")'));
  ck("component no downloader/provider/ref machinery",!/^(?:import|from)\s+(?:requests|urllib|http|socket|git)\b/m.test(C)&&!C.includes("urlopen(")&&!C.includes("curl ")&&!C.includes("git fetch")&&!C.includes("git push"));
  ck("complete genuine ledger retained without writes",C.includes('ledger_raw = read_pinned(self.inputs, p["ledger_input"], p["ledger"]')&&C.includes('write_new(self.evidence / "original-inputs" / safe_relative(p["ledger_input"]), ledger_raw)')&&!C.includes('ledger.update(')&&!C.includes('ledger[module] ='));
  ck("no Lake tools or synthetic traces",!/\bsubprocess\.[^(]+\([^)]*lake/.test(C)&&C.includes('or "kernel-replay-ok" in x')&&C.includes('"trace_synthesized": False')&&S.canonical_verifier_invoked===false&&S.ledger_written===false);
  const lim=S.limits;
  ck("unchanged resource boundaries",lim.overall_wall_seconds===1800&&lim.overall_cpu_seconds===1800&&lim.virtual_memory_bytes===8589934592&&lim.threads===1&&lim.one_cpu===true&&lim.default_stack_unchanged===true&&lim.per_audit_wall_seconds===60&&lim.compiler_version_wall_seconds===30);
  ck("bounded raw stream and output files",lim.per_stream_bytes===16777216&&lim.per_output_file_bytes===536870912&&lim.small_input_bytes===8388608&&lim.cleanup_wall_seconds===3);
  ck("actual child resource limits",["resource.RLIMIT_AS","resource.RLIMIT_CPU","resource.RLIMIT_CORE","resource.RLIMIT_FSIZE","os.sched_setaffinity(0, {self.cpu})"].every(s=>C.includes(s))&&!/setrlimit\(resource.RLIMIT_STACK/.test(C));
  ck("one compiler thread",C.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]')&&C.includes('"LEAN_NUM_THREADS": "1"')&&C.includes('"KERNEL_REPLAY_JOBS": "1"'));
  ck("strict compiler stdout record",C.includes('self.process("compiler-" + phase')&&C.includes('stdout.decode("utf-8", errors="strict").strip() == self.scope["runtime"]["expected_version"]')&&C.includes('"stderr_used_for_version": False'));
  ck("pre-spawn command/raw records",C.indexOf('write_json(stage / "started.json", start)')<C.indexOf("proc = subprocess.Popen")&&C.includes('"raw_stdout": "stdout.bin", "raw_stderr": "stderr.bin"'));
  ck("owned process session",C.includes("start_new_session=True")&&C.includes("os.killpg(proc.pid, signal.SIGKILL)"));
  ck("signals blocked until owned PID exists",C.includes("signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})")&&C.includes("signal.pthread_sigmask(signal.SIG_SETMASK, inherited_mask)")&&C.includes("preexec_fn=lambda: self.child_limits(cpu, inherited_mask)"));
  ck("child signal mask restored",C.includes("def child_limits(self, cpu_seconds, inherited_signal_mask):\n        signal.pthread_sigmask(signal.SIG_SETMASK, inherited_signal_mask)"));
  ck("cleanup unconditional on leader status",C.includes("# Cleanup is unconditional even if the process leader has already exited.\n                    for sig in previous:\n                        signal.signal(sig, signal.SIG_IGN)\n                    kill_group()"));
  ck("residual process group blocks pass",C.includes("if proc.poll() is not None and group_alive():\n                        residual_group = True")&&C.includes("and not residual_group"));
  ck("group cleanup before final log hashing",C.indexOf('while group_alive() and time.monotonic() < deadline:')<C.indexOf("stdout_record = file_record")&&C.includes('cleanup_error = "Owned process group survived cleanup"'));
  ck("failed/partial raw stream receipt",C.includes('"timed_out": timed, "interrupted_signal": interrupted')&&C.includes('"raw_streams_complete": complete')&&C.includes('"last_started_stage": self.current_stage'));
  ck("strict warnings and axiom allowlist",C.includes('require(passed, "Native process failed; exact raw/partial streams are retained: " + name)')&&C.includes('require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")'));
  ck("same object checked before and after stages",C.includes("before = self.context_snapshot()")&&C.includes('require(after == before, "Official replay changed its object or imports")')&&C.includes('require(after == before, "Imported audit changed objects or source bytes")'));
  ck("compile cannot overwrite object",C.includes('require(module not in self.objects, "Refusing to compile an existing object")'));
  ck("only six new official replays",C.includes('require(classification == "NEW_SOURCE" and module in self.objects')&&C.includes('self.stage(number, "replay", row, "NEW_SOURCE")')&&!C.includes('"replay", row, "INFRASTRUCTURE"'));
  ck("full source and imported axiom observations equal",C.includes('require(imported_axioms == source_axioms, "Source and full imported axiom observations differ")'));
  ck("final full integrity before acceptance budget",C.includes('self.protected_unchanged(full=True)\n        final_context = self.context_snapshot()')&&C.includes('self.remaining()\n        self.status = "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_ACCEPTED"'));
  ck("final exact26 or22 stage count",C.includes('len(self.stage_records) == (26 if self.mode == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES" else 22)')&&S.counts.total_fallback_native_stages===26&&S.counts.compiler_observations===2);
  ck("no historical ledger or proof acceptance inflation",C.includes('"infrastructure_mathematical_endpoint_credit": 0')&&C.includes('"retained_accepted_object_recompilations": 0')&&C.includes('"retained_accepted_object_replays": 0')&&C.includes('"historical_input_keys_unioned_into_ledger": False'));
  function resolve(value,path){for(const key of path){if(!value||typeof value!=="object"||!(key in value))return false;value=value[key];}return true;}
  function keyPaths(text,alias){const re=new RegExp("\\b"+alias+"((?:\\[\"[A-Za-z0-9_]+\"\\])+)", "g");return [...text.matchAll(re)].map(m=>[...m[1].matchAll(/"([^"]+)"/g)].map(k=>k[1]));}
  for(const [alias,value] of [["scope",S],["binding",B],["p",p],["rt",rt]]){
    const seen=new Set();
    for(const path of keyPaths(C,alias)){const k=path.join(".");if(seen.has(k))continue;seen.add(k);ck("literal complete "+alias+" field path "+k,resolve(value,path));}
  }
  const rawFn=C.slice(C.indexOf("def validate_current291"),C.indexOf("def runtime_inventory"));
  for(const [alias,value] of [["a",A],["c",CR],["f",F],["intake",T]]){
    const seen=new Set();for(const path of keyPaths(rawFn,alias)){const k=path.join(".");if(seen.has(k))continue;seen.add(k);ck("actual raw291 literal "+alias+" path "+k,resolve(value,path));}
  }
  ck("source-only qualified result",I.author_boundary.native_execution===false&&I.author_boundary.python_or_AST_execution===false&&I.author_boundary.provider_or_original_acquisition===false&&I.author_boundary.ref_or_activation===false);
  return {schema:"p196-original18-standalone-source-author-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAILED_SOURCE_CHECKS",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,controller:id(C),scope:id(pool[I.scope_ref]),binding:id(pool[I.binding_ref]),counts:{...counts,source_nodes:25,source_edges:edges.length,required_default_inputs:closedInputs.length,whole_pairs:J.file_count,stages,positions},endpoint_inventory:endpointRows,source_only:true,native_execution:false,python_or_AST_execution:false,checks};
}
