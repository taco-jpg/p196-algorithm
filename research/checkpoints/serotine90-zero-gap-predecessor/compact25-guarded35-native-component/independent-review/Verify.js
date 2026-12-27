function verifyGuarded35Independent(input,U) {
  const checks=[];
  const require=(v,m)=>{if(!v)throw Error("guarded35 peer: "+m);};
  const equal=(a,b)=>U.equalLosslessValues(a,b);
  const check=(name,condition)=>{require(condition,name);checks.push({name,status:"PASS"});};
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  function wrapper(w,git,label){require(w&&typeof w.body==="string","missing "+label);const id=identity(w.body);check(label+" exact whole body",equal(id,pin(w.record))&&id.computed_git_blob===git);return JSON.parse(w.body);}
  const a=wrapper(input.author_input,"b4e6220b864f90029d72859e1ef347df98c170c7","saved author input");
  const idx=wrapper(input.author_index,"58b4460d1aa42347658b33610d4e8428986097f8","final author index");
  const contract=wrapper(input.contract,"8c943d83777a0b707660b54d0616a2b89771db3e","contract");
  const ar=wrapper(input.author_review,"23024ad0b84f1f85d1495a2e7be8725a89a3832b","author review");
  const ac=wrapper(input.author_checks,"263cfa31aad127e80390c96efd133daa72428a8a","saved99 result");
  check("author executable identity",identity(input.author_verifier.body).computed_git_blob==="f18760c4c500980d021c2499bdd5317c04cfe000"&&equal(identity(input.author_verifier.body),pin(input.author_verifier.record)));
  check("cached author99 exact single reproduction",input.author_reproduction.status==="EXACT_ONCE"&&input.author_reproduction.checks===99&&equal(input.author_reproduction.result_record,pin(input.author_checks.record))&&ac.checks_passed===99&&ac.checks_failed===0);
  check("no author or previous suite invoked by peer verifier",input.actions.author99_runs_during_preparation===1&&input.actions.old_proof_suites===0&&input.actions.old_component_suites===0&&input.actions.native===0&&input.actions.provider===0&&input.actions.ref===0);
  check("baseline authorship disclosed",input.authorship.baseline_author==="/root/zero_gap_review"&&input.authorship.current_delta_author==="/root/current_gaps"&&input.authorship.independent_of_current_delta===true);
  check("byte utility authenticated",identity(a.utility.raw).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"&&equal(identity(a.utility.raw),pin(a.utility.identity)));
  const inv=a.inverse,pool=new Map(),files=new Map();
  check("complete inverse identity",identity(JSON.stringify(inv,null,2)+"\n").computed_git_blob==="b45b01ad116a5240ba2dcba04ea7d05d247d7bb3");
  for(const p of inv.pool){check("source pool "+p.id,!pool.has(p.id)&&equal(identity(p.body),pin(p.identity)));pool.set(p.id,p);}
  const body=r=>{const p=pool.get(r.body_ref);require(p&&equal(pin(p.identity),pin(r.identity)),"unresolved complete body");return p.body;};
  function patch(raw,s,reverse){
    const before=reverse?s.after_identity:s.before_identity,after=reverse?s.before_identity:s.after_identity;
    require(equal(identity(raw),pin(before)),"stage input identity");
    let result;
    if(s.kind==="text_span"){
      const old=reverse?s.after:s.before,fresh=reverse?s.before:s.after;
      require(Number.isSafeInteger(s.offset)&&s.offset>=0&&raw.slice(s.offset,s.offset+old.length)===old,"positioned text source");
      result=raw.slice(0,s.offset)+fresh+raw.slice(s.offset+old.length);
    }else{
      require(s.kind==="json_field"&&s.pointer.startsWith("/"),"known JSON stage");
      const doc=JSON.parse(raw),parts=s.pointer.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
      let at=doc;for(const k of parts.slice(0,-1)){require(at&&Object.prototype.hasOwnProperty.call(at,k),"JSON parent path");at=at[k];}
      const k=parts.at(-1),oldPresent=reverse?s.after_present:s.before_present,newPresent=reverse?s.before_present:s.after_present;
      require(Object.prototype.hasOwnProperty.call(at,k)===oldPresent,"JSON field presence");
      if(oldPresent)require(equal(at[k],reverse?s.after:s.before),"JSON field original value");
      if(newPresent)at[k]=reverse?s.before:s.after;else delete at[k];
      result=JSON.stringify(doc,null,2)+"\n";
    }
    require(equal(identity(result),pin(after)),"stage output identity");
    return result;
  }
  let stageCount=0;
  for(const f of inv.files){
    require(!files.has(f.path),"duplicate destination");
    const before=body(f.before),after=body(f.after);
    let forward=before,reverse=after;
    for(const s of f.stages){forward=patch(forward,s,false);stageCount++;}
    for(const s of [...f.stages].reverse())reverse=patch(reverse,s,true);
    check("full forward and inverse "+f.path.split("/").pop(),forward===after&&reverse===before);
    files.set(f.path,{...f,beforeBody:before,afterBody:after});
  }
  check("ten files twenty exact stages",files.size===10&&stageCount===20&&inv.pair_count===10&&inv.stage_count===20&&inv.position_count===20);
  const file=short=>{const f=files.get(idx.directory+"/"+short);require(f,"exact runtime path "+short);return f;};
  const cf=file("fresh2.py"),sf=file("scope.json"),bf=file("run-binding.inactive.json");
  const code=cf.afterBody,oldCode=cf.beforeBody,s=JSON.parse(sf.afterBody),old=JSON.parse(sf.beforeBody),b=JSON.parse(bf.afterBody),oldB=JSON.parse(bf.beforeBody);
  check("exact selected runtime pins",identity(code).computed_git_blob==="936a1ce48fe5bc2abc098cdfaf214c7c12cbe5be"&&identity(sf.afterBody).computed_git_blob==="0aae9631a97af8a1fb6cc6901bb700467e323ddb"&&identity(bf.afterBody).computed_git_blob==="124036f4c936487e5b6ddef0156f09983c023001");
  check("exact executed baseline",identity(oldCode).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2"&&identity(sf.beforeBody).computed_git_blob==="889d096e4c244ab96239003edff580196c223449"&&identity(bf.beforeBody).computed_git_blob==="805dd75bd48ac58ed7d474d9cee80fbf94b71a3d");
  check("only six bounded controller spans",equal(cf.stages.map(x=>x.label),["scope_pin","full19_full8_full8_and_source_query_contract","guarded35_scope_counts","compile_query_subset_full_audit_authority","success_status","acceptance_endpoint_and_argument_counts"]));
  check("scope exact eight edits",equal(sf.stages.map(x=>x.pointer),["/status","/counts/new_full_endpoints","/counts/explicit_arguments","/targets","/dependency_closure","/fixed_input_files","/qualification","/guarded35_contract"]));
  check("inactive binding exact two pin edits",equal(bf.stages.map(x=>x.pointer),["/controller_record","/scope_record"]));
  const classSlice=(t,name,next)=>t.slice(t.indexOf("class "+name+":"),t.indexOf("class "+next));
  check("whole CompactInput untouched",classSlice(code,"CompactInput","FreshTwo")===classSlice(oldCode,"CompactInput","FreshTwo"));
  function functions(t){
    const lines=t.split("\n"),result={};let cls="";
    for(let i=0;i<lines.length;i++){
      if(/^class /.test(lines[i]))cls=/^class (\w+)/.exec(lines[i])[1];
      const m=/^( *)def (\w+)\(/.exec(lines[i]);if(!m)continue;
      const level=m[1].length,name=level?cls+"."+m[2]:m[2];let end=i+1;
      while(end<lines.length){const x=lines[end];if(x.trim()&&x.length-x.trimStart().length<=level)break;end++;}
      result[name]=lines.slice(i,end).join("\n").trimEnd();
    }return result;
  }
  const oldFns=functions(oldCode),newFns=functions(code);
  check("function names retained",equal(Object.keys(oldFns).sort(),Object.keys(newFns).sort()));
  const changed=Object.keys(oldFns).filter(k=>oldFns[k]!==newFns[k]);
  check("only load_spec and run function bodies changed",equal(changed.sort(),["FreshTwo.run","load_spec"]));
  for(const name of ["check_binding","FreshTwo.validate_parent_receipt","FreshTwo.prepare","FreshTwo.observed_compiler","FreshTwo.close_receipt","main"])
    check("literal inherited boundary "+name,oldFns[name]===newFns[name]&&typeof oldFns[name]==="string");
  check("existing checked_pin alias retained",code.includes("checked_pin = valid_pin"));
  const unchangedKeys=Object.keys(old).filter(k=>!["status","counts","targets","dependency_closure","fixed_input_files","qualification"].includes(k));
  check("all other top-level authority fields literal",unchangedKeys.every(k=>equal(old[k],s[k])));
  check("scope adds only guarded35 contract",equal(Object.keys(s).filter(k=>!Object.prototype.hasOwnProperty.call(old,k)),["guarded35_contract"]));
  check("counter delta exactly3 endpoints35 args",Object.keys(old.counts).every(k=>equal(s.counts[k],k==="new_full_endpoints"?3:k==="explicit_arguments"?35:old.counts[k])));
  check("exact2/3/35/6",s.counts.fresh_modules===2&&s.counts.new_full_endpoints===3&&s.counts.explicit_arguments===35&&s.counts.native_stages===6);
  check("parent25/60 initial64 final27/66",Object.keys(s.parent_context).length===60&&Object.keys(s.parent_context).filter(p=>p.endsWith(".olean")).length===25&&s.counts.initial_context_files===64&&s.counts.final_context_objects===27&&s.counts.final_context_files===66);
  check("two compile/replay/audit triples only",s.counts.source_compiles===2&&s.counts.same_object_replays===2&&s.counts.full_audit_files===2&&s.infrastructure.length===0);
  check("accepted dependency and ledger increments remain zero",s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0&&s.counts.infrastructure_compiles===0&&s.counts.canonical_ledger_entries_added===0&&s.accepted_prefix_native_runs===0);
  check("Foundation-only exact source/object dependency",s.dependency_closure.length===1&&s.dependency_closure[0].source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&s.dependency_closure[0].object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&s.dependency_closure[0].object.bytes===13922984);
  function binderNames(header,short){
    const t=header.slice(("theorem "+short).length),names=[];let i=0;
    while(i<t.length){
      while(/\s/.test(t[i]||"")&&i<t.length)i++;
      if(t[i]===":")break;
      require(t[i]==="(","explicit binder form");let d=1,j=i+1;
      for(;j<t.length&&d;j++){if(t[j]==="(")d++;else if(t[j]===")")d--;}
      require(d===0,"complete binder");
      const inside=t.slice(i+1,j-1),colon=inside.indexOf(":");require(colon>0,"typed explicit binder");
      names.push(...inside.slice(0,colon).trim().split(/\s+/));i=j;
    }return names;
  }
  const expectedSources=["1cc7d4759a49c18c400ad5b9deb98e1bc72a5990","cef1a9a9cf6960ee54e21b123230095cb0172397"];
  const expectedAudits=["ec071cf8f53167a96ff441360b94c6be3bebfeb2","726b1e45ecf74a3c318567907eb3b0eeeac8bd7e"];
  let args=0,endpoints=[];
  for(const [i,row] of s.targets.entries()){
    const source=file(row.source.path),audit=file(row.audit.path),src=source.afterBody,aud=audit.afterBody;
    check("immutable source and audit "+i,identity(src).computed_git_blob===expectedSources[i]&&identity(aud).computed_git_blob===expectedAudits[i]&&equal(pin(source.copied_from),identity(src))&&equal(pin(audit.copied_from),identity(aud)));
    check("literal new-path creations "+i,source.beforeBody===""&&audit.beforeBody===""&&source.stages.length===1&&audit.stages.length===1);
    check("scope source/audit identity joins "+i,equal(pin(row.source),identity(src))&&equal(pin(row.audit),identity(aud))&&equal(pin(row),identity(src)));
    check("actual import path and theorem namespace "+i,equal([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"])&&src.includes("namespace "+row.module)&&aud.includes("import "+row.module));
    check("physical source/object path joins "+i,row.context_source===row.module.replace(/\./g,"/")+".lean"&&row.context_object===row.module.replace(/\./g,"/")+".olean"&&!Object.prototype.hasOwnProperty.call(s.parent_context,row.context_source)&&!Object.prototype.hasOwnProperty.call(s.parent_context,row.context_object)&&!s.parent_contract.modules.includes(row.module));
    check("source has no printed axiom query "+i,row.source_axiom_endpoints.length===0&&!/^#print axioms\b/m.test(src));
    check("every full audit query is mandatory "+i,equal([...aud.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.endpoints)&&equal(row.endpoints,row.full_statements.map(x=>x.endpoint)));
    check("literal source/audit finite options "+i,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>src.includes(x)&&aud.includes(x)));
    for(const [j,t] of row.full_statements.entries()){
      const short=t.endpoint.split(".").at(-1);
      check("whole public/full type "+i+"."+j,src.split(t.public_header+" := by").length===2&&aud.split(t.full_header+t.header_delimiter).length===2&&t.full_header==="example"+t.public_header.slice(("theorem "+short).length)+" ");
      check("complete caller arguments "+i+"."+j,equal(binderNames(t.public_header,short),t.argument_names)&&t.explicit_arguments===t.argument_names.length&&equal(t.full_call.trim().split(/\s+/),[t.endpoint,...t.argument_names])&&aud.split(t.full_call).length===2);
      check("full audit namespace/identity "+i+"."+j,t.endpoint.startsWith(row.module+".")&&t.audit_git_blob===row.audit.git_blob&&t.header_delimiter===":= by");
      args+=t.explicit_arguments;endpoints.push(t.endpoint);
    }
  }
  check("exact arities19/8/8 independently derived",equal(s.targets.map(r=>r.full_statements.map(t=>t.argument_names.length)),[[19],[8,8]])&&args===35&&endpoints.length===3);
  check("same G4=13 guard retained in source and full caller",s.targets[1].full_statements[0].public_header.includes("(hNext : nextColumns h W 4=13)")&&s.targets[1].full_statements[0].full_header.includes("(hNext : nextColumns h W 4=13)")&&s.targets[1].full_statements[0].argument_names.at(-1)==="hNext");
  check("four new fixed inputs match actual selection",equal(s.fixed_input_files,s.targets.flatMap(r=>[r.source,r.audit].map(p=>({path:p.path,record:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}})))));
  const helperExpected={"helpers/standalone_gate.py":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","helpers/export_stage_bytes.py":"690777b2d99c3ea6284581dbe5f4f1c423d58e91","helpers/exact_r95.py":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"};
  for(const h of s.helpers){const f=file(h.path);check("literal helper "+h.path,f.beforeBody===f.afterBody&&f.stages.length===0&&identity(f.afterBody).computed_git_blob===helperExpected[h.path]&&equal(identity(f.afterBody),pin(h.record)));}
  const engine=file("helpers/standalone_gate.py").afterBody;
  check("load_spec declares no source query and full endpoint set",newFns.load_spec.includes('r["source_axiom_endpoints"] == []')&&newFns.load_spec.includes('[s["endpoint"] for s in r["full_statements"]]'));
  check("compile parser remains exact empty-declared set",engine.includes('expected_prints = row["source_axiom_endpoints"]')&&engine.includes('require(set(values) == set(expected), "Incomplete or unexpected printed axioms")'));
  check("full audit parser covers all declared full endpoints",engine.includes('expected_prints = [s["endpoint"] for s in row["full_statements"]]')&&engine.includes('require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")'));
  check("same-object replay must complete before admission",newFns["FreshTwo.run"].includes('for kind in ("compile", "replay", "audit"):')&&newFns["FreshTwo.run"].indexOf('self.stage(number, kind, row, "NEW_SOURCE")')<newFns["FreshTwo.run"].indexOf('self.accepted[row["module"]] =')&&engine.includes('command = [str(self.checker), "-v", module]')&&engine.includes('require(after == before, "Official replay changed its object or imports")'));
  check("full endpoint set enforced before subset comparison",code.includes('require(set(observations["audit"]) == set(row["endpoints"])\n                    and observations["compile"] == {\n                        name: observations["audit"][name] for name in row["source_axiom_endpoints"]},'));
  check("empty compile map never supplies accepted axiom authority",code.includes('"observed_axioms": observations["audit"]')&&!code.includes('"observed_axioms": observations["compile"]')&&code.includes("no source axiom query, not an axiom-free theorem"));
  check("full-audit observation contract is explicit",s.guarded35_contract.source_print_mode==="NO_SOURCE_AXIOM_QUERY_FULL_IMPORTED_AUDITS_REQUIRED"&&s.guarded35_contract.empty_compile_observation_means==="NO_SOURCE_AXIOM_QUERY_NOT_AN_AXIOM_FREE_THEOREM"&&s.guarded35_contract.all_full_audit_endpoints_required&&s.guarded35_contract.same_object_kernel_replay_required_before_admission);
  check("warning-as-error and ordinary exact dependencies unchanged",engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]')&&engine.includes('require(module in self.objects, "Missing compiled direct import: " + module)')&&engine.includes('require(fresh is None or module in self.accepted, "Fresh dependency not fully accepted")'));
  check("strict R95 runtime and compiler stdout retained",equal(s.runtime,old.runtime)&&s.runtime.regular_file_count===4672&&s.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&engine.includes('stdout.decode("utf-8", errors="strict").strip() == self.scope["runtime"]["expected_version"]'));
  check("both compiler observations retained",newFns["FreshTwo.run"].includes('self.observed_compiler("before-native")')&&newFns["FreshTwo.run"].includes('self.observed_compiler("after-native")'));
  check("finite1800/1800/60/30/3 and8GiB one-thread limits literal",equal(s.limits,old.limits)&&s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.per_audit_wall_seconds===60&&s.limits.compiler_version_wall_seconds===30&&s.limits.cleanup_wall_seconds===3&&s.limits.virtual_memory_bytes===8589934592&&s.limits.threads===1&&s.limits.one_cpu===true&&s.limits.default_stack_unchanged===true);
  check("no new native budget override or unrelated cost debit",!Object.keys(newFns).includes("FreshTwo.remaining")&&s.guarded35_contract.prior_native_attempts_for_these_targets===0&&s.guarded35_contract.unrelated_N4_or329_debits_applied===false);
  check("final integrity and remaining budget before scoped status",newFns["FreshTwo.run"].indexOf("self.protected_unchanged(full=True)")<newFns["FreshTwo.run"].lastIndexOf("self.remaining()")&&newFns["FreshTwo.run"].lastIndexOf("self.remaining()")<newFns["FreshTwo.run"].indexOf('self.status = "TWO_NEW_MODULES_THREE_FULL_ENDPOINTS35_ACCEPTED"'));
  check("acceptance counters match actual3/35 scope",code.includes('"fresh_full_endpoint_count": 3')&&code.includes('"fresh_explicit_arguments": 35')&&code.includes('"fresh_full_imported_audits": 2')&&code.includes('len(self.stage_records) == 6'));
  check("full interfaces and audit observations retained in accepted rows",code.includes('"endpoints": row["endpoints"], "full_statements": row["full_statements"]')&&code.includes('"observed_axioms": observations["audit"], "canonical_replay_key": None'));
  check("complete prior object/context preservation remains",code.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&code.includes('all(final[p] == old for p, old in self.parent_snapshot.items())')&&engine.includes('require(after == before, "Imported audit changed objects or source bytes")'));
  check("no synthetic ledger/trace or accepted-prefix native",code.includes('"canonical_ledger_entries_added": 0')&&code.includes('"retained_prefix_recompilations": 0')&&code.includes('"retained_prefix_replays": 0')&&code.includes('"retained_prefix_audit_reruns": 0')&&code.includes('"trace_synthesized": False'));
  check("failure evidence remains inherited complete behavior",newFns["FreshTwo.close_receipt"]===oldFns["FreshTwo.close_receipt"]&&code.includes('"partial_object_presence_is_not_acceptance": True')&&code.includes('self.export("stage", name)'));
  check("all binding fields other than exact pins retained",Object.keys(oldB).every(k=>["controller_record","scope_record"].includes(k)||equal(oldB[k],b[k])));
  check("new pins propagate into actual binding",equal(pin(b.controller_record),identity(code))&&equal(pin(b.scope_record),identity(sf.afterBody)));
  check("future bindings remain inactive/null",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review"].every(k=>b[k]===null)&&b.state==="INACTIVE_SOURCE_ONLY_FUTURE_COMPACT25_UNBOUND"&&s.future_compact_authority===null&&s.future_current_execution===null&&Object.values(idx.future).every(v=>v===null));
  check("compact artifact authority still null",["artifact_id","archive_record","source_commit","base_commit","run_id","job_id","primary_binding_record","root_custody_review"].every(k=>b.compact_parent[k]===null));
  check("component main blocks before preparation without binding",newFns.main.indexOf("check_binding(binding, spec)")<newFns.main.indexOf("prepared = CompactInput(spec, binding)"));
  check("owner proof reviews reused without reproof",equal(input.reused_owner_proof_reviews,["d9a06aea159404a403a0f86dbb58bfcb6b73a6d4","7227d5e7b14077319dff4dfc6343e892f3929858"])&&a.accepted_proof_replays===0&&a.baseline_suite_reexecutions===0);
  const expectedStage=s.targets.flatMap((r,i)=>["compile","replay","audit"].map((k,j)=>({number:3*i+j+1,name:String(3*i+j+1).padStart(2,"0")+"-"+k,module:r.module,kind:k})));
  check("contract exact six stage order",contract.stage_order.length===6&&contract.stage_order.every((r,i)=>Object.keys(expectedStage[i]).every(k=>r[k]===expectedStage[i][k])&&r.observed_native_result===null));
  check("contract compile no-query not axiom-free",contract.axiom_observation.supplied_sources_contain_print_axioms===false&&equal(contract.axiom_observation.compile_expected_prints,[[],[]])&&contract.axiom_observation.admission_requires_all_three_full_types_and_axiom_queries&&contract.axiom_observation.admission_requires_same_object_kernel_replay);
  check("scope/index/header tables agree",equal(a.selected_headers_and_types,s.targets.map(t=>({module:t.module,full_statements:t.full_statements})))&&idx.scope.full_endpoints===3&&idx.scope.explicit_arguments===35&&idx.prior_attempts_for_these_targets===0&&idx.unrelated_N4_or329_budget_debits===0);
  check("all runtime input paths exact and complete",a.runtime_files.length===10&&a.runtime_files.every(r=>{const f=files.get(r.path);return f&&r.body_ref===f.after.body_ref&&equal(pin(r.identity),identity(f.afterBody));})&&equal(idx.read_paths,[...files.keys()].filter(p=>!p.endsWith("/run-binding.inactive.json"))));
  const metadata=new Map([
    ["CompleteInverse.json",identity(JSON.stringify(inv,null,2)+"\n")],
    ["CompleteInput.json",pin(input.author_input.record)],["VerifyGuarded35.js",pin(input.author_verifier.record)],
    ["AuthorChecks.json",pin(input.author_checks.record)],["Contract.json",pin(input.contract.record)],["AuthorReview.json",pin(input.author_review.record)]
  ]);
  check("exact17 publication count",idx.publication_files.length===16&&idx.publication_files_excluding_index===16&&idx.publication_files_including_index===17&&idx.index_path===idx.directory+"/Index.json");
  for(const p of idx.publication_files){
    const f=files.get(p.path),id=f?identity(f.afterBody):metadata.get(p.path.slice(idx.directory.length+1));
    check("publication "+p.path.slice(idx.directory.length+1),p.mode==="100644"&&id&&equal(pin(p),id));
  }
  check("no host, current native result or provider authority created",a.actual_new_compiler_results===null&&a.native_actions===0&&a.provider_actions===0&&a.ref_actions===0&&!idx.publication_files.some(x=>/\.ya?ml$/.test(x.path)));
  return {schema:"p196-guarded35-independent-component-checks-v1",status:"PASS_FOCUSED_SOURCE_ONLY",
    checks_passed:checks.length,checks_failed:0,
    selected:{controller:"936a1ce48fe5bc2abc098cdfaf214c7c12cbe5be",scope:"0aae9631a97af8a1fb6cc6901bb700467e323ddb",inactive_binding:"124036f4c936487e5b6ddef0156f09983c023001"},
    scope:{new_modules:2,full_endpoints:3,explicit_arguments:35,arities:[19,8,8],native_stages:6,initial_objects:25,initial_context_files:64,final_objects:27,final_context_files:66},
    inverse:{pairs:10,stages:20,positions:20},author99_exact_once_recorded:true,
    empty_compile_map_interpretation:"NO_SOURCE_QUERY_NOT_AXIOM_FREE",
    accepted_axiom_authority:"COMPLETE_FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY",
    same_forward_guard_retained:true,native_execution:false,python_or_ast_execution:false,
    old_proof_suites:0,old_component_suites:0,provider_requests:0,ref_mutations:0,checks};
}
