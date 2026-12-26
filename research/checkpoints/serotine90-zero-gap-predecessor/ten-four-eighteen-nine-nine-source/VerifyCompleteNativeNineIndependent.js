function verifyNativeNineHost(input) {
  "use strict";
  const H = Function(input.hash_utility + "\nreturn {utf8,sha1,gitBlob};")();
  const canonical = x => Array.isArray(x) ? x.map(canonical) :
    x && typeof x === "object" ? Object.fromEntries(Object.keys(x).sort().map(k => [k, canonical(x[k])])) : x;
  const same = (a,b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  const checks = [];
  function ck(name, ok, detail) { if (!ok) throw new Error(name); checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})}); }
  const file = name => { const v=input.files[name]; if(!v)throw new Error("Missing literal source "+name); return v.source; };
  const pin = name => input.files[name].git_blob;
  const contains = (source, snippets) => snippets.every(s => source.includes(s));
  function functions(source) {
    const lines=source.split("\n"), starts=lines.map((l,i)=>/^def [A-Za-z_]/.test(l)?i:-1).filter(i=>i>=0);
    return Object.fromEntries(starts.map((i,k)=>{
      let end=starts[k+1]; if(end===undefined){end=lines.findIndex((l,j)=>j>i&&l.startsWith("if __name__"));if(end<0)end=lines.length;}
      return [lines[i].match(/^def (\w+)/)[1],lines.slice(i,end).join("\n")];
    }));
  }
  const pyObject=(source,name)=>JSON.parse(source.match(new RegExp(name+" = (\\{[\\s\\S]*?\\n\\})"))[1].replace(/,\s*}/g,"}"));
  const pyJson=(source,name)=>JSON.parse(source.match(new RegExp(name+" = json.loads\\(r'''([\\s\\S]*?)'''\\)"))[1]);
  ck("Every supplied complete source has its exact Git identity and byte count",
     Object.values(input.files).every(v=>H.gitBlob(v.source)===v.git_blob&&H.utf8(v.source).length===v.bytes));
  const T=input.targets, S=JSON.parse(file("original239-spec.json")), M=JSON.parse(file("candidate-inputs.json"));
  const core=file("restore_inputs.py"), parent=file("original239_authority.py"), supplier=file("original423_inputs.py");
  const workflow=file("workflow.yml"), preflight=file("preflight.py"), runner=file("run_imported_audits.py"), collector=file("collect_evidence.py");
  const CP=pyJson(file("historical239_core.py"),"CONTINUATION_PRODUCER");
  const HM=pyJson(core,"HELPER_BLOBS"), oldM=input.original239_manifest;
  const accepted=[...S.all_parent_modules,T.ORIGINAL423.module];
  const acceptedKeys={...S.all_parent_keys,[T.ORIGINAL423.module]:T.ORIGINAL423.historical_authority.original_accepted_module_key};
  const sources={...pyObject(file("legacy_a4ba.py"),"APPLICATION_ACCEPTED_SOURCE_BLOBS"),
    ...pyJson(file("actual1359_extra.py"),"ADDITIONAL_SOURCE_BLOBS"),
    ...pyObject(file("original202_targets.py"),"APPLICATION_BLOBS"),
    ...S.original_eighteen_source_blobs,[T.ORIGINAL423.module]:T.ORIGINAL423.source.computed_git_blob};
  const sourcePins={...S.fixed_files,...oldM.authority_helper_blobs,...CP.fixed_source_files,
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/restore_inputs.py":"e36cd329194fd37247323802c77e99751f751b97",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/target_constants.py":"87005d099b76527cd6761045a9ef3cfc1ed6790e"};
  const controls=JSON.parse(file("legacy_a4ba.py").match(/CONTROLS = (\[[\s\S]*?\n\])/)[1].replace(/,\s*]/g,"]"));
  const controlPins=pyObject(file("legacy_a4ba.py"),"CONTROL_PINS");
  const expected={
    schema:"p196-ten-four-eighteen-nine-native9-application-v1",base_commit:null,restorer_source_git_blob:pin("restore_inputs.py"),
    packet:T.APPLICATION_PACKET,runtime:T.APPLICATION_RUNTIME,registry_key:T.APPLICATION_PROJECT,
    registry_path:"lean/registry.d/"+T.APPLICATION_PROJECT+".json",workflow_path:T.APPLICATION_WORKFLOW,
    targets:T.APPLICATION_SOURCE_INPUTS,endpoints:T.APPLICATION_AUDITS,imported_audit_inputs:T.APPLICATION_IMPORTED_AUDIT_INPUTS,
    audit_explicit_argument_counts:T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:T.APPLICATION_PUBLIC_TYPES,
    audit_result_types:T.APPLICATION_RESULT_TYPES,source_audit_declarations:T.APPLICATION_SOURCE_AUDITS,
    allowed_standard_imports:T.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:T.APPLICATION_FRESH_DEPENDENCIES,
    source_graph:T.APPLICATION_SOURCE_GRAPH,full_support_literals:T.APPLICATION_SUPPORT_LITERALS,
    expected_new_modules:9,expected_new_builds:9,expected_first_replays:9,expected_full_endpoints:11,expected_explicit_arguments:120,
    expected_parent_modules:63,expected_parent_products:441,expected_supplier_modules:1,expected_supplier_products:7,
    expected_retained_modules:64,expected_retained_products:448,expected_fresh_products:63,expected_final_products:511,
    expected_installed_files_including_genuine_ledger:449,expected_imported_modules:12,expected_retained_unimported_modules:52,
    expected_parent_owner_files:25,retained_modules:accepted,retained_accepted_keys:acceptedKeys,retained_source_blobs:sources,
    imported_module_keys:Object.fromEntries(T.APPLICATION_IMPORTED_MODULES.map(m=>[m,acceptedKeys[m]])),
    retained_not_imported_modules:accepted.filter(m=>!T.APPLICATION_IMPORTED_MODULES.includes(m)),
    owner_pins:S.owner_pins,supplier_central_owner:S.central_registry,original239:S,original423:T.ORIGINAL423,
    required_foundation_match:T.REQUIRED_FOUNDATION_MATCH,helper_blobs:HM,protected_source_pins:sourcePins,
    protected_control_sha256:controlPins,protected_control_paths:controls,
    source_annex_index:T.SOURCE_ANNEX_INDEX,source_annex_peer:T.SOURCE_ANNEX_PEER,
    canonical_verifier:T.CANONICAL_VERIFIER,source_validator:T.SOURCE_VALIDATOR,resource_limits:T.RESOURCE_LIMITS,
    current_runtime_authority:{source_commit:null,run_id:null,job_id:null,attempt:null,receipt:null,ledger:null,accepted_keys:null,ready:false},
    ledger_policy:"PRESERVE_ORIGINAL239_RAW_BYTES_BEFORE_NATIVE;ADD_ONLY_NINE_ACTUAL_FIRST_KEYS",
    supplier_ledger_policy:"OBSERVE_ORIGINAL423_KEY_MEMBERSHIP;NO_SYNTHETIC_INSERTION",
    original_proof_reexecution_allowed:false
  };
  ck("Whole NULL manifest has exactly59 fields",Object.keys(M).length===59&&same(Object.keys(M).sort(),Object.keys(expected).sort()));
  for(const [name,value]of Object.entries(expected))ck("Manifest field "+name,same(M[name],value));
  ck("Retained64 source map derives34+4+7+18+1",Object.keys(sources).length===64&&new Set(accepted).size===64);
  ck("All current helper bindings resolve to selected complete source pins",
    Object.entries(HM).every(([name,hash])=>input.files[name]&&pin(name)===hash));
  const W=workflow.match(/          pins = (\{[\s\S]*?\n          \})/);
  const workflowPins=JSON.parse(W[1].replace(/,\s*}/g,"}"));
  ck("Workflow pins equal current CORE plus every helper",same(workflowPins,{"restore_inputs.py":pin("restore_inputs.py"),...HM}));
  const fOld=functions(file("original423_previous.py")),fNew=functions(supplier);
  ck("All six423 authority and byte-validation function bodies are unchanged",
    Object.keys(fOld).length===6&&Object.keys(fNew).length===6&&Object.keys(fOld).every(k=>fOld[k]===fNew[k]));
  const R=JSON.parse(file("authority/originalVerification.json")), B=JSON.parse(file("authority/originalBinding.json"));
  const rk=R.phases.kernel_replay, module=T.ORIGINAL423.module, authority=T.ORIGINAL423.historical_authority;
  ck("Original423 has an explicit five-module canonical replay authority",
    R.status==="passed"&&R.errors.length===0&&rk.status==="passed"&&rk.module_count===5&&rk.requested_replay_count===5&&
    rk.accepted_unchanged_count===0&&rk.incomplete_count===0&&rk.errors.length===0&&
    rk.accepted_module_keys[module]===authority.original_accepted_module_key&&R.source_modules_sha256[module]===T.ORIGINAL423.source.sha256);
  ck("Original423 imported-audit scope is distinct from its replay scope",
    same(Object.keys(R.endpoint_audits),["Incoming1000PredecessorControls"])&&
    B.original_archive_members["_temp/r74-gate/dependency-products-after.zip"].bytes===6667047&&
    B.original_archive_members["_temp/r74-gate/dependency-products-after.zip"].sha256==="e633921aef7c70c9736899ac65288cd3374513739ba73bf7b8bee9168e0cde04");
  ck("Actual239 has exact complete member and receipt bounds",
    S.expected_bound_payloads===22642&&S.expected_total_files===22643&&S.full_acceptance_bytes===46854685&&
    S.current_receipt_single_raw_limit===67108864&&S.expected_missing.length===0&&S.expected_custody_errors.length===0);
  ck("Parent raw complete acceptance is mandatory and measured before parsing",
    contains(parent,["read_pinned_receipt","validate_complete_parent_acceptance","expected_preparation","46854685","current_receipt_single_raw_limit"]));
  ck("Parent historical preparation uses original239 path epoch",
    parent.includes("/home/runner/work/_temp/")&&parent.includes("-compiled235-carrier-donor")&&
    !functions(parent).expected_preparation.includes('str(bundle["carrier"]["directory"])'));
  const resultBody=(source,indent)=>{
    const lines=source.split("\n"), start=lines.findIndex(l=>l===indent+"result = {");
    if(start<0)throw new Error("Exact acceptance constructor missing");
    const end=lines.findIndex((l,i)=>i>start&&l===indent+"}");
    if(end<0)throw new Error("Exact acceptance constructor end missing");
    return lines.slice(start,end+1).map(l=>l.slice(indent.length)).join("\n");
  };
  const oldAcceptance=resultBody(file("historical239_checker.py"),"");
  const parentAcceptance=resultBody(parent,"    ").replace('SPEC["source_commit"]','os.environ["GITHUB_SHA"]');
  ck("Parent unchanged complete acceptance construction is retained",oldAcceptance===parentAcceptance);
  ck("Inherited generic canonical-report validator is scope-neutral",
    contains(functions(file("legacy_a4ba.py")).validate_report,['report["source_commit"] == commit','report["phases"]["kernel_replay"]["incomplete_count"] == 0'])&&
    !functions(file("legacy_a4ba.py")).validate_report.includes("requested_replay_count"));
  ck("Only live original authentication precedes restoration",
    core.indexOf('parent = p.authenticate_original239(donor, root)',core.indexOf("def prepare_restore_admit"))<
      core.indexOf("legacy.install_exact(root, name, data)",core.indexOf("def prepare_restore_admit"))&&
    contains(core,['supplier_inputs = validate_supplier_before_install(root, donor, supplier, parent)',
      'len(install) == 442','len(all_bytes) == 448','regular_bytes(root, LEDGER) == parent["ledger_raw"]']));
  ck("Restoration rejects conflicting destinations and preserves sources",
    contains(functions(file("legacy_a4ba.py")).install_exact,["dest.read_bytes() == data",'dest.open("xb")'])&&
    contains(core,["compare_protected(root, protected)","c.require_fresh_products_absent(root)",
      'keys == APPLICATION_ACCEPTED_KEYS','len(fingerprints) == 448']));
  ck("Same live Foundation all-seven product comparison precedes supplier admission",
    contains(core,['for row in foundation["expected_products"]:',
      'fkey == foundation["expected_accepted_key"]',
      'supplied = s.validate_original423_inputs(root, supplier.parent, supplier.name, compiler)'])&&
    contains(supplier,['len(products) == 7','compiler_version_observation == FOUNDATION["expected_compiler_version"]']));
  ck("Supplier key membership is observed without ledger insertion",
    contains(core,['if t.ORIGINAL423["module"] in parent["ledger"]:',
      'ledger == {**parent["ledger"], **keys}',
      '(t.ORIGINAL423["module"] in ledger) == (t.ORIGINAL423["module"] in parent["ledger"])'])&&
    !/parent\["ledger"\]\[t\.ORIGINAL423\["module"\]\]\s*=(?!=)/.test(core));
  ck("After phase reauthenticates complete originals before reading current intake",
    contains(functions(core).finish_after_and_check,['parent = p.authenticate_original239(donor, root)',
      'supplied = s.validate_original423_inputs(root, supplier.parent, supplier.name, compiler)',
      'validate_intake(root, tmp, manifest_raw, manifest, parent, supplied)']));
  ck("Current448 before records are compared to fresh byte/stat measurements",
    contains(functions(core).validate_intake,['fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)',
      'intake["installed_original_product_records"]','regular_bytes(root, name) == data',
      'module_key(root, m)','compare_protected(root, intake["protected_sources"])']));
  ck("Current canonical pass requires exactly nine FIRST keys and eleven endpoints",
    contains(functions(core).validate_current_canonical,[
      'replay["module_count"] == replay["requested_replay_count"] == 9',
      'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0',
      'replay["accepted_module_keys"] == keys',
      'report["phases"]["axioms"]["endpoint_entries_checked"] == 11',
      'report["source_commit"] == os.environ["GITHUB_SHA"]',
      'report["base"] == manifest["base_commit"]']));
  ck("Current canonical checks sources engine axioms and final511 products",
    contains(functions(core).validate_current_canonical,[
      'report["allowed_axioms"] == sorted(AXIOMS)','source_hashes[module] == hashlib.sha256(source).hexdigest()',
      'report["source_tree_sha256"] == expected_tree','unexpected == []','len(final) == 511']));
  ck("All full imported rows and511 stat fingerprints are revalidated",
    contains(functions(core).validate_full_imported,[
      'before == after == canonical["final_fingerprints"]','len(rows) == 9',
      'receipt["full_example_count"] == 11','receipt["ledger_before"] == receipt["ledger_after"]',
      'row["source_git_blob"] == expected["git_blob"]','row["explicit_arguments"] == expected["explicit_arguments"]',
      'cleanup["parent_reaped"] is True','cleanup["group_absent"] is True']));
  ck("Final after/checker preserves448 and writes complete acceptance before compact stdout",
    contains(core,['after["all448_product_fingerprints_before"] == after["all448_product_fingerprints_after"]',
      'acceptance_pin = write_receipt(acceptance_path, result)','len(text.encode("utf-8")) < 200000'])&&
    core.indexOf("acceptance_pin = write_receipt")<core.indexOf('"schema": "COMPACT_NATIVE9_ACCEPTANCE_V1"'));
  ck("Exact12-path activation adds nine roots registry workflow and bound manifest",
    contains(preflight,['assert len(fresh_paths) == 10','assert len(exact_paths) == 12',
      'assert changed == exact_paths','comparison["base_commit"] = None',
      'old_manifest == comparison','git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]']));
  ck("Preflight requires literal complete declaration boundaries",
    contains(preflight,['source.decode("utf-8").count(t.APPLICATION_PUBLIC_TYPES[endpoint] + " := by") == 1',
      'source.count(header + " := by") == 1','assert not (root / path).exists()']));
  ck("Imported runner exact9 files11 examples120 arguments and900/60 limits",
    contains(runner,['arguments = [8, 0, 10, 10, 23, 9, 9, 9, 9, 24, 9]',
      'len(inputs) == 9','sum(arguments) == 120','time.monotonic() + 900',
      'timeout=min(60, remaining)','len(products) == len(set(products)) == 511']));
  ck("Imported runner owns child sessions and rejects lingering groups",
    contains(runner,['start_new_session=True','os.killpg(process.pid, signal.SIGTERM)',
      'os.killpg(process.pid, signal.SIGKILL)','except BaseException:',
      'cleanup["unexpected_residual_group"] = True','assert not cleanup.get("unexpected_residual_group", False)']));
  ck("Imported receipts are atomic and preserve failure snapshots",
    contains(runner,['os.fsync(stream.fileno())','pending.replace(receipt_path)',
      'receipt["status"] = "FAILED_CLOSED"','receipt["all511_product_fingerprints_after"]',
      'ledger_after == ledger_before']));
  ck("Imported commands do not write project product objects",
    runner.includes('command = ["lake", "env", "lean", str(local)]')&&!runner.includes('"-o"')&&!runner.includes('"--run"'));
  ck("Collector retains full original239 and the original423 publication",
    contains(collector,['"original/original239/"','"original/original423-published.zip"',
      'early_original_zip_fallback()','original239_complete','preserve_original()']));
  ck("Collector failure custody retains the authenticated SAME ZIP object",
    contains(collector,['ZIP_FALLBACK','verified_zip_stat','"verified_zip_retained"',
      '"FAILED_CLOSED_WITH_AVAILABLE_CUSTODY"']));
  ck("Collector exact control coverage and bounded raw receipt visibility",
    contains(collector,['names.update(manifest["protected_control_paths"])',
      '"ARTIFACT_ONLY_EXPLICIT_RAW_BOUND"','"LOSSLESS_RAW_BYTES_EXPORTED"',
      '"json_reserialized": False','"native_acceptance_claimed_by_collector": False']));
  const lines=workflow.split("\n"),start=lines.indexOf("          sparse-checkout: |");
  const remaining=lines.slice(start+1),end=remaining.findIndex(l=>l.startsWith("      -"));
  const patterns=remaining.slice(0,end).map(l=>l.trim()).filter(Boolean);
  const covered=name=>patterns.some(p=>p==="**/AGENTS.md"?(name.endsWith("/AGENTS.md")||name==="AGENTS.md"):
     p.endsWith("/")?name.startsWith(p.slice(1)):name===p.slice(1));
  const paths=new Set([...Object.keys(sourcePins),...Object.keys(S.owner_pins),S.central_registry.path,...controls,
    ...Object.keys(HM).map(n=>M.packet+"/"+n),M.packet+"/restore_inputs.py",M.packet+"/candidate-inputs.json",
    T.APPLICATION_WORKFLOW,".github/workflows/verify.yml","AGENTS.md",
    ...T.APPLICATION_SOURCE_INPUTS.flatMap(r=>[r.path,r.canonical_path]),
    ...T.APPLICATION_IMPORTED_AUDIT_INPUTS.map(r=>r.path),...accepted.map(m=>"lean/"+m.replaceAll(".","/")+".lean")]);
  ck("All167 explicitly derived current paths fit24 sparse routes",patterns.length===24&&paths.size===167&&[...paths].every(covered));
  ck("Workflow preserves one archive acquisition and unchanged resource limits",
    contains(workflow,["cancel-in-progress: false",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"',
      'KERNEL_REPLAY_BATCH_SIZE: "1"',"ulimit -v 8388608","timeout 1800 python3 -B tools/verify.py --changed",
      "timeout 900 python3 -B","timeout 300 python3 -B","if: always()"])&&
    (workflow.match(/\/fetch_original239.py\n/g)||[]).length===1);
  ck("Workflow sequence is preflight fetch restore canonical imported checker collector",
    ["preflight.py\n","fetch_original239.py\n","restore_inputs.py prepare_restore_admit\n",
      "tools/verify.py --changed","run_imported_audits.py\n","/check.py\n","collect_evidence.py\n"]
      .map(s=>workflow.indexOf(s)).every((n,i,ar)=>n>=0&&(i===0||n>ar[i-1])));
  const sourceRows=input.target_sources.files, auditRows=input.target_audits.files;
  ck("Nine selected source copies preserve all exact bytes",
    sourceRows.length===9&&same(sourceRows.map(r=>r.module),T.APPLICATION_MODULES)&&sourceRows.every(r=>
      H.gitBlob(r.source)===r.git_blob&&H.utf8(r.source).length===r.utf8_bytes&&r.git_blob===T.APPLICATION_BLOBS[r.module]));
  ck("Every complete public header occurs exactly once with the full proof delimiter",
    sourceRows.every(r=>T.APPLICATION_ENDPOINTS[r.module].every(e=>
      r.source.split(T.APPLICATION_PUBLIC_TYPES[e]+" := by").length-1===1)));
  ck("Nine imported files preserve11 complete literal statements and120 arguments",
    auditRows.length===9&&auditRows.reduce((s,r)=>s+r.endpoints.length,0)===11&&
    auditRows.reduce((s,r)=>s+r.explicit_arguments.reduce((a,n)=>a+n,0),0)===120&&
    auditRows.every((r,i)=>{
      const expected=T.APPLICATION_IMPORTED_AUDIT_INPUTS[i];
      return H.gitBlob(r.source)===r.git_blob&&H.utf8(r.source).length===r.utf8_bytes&&
        expected.git_blob===r.git_blob&&same(r.endpoints,expected.endpoints)&&same(r.explicit_arguments,expected.explicit_arguments)&&
        same(r.full_example_headers,expected.full_example_headers)&&
        r.full_example_headers.every(h=>r.source.split(h+" := by").length-1===1);
    }));
  ck("All direct fresh imports and public endpoint coverage match the fixed target map",
    sourceRows.every(r=>same([...r.source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),T.APPLICATION_IMPORTS[r.module]))&&
    same(auditRows.flatMap(r=>r.endpoints),T.APPLICATION_AUDITS));
  const supplierPredicate=report=>{
    const k=report.phases.kernel_replay;
    return report.status==="passed"&&report.errors.length===0&&k.status==="passed"&&k.incomplete_count===0&&k.errors.length===0&&
      k.accepted_module_keys[module]===authority.original_accepted_module_key&&
      report.source_modules_sha256[module]===T.ORIGINAL423.source.sha256;
  };
  const noReplay=JSON.parse(JSON.stringify(R));delete noReplay.phases.kernel_replay.accepted_module_keys[module];
  const wrongObject=JSON.parse(JSON.stringify(R));wrongObject.phases.kernel_replay.accepted_module_keys[module]="0".repeat(64);
  const incomplete=JSON.parse(JSON.stringify(R));incomplete.phases.kernel_replay.incomplete_count=1;
  ck("Actual423 replay predicate rejects dependency-only wrong-object and incomplete fixtures",
    supplierPredicate(R)&&!supplierPredicate(noReplay)&&!supplierPredicate(wrongObject)&&!supplierPredicate(incomplete));
  const J=JSON.parse(input.inverse.source);
  ck("Complete author journal has its exact saved identity",
    H.gitBlob(input.inverse.source)===input.inverse.git_blob&&H.utf8(input.inverse.source).length===input.inverse.bytes);
  const spanCount=(text,span)=>{if(span==="")throw new Error("Empty noncreation span");return text.split(span).length-1;};
  let stageTotal=0,positionTotal=0;
  for(const row of J.files){
    const before=row.before,after=row.after;
    let value=before.text;
    let valid=H.gitBlob(value)===before.git_blob&&H.utf8(value).length===before.bytes&&
      H.gitBlob(after.text)===after.git_blob&&H.utf8(after.text).length===after.bytes;
    for(const step of row.stages){
      valid=valid&&H.gitBlob(value)===step.from.git_blob&&H.utf8(value).length===step.from.bytes;
      let offsets=[];
      if(step.before===""){valid=valid&&value==="";offsets=[0];}
      else for(let p=0;(p=value.indexOf(step.before,p))>=0;p+=step.before.length)offsets.push(p);
      valid=valid&&same(offsets,step.offsets)&&offsets.length===step.occurrences;
      const previous=value;
      for(const p of [...offsets].reverse())value=value.slice(0,p)+step.after+value.slice(p+step.before.length);
      valid=valid&&H.gitBlob(value)===step.to.git_blob&&H.utf8(value).length===step.to.bytes;
      let reversed=value;
      const adjusted=offsets.map((p,i)=>p+i*(step.after.length-step.before.length));
      for(const p of [...adjusted].reverse()){
        valid=valid&&reversed.slice(p,p+step.after.length)===step.after;
        reversed=reversed.slice(0,p)+step.before+reversed.slice(p+step.after.length);
      }
      valid=valid&&reversed===previous;stageTotal++;positionTotal+=offsets.length;
    }
    const name=row.path.split("/").pop();
    ck("Complete forward/inverse and selected bytes "+name,
      valid&&value===after.text&&file(name)===after.text&&pin(name)===after.git_blob);
  }
  ck("Exact fourteen-file41-stage53-position journal totals",
    J.files.length===14&&J.file_count===14&&stageTotal===41&&J.stage_count===41&&positionTotal===53&&J.position_count===53);
  for(const row of J.derived_original_functions){
    const baseline=Object.values(input.files).find(x=>x.git_blob===row.baseline);
    let valid=Boolean(baseline)&&row.before.length>0&&spanCount(baseline.source,row.before)===1;
    let value=row.before;
    for(const edit of row.edits){valid=valid&&spanCount(value,edit.before)===edit.occurrences;value=value.split(edit.before).join(edit.after);}
    valid=valid&&value===row.after;
    if(row.function==="expected_preparation")
      for(const edit of J.original_preparation_epoch_correction){
        valid=valid&&spanCount(value,edit.before)===edit.occurrences;
        value=value.split(edit.before).join(edit.after);
      }
    ck("Exact preserved derivation "+row.function,valid&&spanCount(parent,value)===1);
  }
  ck("All five historical authority source bodies remain immutable references",
    J.unchanged_historical_sources.length===5&&J.unchanged_historical_sources.every(hash=>
      Object.values(input.files).some(row=>row.git_blob===hash)));
  ck("Both root frontend creations remain exact",
    J.files.find(r=>r.path.endsWith("/preflight.py")).after.git_blob==="464e836c50a99a20a76f6d52d3ca08e9d287a66c"&&
    J.files.find(r=>r.path.endsWith("/run_imported_audits.py")).after.git_blob==="41b81d14372d8f1bf6640ba02086eb8eb4ed8ae4");
  const frontendCalls=[file("preflight.py"),file("run_imported_audits.py"),file("check.py")];
  const used=[...new Set(frontendCalls.flatMap(s=>[...s.matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(m=>m[1])))].sort();
  const available=new Set([...Object.keys(functions(core)),...Object.keys(T).filter(k=>k.startsWith("APPLICATION_")),
    ...[...core.matchAll(/^([A-Za-z_]\w*)\s*=/gm)].map(m=>m[1]),"TOOLCHAIN","CONTROLS","CONTROL_PINS","LEDGER","FOUNDATION","AXIOMS"]);
  ck("All28 frontend CORE exports resolve in the selected source",used.length===28&&used.every(n=>available.has(n)));
  ck("No native acceptance or current base is inferred by source review",
    input.runtime_execution===false&&input.provider_actions===0&&input.ref_actions===0&&M.base_commit===null);
  return {schema:"p196-native9-complete-host-independent-source-checks-v1",status:"PASS_SOURCE_ONLY",
    selected_core:pin("restore_inputs.py"),selected_manifest:pin("candidate-inputs.json"),selected_workflow:pin("workflow.yml"),
    checks_passed:checks.length,checks,scope:{new_modules:9,first_replays:9,full_endpoints:11,arguments:120,
      parent_products:441,supplier_products:7,before_products:448,final_products:511,manifest_fields:59,
      sparse_patterns:24,explicit_current_paths:167,inverse_files:14,inverse_stages:41,inverse_positions:53,frontend_exports:28},native_execution:false,provider_actions:0,ref_actions:0};
}

