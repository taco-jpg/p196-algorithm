function reviewPureHead25(H, packet) {
  const checks = [];
  const stable = x => x && typeof x === "object" ? (Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" : "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + stable(x[k])).join(",") + "}") : JSON.stringify(x);
  const same = (a,b) => stable(a) === stable(b);
  const test = (name, condition, detail = null) => checks.push({name, pass: !!condition, ...(detail === null ? {} : {detail})});
  const docs = new Map(packet.documents.map(d => [d.path,d]));
  const get = p => { if (!docs.has(p)) throw Error("Missing exact source: " + p); return docs.get(p); };
  const raw = p => get(p).text, json = p => JSON.parse(raw(p));
  const pin = p => H.pin(raw(p));
  const count = (s,t) => s.split(t).length - 1;
  test("author index has exactly29 complete physical files", packet.index.files.length === 29 && docs.size === 29);
  for (const f of packet.index.files) {
    test("whole file identity " + f.path, same(pin(f.path), f.pin));
    test("complete remote readback " + f.path, get(f.path).remote_readback === true);
  }
  const inverseResults = [];
  function textInverse(label, beforePath, afterPath, operations) {
    let forward = raw(beforePath);
    for (let i = 0; i < operations.length; i++) {
      const op = operations[i];
      test(label + " forward occurrence " + i, count(forward,op.before) === op.count);
      forward = forward.split(op.before).join(op.after);
    }
    test(label + " complete forward text", forward === raw(afterPath));
    let reverse = raw(afterPath);
    for (let i = operations.length - 1; i >= 0; i--) {
      const op = operations[i];
      test(label + " reverse occurrence " + i, count(reverse,op.after) === op.count);
      reverse = reverse.split(op.after).join(op.before);
    }
    test(label + " complete reverse text", reverse === raw(beforePath));
    inverseResults.push({label,operations,baseline:pin(beforePath),current:pin(afterPath),forward_exact:forward===raw(afterPath),reverse_exact:reverse===raw(beforePath)});
  }
  function fieldInverse(label,beforePath,afterPath,operations) {
    const v = json(beforePath);
    for (const op of operations) {
      test(label + " original field " + op.field, same(v[op.field],op.before));
      v[op.field] = op.after;
    }
    test(label + " entire serialized successor", JSON.stringify(v,null,2)+"\n" === raw(afterPath));
    for (const op of operations.slice().reverse()) {
      test(label + " successor field " + op.field, same(v[op.field],op.after));
      v[op.field] = op.before;
    }
    test(label + " entire serialized original", JSON.stringify(v,null,2)+"\n" === raw(beforePath));
    inverseResults.push({label,operations,baseline:pin(beforePath),current:pin(afterPath),whole_source_comparison:true});
  }
  for (const [label,oldPath,newPath,invPath,n] of [
    ["controller","history/controller.py","gate/controller.py","gate/CONTROLLER_INVERSE.json",12],
    ["fixture","history/tests.py","gate/tests.py","gate/FIXTURE_INVERSE.json",7]
  ]) {
    const inv = json(invPath);
    test(label+" inverse baseline pin",same(inv.baseline,pin(oldPath)));
    test(label+" inverse successor pin",same(inv.current,pin(newPath)));
    test(label+" exact operation count",inv.operations.length===n);
    textInverse(label,oldPath,newPath,inv.operations);
  }
  const ri = json("gate/RESTORATION_INVERSE.json"), ci = json("gate/CONTROLS_INVERSE.json");
  test("restoration16 fields",ri.operations.length===16);
  test("inputs27 fields and workflow8 edits",ci.input_fields.length===27&&ci.workflow_operations.length===8);
  test("restoration inverse pins",same(ri.baseline,pin("history/RESTORATION.json"))&&same(ri.current,pin("gate/RESTORATION.json")));
  test("controls inverse pins",same(ci.baseline_inputs,pin("history/INPUTS.json"))&&same(ci.current_inputs,pin("gate/INPUTS.inert.json"))&&same(ci.baseline_workflow,pin("history/WORKFLOW.yml"))&&same(ci.current_workflow,pin("gate/WORKFLOW.inert.yml")));
  fieldInverse("restoration","history/RESTORATION.json","gate/RESTORATION.json",ri.operations);
  fieldInverse("inputs","history/INPUTS.json","gate/INPUTS.inert.json",ci.input_fields);
  textInverse("workflow","history/WORKFLOW.yml","gate/WORKFLOW.inert.yml",ci.workflow_operations);
  function blocks(source, fixture) {
    const pattern = fixture ? /^(?:    def|def) ([A-Za-z_][A-Za-z0-9_]*)\(/gm : /^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm;
    const matches = Array.from(source.matchAll(pattern));
    return matches.map((m,i) => {
      const start=m.index,end=i+1<matches.length?matches[i+1].index:source.length,body=source.slice(start,end);
      return {name:m[1],start_byte:H.utf8(source.slice(0,start)).length,end_byte:H.utf8(source.slice(0,end)).length,text:body,pin:H.pin(body)};
    });
  }
  const controller = raw("gate/controller.py"), fixture = raw("gate/tests.py"), workflow = raw("gate/WORKFLOW.inert.yml");
  const oldC=blocks(raw("history/controller.py"),false),newC=blocks(controller,false),oldF=blocks(raw("history/tests.py"),true),newF=blocks(fixture,true);
  const sourceBlocks = {};
  for (const [label,before,after,allowed] of [
    ["controller",oldC,newC,["validate_scope","select_official_originals","emit_retained_text","main"]],
    ["fixture",oldF,newF,["test_10_","test_12_","test_21_","test_34_","test_35_"]]
  ]) {
    test(label+" full declaration order",same(before.map(x=>x.name),after.map(x=>x.name)));
    sourceBlocks[label]=after.map((row,i)=>{
      const old=before[i],changed=old.text!==row.text,expected=allowed.some(s=>label==="fixture"?row.name.startsWith(s):row.name===s);
      test(label+" complete body change boundary "+row.name,changed===expected);
      return {name:row.name,before:old,after:row,changed};
    });
  }
  test("controller34 blocks30 exact",newC.length===34&&sourceBlocks.controller.filter(x=>!x.changed).length===30);
  test("fixture43 blocks38 exact",newF.length===43&&sourceBlocks.fixture.filter(x=>!x.changed).length===38);
  const cm=new Map(newC.map(x=>[x.name,x])),fm=new Map(newF.map(x=>[x.name,x]));
  const cb=n=>cm.get(n).text,fb=p=>newF.find(x=>x.name.startsWith(p)).text;
  const tests=newF.filter(x=>/^test_/.test(x.name));
  test("exact35 numbered fixture cases",same(tests.map(x=>x.name.match(/^test_(\d\d)_/)[1]),Array.from({length:35},(_,i)=>String(i+1).padStart(2,"0"))));
  test("fixture fixed count enforced",fixture.includes("EXPECTED_TESTS = 35")&&fb("main").includes("EXPECTED_TESTS"));
  const calls=Array.from(new Set(Array.from(fixture.matchAll(/\bC\.([A-Za-z_][A-Za-z0-9_]*)\(/g),m=>m[1]))).sort();
  const calledAPI=calls.map(name=>{test("complete actual fixture helper "+name,cm.has(name));return cm.get(name);});
  const author=json("author/COMPARISON.json");
  test("author full controller blocks independently reproduced",same(author.controllerAPI.map(x=>({name:x.name,before:x.before,after:x.after,unchanged:x.unchanged})),sourceBlocks.controller.map(x=>({name:x.name,before:x.before.text,after:x.after.text,unchanged:!x.changed}))));
  test("author full fixture blocks independently reproduced",same(author.fixtureAPI.map(x=>({name:x.name,before:x.before,after:x.after,unchanged:x.unchanged})),sourceBlocks.fixture.map(x=>({name:x.name,before:x.before.text,after:x.after.text,unchanged:!x.changed}))));
  test("all fixture called APIs independently reproduced",same(author.calledAPI,calledAPI.map(x=>({name:x.name,source:x.text}))));
  const restoration=json("gate/RESTORATION.json"),oldRestoration=json("history/RESTORATION.json"),cfg=json("gate/INPUTS.inert.json"),oldCfg=json("history/INPUTS.json"),contract=json("gate/CONTRACT.json"),manifest=json("MANIFEST.json");
  const expectedScope={subjects:1,original_dependencies:24,accepted191_dependencies:23,other_original_dependencies:1,total_modules:25,new_source_axiom_commands:3,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
  for(const [name,obj] of [["restoration",restoration],["inputs",cfg],["contract",contract],["manifest",manifest]])test(name+" exact scope",same(obj.scope,expectedScope));
  test("fixed35 at every operative boundary",restoration.required_synthetic_cases===35&&cfg.required_synthetic_tests===35&&contract.required_synthetic_cases===35&&manifest.required_synthetic_cases===35);
  test("inert activation and unbound stage",cfg.ready===false&&restoration.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null&&cfg.controller_review===null&&cfg.restoration_review===null);
  for(const [key,path] of [["controller","gate/controller.py"],["tests","gate/tests.py"],["restoration","gate/RESTORATION.json"]])test("operative pin "+key,same(cfg[key],pin(path)));
  const originals=[...restoration.foundation_bundle.selected,...restoration.original_objects],oldOriginals=[...oldRestoration.foundation_bundle.selected,...oldRestoration.original_objects];
  test("exact23 plus1 whole original rows",restoration.foundation_bundle.selected.length===23&&restoration.original_objects.length===1&&same(originals,oldOriginals));
  for(const x of originals){
    const old=oldOriginals.find(y=>y.module===x.module);
    test("whole original row retained "+x.module,same(x,old));
    test("whole direct imports retained "+x.module,same(restoration.imports[x.module],oldRestoration.imports[x.module]));
  }
  for(const k of ["foundation_bundle","original_objects","prior_official","limits","qualified_forward_original","official_success_authentication_basis","selected_official_modules","external"])test("whole historical field retained "+k,same(restoration[k],oldRestoration[k]));
  for(const k of ["toolchain","limits","actions"])test("operative original field retained "+k,same(cfg[k],oldCfg[k]));
  test("historical original selector remains empty",same(cfg.selected_official_modules,[])&&same(restoration.selected_official_modules,[])&&same(contract.selected_official_modules,[]));
  test("only flat exact source peer pin",same(restoration.source_reviews,[pin("source/REVIEW.md")]));
  test("base-only source checkpoint",restoration.source_checkpoint==="d0c727b6f5b7412566dfa71f7fb9e6df9d673f4e"&&restoration.source_checkpoint_provenance.role==="BASE_ONLY"&&restoration.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSERTED"&&contract.source_checkpoint_role==="BASE_ONLY");
  const source=raw("source/Terminal22Selected16FreshHead25Through27.lean.txt"),subject=restoration.subjects[0],namespace=source.match(/^namespace (\S+)$/m)[1],imports=Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1]),prints=Array.from(source.matchAll(/^#print axioms (\S+)/gm),m=>namespace+"."+m[1]);
  test("exact standalone subject",restoration.subjects.length===1&&subject.module==="P196.W20ScalarT240.Terminal22Selected16FreshHead25Through27"&&same(subject.source,H.pin(source)));
  test("subject imports and3 exact prints",same(subject.imports,imports)&&same(imports,["P196.W20ScalarT240.ActualPrefixForward"])&&same(subject.axiom_commands,prints)&&prints.length===3);
  test("source remains wholly uninvoked",subject.status==="NOT_INVOKED"&&subject.prior_status==="NOT_INVOKED"&&subject.current_verification_status==="NOT_INVOKED");
  test("source peer binds standalone leaf",same(subject.source_peer,pin("source/REVIEW.md"))&&same(subject.source_handoff,pin("source/HANDOFF.json")));
  test("source review explicitly reused",raw("source/REVIEW.md").includes("245")&&raw("source/REVIEW.md").includes("2de3c61f5dee720fcb82a4aec68c18769818af9b"));
  const visited=new Set(),active=new Set(),topological=[];
  function visit(n){if(n==="Std")return;test("import node exists "+n,Object.prototype.hasOwnProperty.call(restoration.imports,n));if(!Object.prototype.hasOwnProperty.call(restoration.imports,n))return;if(visited.has(n))return;test("import cycle absent "+n,!active.has(n));if(active.has(n))return;active.add(n);for(const d of restoration.imports[n])visit(d);active.delete(n);visited.add(n);topological.push(n);}
  visit(subject.module);
  test("exact25-node closure",visited.size===25&&Object.keys(restoration.imports).length===25&&originals.every(x=>visited.has(x.module)));
  test("source order exactly one",same(restoration.stage_needs.compile_order,[subject.module])&&same(restoration.stage_needs.current_sources,[subject.stored_source]));
  test("scope contract imports exact",same(contract.imports,restoration.imports)&&same(contract.subjects,restoration.subjects));
  const foundation=cb("restore_foundation");
  test("actual foundation total23 and bytes predicate",/inventory\["selected_object_files"\] == 23 and\s+inventory\["declared_regular_bytes"\] == bundle\["cache_regular_bytes"\]/.test(foundation));
  test("actual foundation progress23",foundation.includes('status="EXACT_23_ORIGINALS_RESTORED", selected_objects=23'));
  test("fixture12 targets actual restoration AST",fb("test_12_").includes('ast.parse(Path(C.__file__).read_text())')&&fb("test_12_").includes('node.name == "restore_foundation"')&&fb("test_12_").includes('node.value.args[1].value == "foundation restoration totals"'));
  for(const specimen of ["(23, 321, True)","(22, 321, False)","(24, 321, False)","(50, 321, False)","(104, 321, False)","(23, 320, False)","(23, 322, False)"])test("foundation regression specimen "+specimen,fb("test_12_").includes(specimen));
  const old12=blocks(raw("history/tests.py"),true).find(x=>x.name.startsWith("test_12_")).text;
  test("old full case12 preserved before new assertions",fb("test_12_").startsWith(old12.trimEnd()+"\n"));
  test("fixed scope fixture tests current subject and3 prints",fb("test_10_").includes(subject.module)&&fb("test_10_").includes('self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 3)')&&prints.every(x=>fb("test_21_").includes(x)));
  for(const helper of ["authenticate_qualified_forward","decode_object","copy_original","read_foundation_tar","restore_foundation","run_process","validate_activation","audit_axioms","prepare_shared_import_root","authenticate_reused_official","authenticate_current_official"]){
    test("exact retained helper "+helper,sourceBlocks.controller.find(x=>x.name===helper)?.changed===false);
  }
  const main=cb("main"),fwd=cb("authenticate_qualified_forward");
  test("qualified Forward raw verification contract",fwd.includes("QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")&&fwd.includes("REQUIRED_BEFORE_INSTALL")&&main.includes("EXACT_BEFORE_INSTALL"));
  test("Forward authenticator precedes raw decoding",main.indexOf("authenticate_qualified_forward(")<main.indexOf("decode_object("));
  test("raw decoding precedes object installation",main.indexOf("decode_object(")<main.indexOf("copy_original("));
  test("one new compilation target list",main.includes("for subject in manifest[\"subjects\"]")&&controller.includes('SUBJECTS = (("'+subject.module+'", "'+subject.source.git_blob+'"),)'));
  test("compile failure path retains actual process",main.includes("PROCESS.json")&&main.includes('passed.discard(')&&main.includes('object_path.chmod(0o444)')&&main.indexOf('object_path.chmod(0o444)')<main.indexOf('passed.add(module)'));
  test("fixture18 current audit/install AST regression preserved",fb("test_18_")===oldF.find(x=>x.name.startsWith("test_18_")).text&&fb("test_18_").includes("ast.parse("));
  test("fixture06 full Forward negatives preserved",fb("test_06_")===oldF.find(x=>x.name.startsWith("test_06_")).text&&fb("test_06_").includes("authenticate_qualified_forward")&&fb("test_06_").includes("REQUIRED_BEFORE_INSTALL"));
  test("fixture22 full audit negatives preserved",fb("test_22_")===oldF.find(x=>x.name.startsWith("test_22_")).text&&fb("test_22_").includes("sorryAx"));
  test("fixture32 original24/new1 shared-root regression preserved",fb("test_32_")===oldF.find(x=>x.name.startsWith("test_32_")).text);
  test("exact native per-subject limits",cfg.limits.per_subject_wall_seconds===1200&&cfg.limits.per_subject_address_space_bytes===6442450944&&cfg.limits.per_subject_threads===1&&cfg.limits.per_subject_log_bytes===33554432&&cfg.limits.per_subject_file_bytes===67108864);
  test("fixed fixture and outer limits",cfg.limits.fixture_wall_seconds===120&&cfg.limits.fixture_address_space_bytes===2147483648&&cfg.limits.controller_wall_minutes===185&&cfg.limits.job_timeout_minutes===200);
  test("official new-toolchain observation remains separate",same(cfg.toolchain,oldCfg.toolchain)&&same(restoration.qualified_forward_original,oldRestoration.qualified_forward_original)&&restoration.scope.canonical_acceptance===false);
  test("workflow pins exact current config",workflow.includes(pin("gate/INPUTS.inert.json").sha256));
  for(const [label,needle] of [
    ["push-only","  push:"],["read-only permission","  contents: read"],["noncancelling concurrency","  cancel-in-progress: false"],["exact checkout","ref: ${{ github.sha }}"],["shallow3","fetch-depth: 3"],["no persisted credentials","persist-credentials: false"],["fixture120","120s"],["controller185","185m"],["always evidence upload","if: always()"],["90days","retention-days: 90"],["lossless compression0","compression-level: 0"],["nonoverwriting evidence","overwrite: false"],["actual pipeline statuses","PIPESTATUS"],["pinned checkout","actions/checkout@11d5960a326750d5838078e36cf38b85af677262"],["pinned upload","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"]
  ])test("operative workflow "+label,workflow.includes(needle));
  test("no manual dispatch or schedule",!workflow.includes("workflow_dispatch:")&&!workflow.includes("schedule:"));
  test("workflow syntax gate before synthetic before native",workflow.indexOf("ast.parse(")<workflow.indexOf("timeout --signal=TERM --kill-after=5s 120s")&&workflow.indexOf('exit "$fixture_rc"')<workflow.indexOf("Restore24 exact original imports"));
  const pi=json("intake/PARSER_INVERSE.json"),parser=raw("intake/parser.js"),oldParser=raw("history/LogParser.js");
  test("parser predecessor/current full pins",same(pi.baseline,H.pin(oldParser))&&same(pi.current,H.pin(parser)));
  test("parser exact one125-byte insertion",H.utf8(pi.insertion).length===125&&count(parser,pi.insertion)===1&&parser.replace(pi.insertion,"")===oldParser&&oldParser.replace(pi.anchor,pi.anchor+pi.insertion)===parser);
  test("new parser matches actual producer markers",parser.includes('prefix: "P196_FRESH_HEAD25_THROUGH27"')&&controller.includes("P196_FRESH_HEAD25_THROUGH27_RETAINED_BEGIN_BASE64=")&&controller.includes("P196_FRESH_HEAD25_THROUGH27_SOURCE_RESULT_BASE64="));
  test("no reviewer invocation evidence claimed",manifest.source_invocations===0&&manifest.fixture_invocations===0&&manifest.Python_AST_invocations===0&&manifest.original_payload_actions===0);
  return {
    schema:"p196-fresh-head25-independent-control-comparison-v1",
    status:checks.every(x=>x.pass)?"ALL_SOURCE_METADATA_CHECKS_PASS_EXECUTION_PENDING":"REVIEW_FINDINGS_RETAINED",
    checks,count:checks.length,failed:checks.filter(x=>!x.pass),
    sourceBlocks,calledAPI,inverseResults,
    original_records:originals,
    source_scope:expectedScope,topological_import_order:topological,
    source_prior_peer:pin("source/REVIEW.md"),
    foundation_exact_count:23,synthetic_case_count:35,
    current_controller:pin("gate/controller.py"),current_fixture:pin("gate/tests.py"),current_restoration:pin("gate/RESTORATION.json"),
    execution:{subject:0,controller:0,fixture:0,parser:0,Python_AST:0,original_payload:0,host_probe:0},
    pending:["bind independent peer and immutable source stage","hosted Python syntax and all35 synthetic cases","one separately authorized new-source verification","bounded raw Forward decode and identity before installation"],
    qualification:"The inherited Forward object remains QUALIFIED_LOCAL_DIAGNOSTIC_ONLY; this static review does not grant canonical acceptance or assert a current compiler result."
  };
}
