function reviewStdTwo(files, index, H) {
  const checks = [], check = (label, ok, details=null) => checks.push({label,pass:!!ok,details});
  const same = (a,b) => stable(a)===stable(b);
  function stable(x){if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x);}
  const f = p => { if(!files[p]) throw Error("missing retained file: "+p); return files[p]; };
  const j = p => f(p).value || JSON.parse(f(p).text);
  const pin=(s,p,l)=>{const a=H.pin(s);for(const k of ["git_blob","bytes","sha256"])check(l+"."+k,a[k]===p[k]);};
  const occ=(t,s)=>s? t.split(s).length-1 : 0;
  for(const r of index.files){pin(f(r.path).text,r.pin,"file:"+r.path);}
  for(const p of ["CONTROLLER","FIXTURE","CONTRACT","RESTORATION","INPUTS","WORKFLOW","PARSER"]){
    pin(f(p+"_BASELINE").text,j(p+"_INVERSE.json").baseline,"baseline:"+p);
  }
  pin(f("OFFICIAL_AUTHENTICATION_BASIS.json").text,j("RESTORATION.json").official_success_authentication_basis,"historical-basis");
  for(const [name,target] of [["CONTROLLER","controller.py"],["FIXTURE","tests.py"]]){
    const inv=j(name+"_INVERSE.json"), old=f(name+"_BASELINE").text, current=f(target).text;
    let forward=old, reverse=current;
    for(const [i,op] of inv.operations.entries()){
      check(name+" forward unique "+i,occ(forward,op.before)===1);
      forward=forward.replace(op.before,op.after);
    }
    for(const [i,op] of [...inv.operations].reverse().entries()){
      check(name+" reverse unique "+i,occ(reverse,op.after)===1);
      reverse=reverse.replace(op.after,op.before);
    }
    check(name+" full forward",forward===current);check(name+" full reverse",reverse===old);
    pin(current,inv.current,name+" current");
  }
  for(const name of ["CONTRACT","RESTORATION","INPUTS"]){
    const inv=j(name+"_INVERSE.json"), old=j(name+"_BASELINE"), current=j(name+".json");
    check(name+" old key order",same(Object.keys(old),inv.before_key_order));
    check(name+" new key order",same(Object.keys(current),inv.after_key_order));
    const forward={...old},reverse={...current};
    for(const [i,op] of inv.operations.entries()){
      check(name+" field before "+i,Object.hasOwn(old,op.field)===op.before_present&&(!op.before_present||same(old[op.field],op.before)));
      check(name+" field after "+i,Object.hasOwn(current,op.field)===op.after_present&&(!op.after_present||same(current[op.field],op.after)));
      if(op.after_present)forward[op.field]=op.after;else delete forward[op.field];
      if(op.before_present)reverse[op.field]=op.before;else delete reverse[op.field];
    }
    const format=(v,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,v[k]])),null,2)+"\n";
    check(name+" full forward bytes",format(forward,inv.after_key_order)===f(name+".json").text);
    check(name+" full reverse bytes",format(reverse,inv.before_key_order)===f(name+"_BASELINE").text);
    pin(f(name+".json").text,inv.current,name+" current");
  }
  {
    const inv=j("WORKFLOW_INVERSE.json"), old=f("WORKFLOW_BASELINE").text,current=f("WORKFLOW.yml").text;
    const a=old.split("\n"),b=current.split("\n"),fw=[...a],rv=[...b];
    for(const [i,op] of inv.operations.entries()){
      check("workflow old region "+i,same(a.slice(op.before_start_line-1,op.before_start_line-1+op.before_lines.length),op.before_lines));
      check("workflow current region "+i,same(b.slice(op.after_start_line-1,op.after_start_line-1+op.after_lines.length),op.after_lines));
    }
    for(const op of [...inv.operations].sort((x,y)=>y.before_start_line-x.before_start_line))fw.splice(op.before_start_line-1,op.before_lines.length,...op.after_lines);
    for(const op of [...inv.operations].sort((x,y)=>y.after_start_line-x.after_start_line))rv.splice(op.after_start_line-1,op.after_lines.length,...op.before_lines);
    check("workflow full forward",fw.join("\n")===current);check("workflow full reverse",rv.join("\n")===old);
  }
  {
    const inv=j("PARSER_INVERSE.json"),old=f("PARSER_BASELINE").text,cur=f("INTAKE_PARSER.js").text;
    check("parser unique anchor",occ(old,inv.anchor)===1);
    check("parser only current insertion",old.replace(inv.anchor,inv.anchor+inv.inserted)===cur);
    check("parser exact inverse",cur.replace(inv.inserted,"")===old);
    check("parser 86-byte insertion",H.utf8(inv.inserted).length===86);
    const re=/^    ([a-z0-9_]+): \{prefix:.*$/gm,prev=[...old.matchAll(re)].map(x=>x[0]),next=[...cur.matchAll(re)].map(x=>x[0]);
    check("parser retains every prior protocol",same(next.slice(1),prev));
    check("parser unique protocol names",new Set([...cur.matchAll(re)].map(x=>x[1])).size===next.length);
    check("parser 28 current protocols",next.length===28);
    check("parser 27 inherited protocols",prev.length===27);
    check("parser exact nine inner bodies",cur.slice(cur.indexOf("  function require"))===old.slice(old.indexOf("  function require")));
  }
  const controller=f("controller.py").text,oldController=f("CONTROLLER_BASELINE").text,fixture=f("tests.py").text,oldFixture=f("FIXTURE_BASELINE").text;
  const ca=j("CONTROLLER_API.json"),fa=j("FIXTURE_API.json");
  check("controller 33 complete records",ca.records.length===33);
  check("controller all top-level blocks represented",same([...controller.matchAll(/^(def|class) (\w+)/gm)].map(x=>x[2]),ca.records.map(x=>x.name)));
  for(const r of ca.records){
    for(const [which,src] of [["before",oldController],["after",controller]]){
      check("controller "+r.name+" "+which+" unique source",occ(src,r[which].full)===1);
      check("controller "+r.name+" "+which+" named complete block",r[which].full.startsWith(r.kind+" "+r.name));
      pin(r[which].full,r[which].pin,"controller "+r.name+" "+which);
    }
    check("controller "+r.name+" unchanged classification",r.unchanged===(r.before.full===r.after.full));
  }
  check("controller only3 changed blocks",same(ca.records.filter(x=>!x.unchanged).map(x=>x.name),["validate_scope","emit_retained_text","main"]));
  check("controller 30 unchanged blocks",ca.records.filter(x=>x.unchanged).length===30);
  check("fixture 43 complete own records",fa.own.length===43);
  check("fixture 22 complete called records",fa.called.length===22);
  check("fixture all defs represented",same([...fixture.matchAll(/^(?:    )?def (\w+)/gm)].map(x=>x[1]),fa.own.map(x=>x.name)));
  for(const r of fa.own){
    check("fixture "+r.name+" unique current",occ(fixture,r.full)===1);pin(r.full,r.pin,"fixture "+r.name+" current");
    check("fixture "+r.name+" unique baseline",occ(oldFixture,r.baseline.full)===1);pin(r.baseline.full,r.baseline.pin,"fixture "+r.name+" baseline");
    check("fixture "+r.name+" exact unchanged flag",r.unchanged===(r.full===r.baseline.full));
  }
  for(const r of fa.called){check("fixture called "+r.name+" exact current",ca.records.find(x=>x.name===r.name)?.after.full===r.full);pin(r.full,r.pin,"called "+r.name);}
  const cases=fa.own.filter(x=>x.name.startsWith("test_"));
  check("exact35 case IDs",same(cases.map(x=>x.name.match(/^test_(\d+)/)[1]),Array.from({length:35},(_,i)=>String(i+1).padStart(2,"0"))));
  check("fixture29 old cases exact",cases.filter(x=>x.unchanged).length===29);
  check("fixture six changed cases exact",same(cases.filter(x=>!x.unchanged).map(x=>x.name),j("FIXTURE_INVERSE.json").changed_cases));
  const c=j("CONTRACT.json"),r=j("RESTORATION.json"),i=j("INPUTS.json"),si=j("SOURCE_INDEX.json"),basis=j("OFFICIAL_AUTHENTICATION_BASIS.json");
  const expected={subjects:2,original_dependencies:0,accepted191_dependencies:0,other_original_dependencies:0,total_modules:2,new_source_axiom_commands:7,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,canonical_acceptance:false,ledger_adoption:false};
  for(const [name,obj] of [["contract",c],["restoration",r],["inputs",i],["source-index",si]])check(name+" exact2/0/2/7 scope",same(obj.scope,expected));
  check("all current control ready flags false",c.ready===false&&r.ready===false&&i.ready===false);
  check("inert stage placeholders",i.source_stage_commit==="0".repeat(40)&&i.source_stage_tree==="0".repeat(40));
  check("independent peer slots null",["controller_review","restoration_review","fixture_review","fixture_comparison","template_review"].every(k=>i[k]===null));
  check("exact subject records across metadata",same(c.subjects,r.subjects)&&same(si.subjects,r.subjects));
  check("zero custom objects and foundation",r.original_objects.length===0&&r.foundation_bundle.selected.length===0&&r.original_order.length===0);
  check("zero selected historical originals",r.selected_official_modules.length===0&&controller.includes("SELECTED_OFFICIAL_MODULES = ()"));
  check("complete historical metadata preserved",same(r.prior_official,basis.prior_official));
  check("standard-library strategy",r.restoration_strategy==="STDLIB_ONLY_NO_CUSTOM_OBJECTS"&&c.restoration_strategy===r.restoration_strategy);
  check("only Std external",same(r.external,["Std"]));
  check("exact subject order",same(r.dependency_order,r.subjects.map(x=>x.module)));
  let prints=0;
  for(const [n,s] of r.subjects.entries()){
    const name=s.module.split(".").at(-1)+".lean.txt",text=f(name).text;
    pin(text,s.source,"subject"+n);
    check("subject"+n+" exact Std import",same([...text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Std"]));
    check("subject"+n+" namespace",text.includes("namespace "+s.namespace));
    const names=[...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    check("subject"+n+" exact selectors",same(names,s.printed_selectors_as_written));
    check("subject"+n+" exact qualified audits",same(names.map(x=>s.namespace+"."+x),s.axiom_commands));
    check("subject"+n+" first invocation",s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED");
    for(const opt of s.source_options)check("subject"+n+" option "+opt,text.includes(opt));
    check("subject"+n+" independent",same(r.imports[s.module],["Std"]));
    prints+=names.length;
  }
  check("six-plus-one audit distribution",same(r.subjects.map(x=>x.axiom_commands.length),[6,1])&&prints===7);
  for(const [key,path] of [["controller","controller.py"],["tests","tests.py"],["restoration","RESTORATION.json"],["fixture_author","CORE_HANDOFF.json"],["restoration_author","CORE_HANDOFF.json"]])pin(f(path).text,i[key],"INPUTS binding "+key);
  check("fixed35 scope declarations",i.required_synthetic_tests===35&&r.required_synthetic_cases===35&&c.required_synthetic_cases===35&&fixture.includes("EXPECTED_TESTS = 35"));
  check("unchanged limit map",same(i.limits,j("INPUTS_BASELINE").limits));
  check("unchanged official toolchain",same(i.toolchain,j("INPUTS_BASELINE").toolchain));
  check("unchanged action revision map",same(i.actions,j("INPUTS_BASELINE").actions));
  const main=ca.records.find(x=>x.name==="main").after.full,scope=ca.records.find(x=>x.name==="validate_scope").after.full;
  for(const name of ["restore_foundation","decode_object","copy_original","authenticate_reused_official","authenticate_current_official","select_official_originals"])
    check("main never calls custom/historical "+name,!new RegExp("\\b"+name+"\\s*\\(").test(main));
  check("main no original-object iteration",!main.includes('for item in manifest["original_objects"]'));
  check("main explicit empty gate",main.includes('restored_modules == [] and manifest["original_objects"] == [] and')&&main.includes('manifest["foundation_bundle"]["selected"] == []'));
  check("main metadata-only historical status",main.includes('"NOT_REQUIRED_NO_CUSTOM_ORIGINALS"'));
  check("main no installed original files",main.includes('"zero custom original import files"'));
  check("main authenticates before source invokes",main.indexOf("validate_activation(")<main.indexOf("validate_scope(")&&main.indexOf("validate_scope(")<main.indexOf('process = run_process([str(lean)'));
  check("main fixed20min/6GiB/64MiB/32MiB",main.includes("1200, 6442450944, 67108864, 33554432"));
  check("main source pre/post identity",main.includes('"pre-invocation source"')&&main.includes('"post-invocation source"'));
  check("main keeps per-source nonzero outcome",main.includes('row["status"] = "OFFICIAL_COMPILE_FAILED"')&&main.includes("PARTIAL_UNACCEPTED.olean.bin"));
  check("main actual audit before adding pass",main.indexOf("audit = audit_axioms(")<main.indexOf("object_path.chmod(0o444)")&&main.indexOf("object_path.chmod(0o444)")<main.indexOf("passed.add(module)"));
  check("main discards rejected output",main.includes("passed.discard(module)")&&main.includes('"OFFICIAL_AXIOM_OUTPUT_REJECTED"'));
  check("main interrupt exceptions propagate",main.includes("isinstance(error, (KeyboardInterrupt, SystemExit))")&&main.includes('str(error).startswith("controller interrupted by signal ")'));
  check("main retained object identity",main.includes('require(pin_file(retained_object) == row["object"]'));
  check("main pass exactly two",main.includes('if len(passed) == 2 else "SUBJECT_FAILURES_PRESERVED"'));
  check("main tokens removed from compiler env",main.includes('env.pop("GH_TOKEN", None)')&&main.includes('env.pop("GITHUB_TOKEN", None)'));
  const caseText=n=>cases.find(x=>x.name.startsWith("test_"+n+"_")).full;
  check("case09 actual prerequisite block",caseText("09").includes("copy.deepcopy(original_loop.body[:4])")&&caseText("09").includes("for failed_mask in range(4)")&&caseText("09").includes("self.assertEqual(executed, subjects)"));
  check("case10 actual empty restoration block",caseText("10").includes("outer.body[starts[0]:stops[0]]")&&caseText("10").includes('node.value.func.id == "download_toolchain"'));
  for(const n of ["git_blob","restore_foundation","decode_object","copy_original","run_process","download_toolchain"])
    check("case10 denies "+n,caseText("10").includes('"'+n+'"'));
  check("case10 asserts no denied call",caseText("10").includes("guard.assert_not_called()"));
  check("case10 positive and3 negative selections",caseText("10").includes('for change in (None, "foundation", "object", "restored")'));
  check("case11 actual nonempty scope mutations",caseText("11").includes('changed["subjects"][0]["source"]["git_blob"] = "0"*40')&&caseText("11").includes('changed["subjects"][0]["axiom_commands"] = []'));
  check("case21 exact seven audit names",r.subjects.every(s=>s.axiom_commands.every(x=>caseText("21").includes('"'+x+'"'))));
  check("case18 audit/chmod/interrupt retained",["audit","chmod","keyboard","system","signal"].every(x=>caseText("18").includes('"'+x+'"'))&&cases.find(x=>x.name.startsWith("test_18_")).unchanged);
  check("case32 empty original/shared subjects",caseText("32").includes("self.assertEqual(len(restored), 0)")&&caseText("32").includes("self.assertEqual(len(selected), 2)"));
  check("case35 exact protocol and bounded fallback",caseText("35").includes("P196_STD_TWO_RETAINED_BEGIN_BASE64=")&&caseText("35").includes('AssertionError("over-limit read")'));
  const workflow=f("WORKFLOW.yml").text;
  check("workflow exact current input digest",workflow.includes("P196_INPUTS_SHA256: "+H.pin(f("INPUTS.json").text).sha256));
  for(const fragment of ["contents: read","fetch-depth: 3","persist-credentials: false","timeout-minutes: 200","cancel-in-progress: false","retention-days: 90","compression-level: 0","overwrite: false","if-no-files-found: error","EXACT_TWO_FROZEN_PYTHON_SOURCES_PARSED","120s","185m","2147483648","PIPESTATUS","always()"])
    check("workflow control "+fragment,workflow.includes(fragment));
  check("workflow exact branch and path",workflow.includes(c.branch)&&workflow.includes(c.workflow)&&workflow.includes(c.owned_prefix));
  check("workflow source count follows cfg",workflow.includes('for subject in manifest["subjects"]'));
  check("workflow fixed35",workflow.includes('cfg["required_synthetic_tests"] != 35'));
  check("workflow exact2 AST files",workflow.includes('for filename in ("controller.py", "tests.py")'));
  check("workflow uses actual controller and tee outcomes",workflow.includes('if [ "$controller_rc" -ne 0 ]; then exit "$controller_rc"; fi')&&workflow.includes('exit "$stdout_tee_rc"'));
  check("workflow preserves no original custom sources",!workflow.includes("original-lib/")&&!workflow.includes("original-objects/"));
  return {schema:"p196-std-two-independent-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),checks,executed:{controller:false,fixture:false,parser:false,python_ast:false,lean:false,native:false,physical_query:false,original_payload:false}};
}
