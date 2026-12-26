function reviewStandaloneThree(I,H) {
 const checks=[],J=JSON.stringify,eq=(a,b)=>J(a)===J(b);
 const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(name,a,b)=>ck(name,eq(a,b),{actual:H.pin(J(a)),expected:H.pin(J(b))});
 function inverse(name,before,after,specs){
  let x=before;
  for(let i=0;i<specs.length;i++){const s=specs[i],n=x.split(s.before).length-1;ck(name+" forward multiplicity "+i,n===s.count,{expected:s.count,actual:n});x=x.split(s.before).join(s.after);}
  ck(name+" entire forward bytes",x===after);x=after;
  for(let i=specs.length-1;i>=0;i--){const s=specs[i],n=x.split(s.after).length-1;ck(name+" inverse multiplicity "+i,n===s.count,{expected:s.count,actual:n});x=x.split(s.after).join(s.before);}
  ck(name+" entire inverse bytes",x===before);
 }
 inverse("controller",I.controller_baseline.text,I.controller.text,I.controller_inverse.value.specifications);
 inverse("fixtures",I.fixture_baseline.text,I.fixtures.text,I.fixture_inverse.value.specifications);
 inverse("workflow",I.workflow_baseline.text,I.workflow.text,I.workflow_inverse.value.specifications);
 const cfg=I.inputs.value,base=I.config_baseline.value,delta=I.config_inverse.value;
 let copy=JSON.parse(J(base));for(const op of delta.operations){same("config original field "+op.field,copy[op.field],op.before);copy[op.field]=op.after;}
 same("configuration whole forward",copy,cfg);ck("configuration forward exact serialized bytes",J(copy,null,2)+"\n"===I.inputs.text);
 for(const op of [...delta.operations].reverse()){same("config current field "+op.field,copy[op.field],op.after);copy[op.field]=op.before;}
 same("configuration whole inverse",copy,base);ck("configuration inverse exact serialized bytes",J(copy,null,2)+"\n"===I.config_baseline.text);
 for(const k of delta.unchanged_fields)same("unchanged config "+k,cfg[k],base[k]);
 function blocks(text,method=false){
  const re=method?/^    def (\w+)\(/gm:/^def (\w+)\(/gm,ms=[...text.matchAll(re)],end=method?text.indexOf("\ndef main"):text.length;
  return ms.map((m,i)=>{const body=text.slice(m.index,ms[i+1]?.index??end),cut=body.indexOf(":\n")+2;return{name:m[1],signature:body.slice(0,cut),body};});
 }
 const old=blocks(I.controller_baseline.text),now=blocks(I.controller.text),functions=[];
 same("31 function identities",now.map(x=>x.name),old.map(x=>x.name));ck("31 function count",now.length===31);
 const changes=[];
 for(let i=0;i<now.length;i++){const a=old[i],b=now[i];ck("exact function signature "+b.name,a.signature===b.signature);if(a.body!==b.body)changes.push(b.name);functions.push({name:b.name,before:H.pin(a.body),after:H.pin(b.body),unchanged:a.body===b.body,full_before:a.body,full_after:b.body});}
 same("exact five changed functions",changes,["validate_scope","select_official_originals","restore_foundation","emit_retained_text","main"]);
 ck("26 complete original functions exact",functions.filter(x=>x.unchanged).length===26);
 const om=blocks(I.fixture_baseline.text,true),nm=blocks(I.fixtures.text,true),caseKey=x=>x.name.startsWith("test_")?x.name.slice(0,7):x.name,fixtureRecords=[];
 same("42 helper/case identities",nm.map(caseKey),om.map(caseKey));
 const changedCases=[];
 for(let i=0;i<nm.length;i++){const a=om[i],b=nm[i],unchanged=a.body===b.body;if(!unchanged)changedCases.push(caseKey(b));fixtureRecords.push({name:b.name,case:caseKey(b),before:H.pin(a.body),after:H.pin(b.body),unchanged,full_before:a.body,full_after:b.body});}
 same("only four fixture cases change",changedCases,["test_10","test_32","test_34","test_35"]);
 ck("31 complete old test bodies exact",fixtureRecords.filter(x=>x.case.startsWith("test_")&&x.unchanged).length===31);
 ck("seven complete helpers exact",fixtureRecords.filter(x=>!x.case.startsWith("test_")&&x.unchanged).length===7);
 ck("fixture header exact",I.fixtures.text.slice(0,I.fixtures.text.indexOf("\nclass "))===I.fixture_baseline.text.slice(0,I.fixture_baseline.text.indexOf("\nclass ")));
 ck("fixture main exact",I.fixtures.text.slice(I.fixtures.text.indexOf("\ndef main"))===I.fixture_baseline.text.slice(I.fixture_baseline.text.indexOf("\ndef main")));
 same("all35 unique case numbers",nm.filter(x=>x.name.startsWith("test_")).map(x=>+x.name.slice(5,7)),Array.from({length:35},(_,i)=>i+1));
 const get=n=>now.find(x=>x.name===n).body,fixture=n=>nm.find(x=>x.name.startsWith(n)).body;
 const actual=I.restoration.value,basis=I.auth_basis.value;
 same("restoration matches config pin",cfg.restoration,I.restoration.pin);same("source controller pin",cfg.controller,I.controller.pin);same("source fixture pin",cfg.tests,I.fixtures.pin);
 same("full historical authentication pin",cfg.official_success_authentication_basis,I.auth_basis.pin);
 same("exact current scope",cfg.scope,actual.scope);ck("exact3/57/52/5/60/16",actual.subjects.length===3&&actual.original_objects.length===5&&actual.foundation_bundle.selected.length===52&&Object.keys(actual.imports).length===60&&actual.subjects.reduce((n,r)=>n+r.axiom_commands.length,0)===16);
 const selected=["P196.W20ScalarT240.Terminal45TenNineCut"];
 same("selected singleton",actual.selected_official_modules,selected);same("config selected singleton",cfg.selected_official_modules,selected);
 same("full prior official history preserved",actual.prior_official,basis.prior_official);
 same("historical basis exact",actual.official_success_authentication_basis,I.auth_basis.pin);
 const pools=[...basis.original_objects,...basis.foundation_bundle.selected];
 for(const r of [...actual.original_objects,...actual.foundation_bundle.selected])same("full retained original "+r.module,r,pools.find(x=>x.module===r.module));
 const expected=[["P196.W20ScalarT240.Terminal36ThirteenFifteenZeroFinite","efbbdb57ad69eb724760d8b74f28b828f48cbca3"],["P196.W20ScalarT240.Terminal36ThirteenFifteenZeroCut","0ca42ca0c35608a088503d0e3df9922a0f9bbb8e"],["P196.W20ScalarT240.Terminal45GlobalDomain","5d17baf992e456b2686af366c20fed9ff04af7c4"]];
 same("ordered frozen subject identities",actual.subjects.map(x=>[x.module,x.source.git_blob]),expected);
 for(const [m,p]of expected)ck("controller tuple "+m,I.controller.text.includes('("'+m+'", "'+p+'")'));
 ck("same required35",cfg.required_synthetic_tests===35&&I.fixtures.text.includes("EXPECTED_TESTS = 35")&&I.workflow.text.includes('cfg["required_synthetic_tests"] != 35'));
 ck("singleton replacement actually changes selected identity",fixture("test_34").includes('bad_manifest["selected_official_modules"][:] = [extra]')&&!fixture("test_34").includes(".reverse()"));

 const activation=get("validate_activation"),main=get("main"),shared=get("prepare_shared_import_root"),selectedFn=get("select_official_originals"),foundation=get("restore_foundation"),emit=get("emit_retained_text");
 for(const [label,needle]of [
 ["ready latch",'cfg["ready"] is True'],["push only",'== "push"'],["dedicated branch",'"refs/heads/" + BRANCH'],["attempt1",'== "1"'],["workflow identity","GITHUB_WORKFLOW_REF"],["ready only inverse",'previous.replace(b\'"ready": false\', b\'"ready": true\', 1) == config_raw'],["two modified paths",'sorted(["M\\t" + config_path, "M\\t" + WORKFLOW])']
 ])ck("activation "+label,activation.includes(needle));
 ck("same shared import root use",main.includes('env["LEAN_PATH"] = str(import_library)')&&main.includes("prepare_shared_import_root("));
 ck("read-only originals",shared.includes('source.stat().st_mode & 0o222 == 0')&&shared.includes('kind == "retained-original"'));
 ck("new outputs absent before compile",shared.includes("not source.exists() and not source.is_symlink()")&&main.includes('"subject object already exists"'));
 ck("old objects only selected singleton installed",selectedFn.includes("set(originals).intersection(ALL_REUSED_OFFICIAL_OBJECTS) == set(SELECTED_OFFICIAL_MODULES)"));
 ck("whole selected metadata unchanged",selectedFn.includes('row == previous[module]'));
 ck("measured original cost remains exact",selectedFn.includes('record["original_execution"]["elapsed_seconds"] == expected["elapsed_seconds"]'));
 ck("no original compiled as subject",selectedFn.includes("not set(SELECTED_OFFICIAL_MODULES).intersection(dict(SUBJECTS))"));
 ck("four historical originals authenticated",selectedFn.includes('len(authenticated["objects"]) == 4')&&selectedFn.includes('"historical_originals_authenticated": 4'));
 ck("all three foundation counters52",foundation.includes('inventory["selected_object_files"] == 52')&&foundation.includes('status="EXACT_52_ORIGINALS_RESTORED", selected_objects=52'));
 ck("foundation167 metadata scope unchanged",foundation.includes('len(archive["parts"]) == 167')&&foundation.includes('archive["zip_members"] == 281')&&foundation.includes('== 1338'));
 ck("one foundation inner inspection",foundation.match(/inventory = read_foundation_tar\(/g)?.length===1);
 ck("one new target process call in loop",main.match(/process = run_process\(\[str\(lean\)/g)?.length===1);
 ck("bounded new compiler command",main.includes('[str(lean), "-j1", "-o", str(object_path), relative.as_posix()]')&&main.includes("1200, 6442450944, 67108864, 33554432"));
 ck("original object retained before axiom audit",main.indexOf('shutil.copyfile(object_path, retained_object)')<main.indexOf('audit = audit_axioms('));
 ck("source bytes checked before and after",main.includes('"pre-invocation source"')&&main.includes('"post-invocation source"'));
 ck("failed dependency blocked",main.includes('status="BLOCKED_BY_FAILED_SUBJECT"')&&main.includes("if not prerequisites <= passed:"));
 ck("audit failure excluded from import root",main.includes('status="OFFICIAL_AXIOM_OUTPUT_REJECTED"')&&main.includes("object_path.unlink()"));
 ck("only exact three passes succeed",main.includes('if len(passed) == 3 else "SUBJECT_FAILURES_PRESERVED"')&&main.includes("exit_code = 0 if len(passed) == 3 else 1"));
 ck("original selected object appended only to verified cohort",main.includes('sorted(passed | set(SELECTED_OFFICIAL_MODULES))'));
 ck("tokens removed from subject environment",main.includes('env.pop("GH_TOKEN", None)')&&main.includes('env.pop("GITHUB_TOKEN", None)'));
 ck("source checkpointCP132",cfg.source_checkpoint==="30fc350410ba3a97ec467c5b40bc38e36a77ef54"&&main.includes(cfg.source_checkpoint));
 ck("bounded complete output copy namespace",emit.includes('p196-selected13-global96-retained-text-parts-v1')&&emit.includes("P196_SELECTED13_GLOBAL96_RETAINED_BEGIN_BASE64=")&&fixture("test_35").includes("P196_SELECTED13_GLOBAL96_RETAINED_BEGIN_BASE64="));
 ck("oversize logs remain complete artifact",emit.includes("COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY")&&emit.indexOf("if size > byte_limit:")<emit.indexOf("data = path.read_bytes()"));
 const workflow=I.workflow.text;
 ck("four workflow steps",(workflow.match(/^      - name:/gm)||[]).length===4);
 ck("single explicit checkout",(workflow.match(/uses: actions\/checkout@/g)||[]).length===1&&workflow.includes("ref: \${{ github.sha }}")&&workflow.includes("fetch-depth: 3"));
 ck("read-only permissions",workflow.includes("permissions:\n  contents: read")&&!workflow.includes("contents: write"));
 ck("fixed actions",workflow.includes(cfg.actions.checkout)&&workflow.includes(cfg.actions.upload_artifact));
 ck("workflow current INPUTS digest",workflow.includes("P196_INPUTS_SHA256: "+I.inputs.pin.sha256));
 ck("workflow branch path match",workflow.includes("      - "+cfg.branch)&&workflow.includes("/"+cfg.workflow));
 ck("fixture executes before controller",workflow.indexOf("timeout --signal=TERM --kill-after=5s 120s")<workflow.indexOf("185m python3"));
 ck("fixture memory and count unchanged",workflow.includes("2147483648")&&workflow.includes("run 35 synthetic controller cases"));
 ck("controller/job budgets unchanged",workflow.includes("timeout-minutes: 200")&&workflow.includes("185m python3")&&cfg.limits.controller_wall_minutes===185&&cfg.limits.job_timeout_minutes===200);
 ck("always upload current originals and logs",workflow.includes("if: always()")&&workflow.includes("source-work/new-lib/")&&workflow.includes("source-evidence/")&&workflow.includes("overwrite: false"));
 ck("current inert readiness",cfg.ready===false&&cfg.source_stage_commit==="0".repeat(40)&&cfg.source_stage_tree==="0".repeat(40)&&cfg.controller_review.git_blob==="0".repeat(40)&&cfg.controller_comparison.git_blob==="0".repeat(40));
 same("fixture operative path binding",I.handoff.value.fixture_path_binding.same_source_pin,I.fixtures.pin);
 ck("fixture source materialized as tests.py",workflow.includes('("tests.py", "tests")')&&main.includes('gate / "tests.py"'));
 return{schema:"p196-selected13-global96-independent-executable-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",inputs:Object.fromEntries(Object.entries(I).map(([k,v])=>[k,v.pin])),checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),functions,fixture_methods:fixtureRecords,configuration:cfg,scope:actual.scope,qualification:{Python_AST_invocations:0,fixture_invocations:0,controller_invocations:0,Lean_invocations:0,original_payload_reads:0,original_artifact_acquisitions:0,method:"Full source/context reading plus text/JSON inverse and complete-function checks only; hosted35 remain mandatory."}};
}