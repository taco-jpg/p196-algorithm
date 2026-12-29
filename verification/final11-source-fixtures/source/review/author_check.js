return function(X,H){
 const checks=[],models=[],need=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const same=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 for(const row of X.inputs)need(same(H.pin(row.complete_utf8),row.identity),"whole literal source "+row.path);
 need(X.inputs.reduce((n,r)=>n+r.identity.bytes,0)===361507,"exact four source bytes");
 need(X.inputs.length===4&&new Set(X.inputs.map(r=>r.path)).size===4,"four exact source paths");
 const fixture=X.inputs.find(r=>r.path==="source-tests/test_final11_fresh_scope.py").complete_utf8;
 const names=[...fixture.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);
 need(names.length===14&&new Set(names).size===14&&JSON.stringify(names)===JSON.stringify(X.names),"fourteen unchanged method names");
 need(fixture.includes("sys.addaudithook(prohibit_process_or_network)")&&fixture.includes('"subprocess.Popen"')&&fixture.includes('"socket.connect"'),"actual fixture process/network audit hook");
 need(fixture.includes('HERE / "core/controls/final11.py"')&&fixture.includes('HERE / "host/source/host_final11.py"')&&fixture.includes('HERE / "core/controls/final11-plan.json"'),"actual four-file HERE-relative layout");
 need(fixture.includes('if __name__ == "__main__":\n    unittest.main()'),"actual unittest entry point");
 const core=X.inputs.find(r=>r.path==="core/controls/final11.py"),host=X.inputs.find(r=>r.path==="host/source/host_final11.py"),plan=X.inputs.find(r=>r.path==="core/controls/final11-plan.json");
 const literal=(text,name)=>JSON.parse(text.split("\n").find(l=>l.startsWith(name+" = ")).slice((name+" = ").length));
 need(same(literal(core.complete_utf8,"PLAN_PIN"),plan.identity),"core exact inert-plan pin");
 need(same(literal(host.complete_utf8,"PLAN"),plan.identity)&&same(literal(host.complete_utf8,"CORE"),core.identity),"host exact core/plan joins");
 for(const [name,pin]of Object.entries(X.helperPins))need(same(H.pin(X.bodies[name]),pin),"new whole source identity "+name);
 need(X.bootstrap.includes(JSON.stringify(X.helperPins.helper)),"workflow bootstrap selects exact current helper");
 need(X.workflow.includes(X.bootstrap.split("\n").map(l=>"          "+l).join("\n")),"whole bootstrap embedded literally");
 for(const token of ["subprocess.Popen(ARGV","start_new_session=True","preexec_fn=limits","stdin=subprocess.DEVNULL","os.fsync","process.wait","source_snapshot(SOURCE_ROOT)","named_outcomes","durable_claim","force\":False","MAX_HTTP = 48"])need(X.helper.includes(token),"operative retained safety/capture predicate "+token);
 need(!X.helper.includes("/actions/")&&!X.bootstrap.includes("/actions/"),"no original Actions endpoint implementation");
 need(X.helper.includes("record[\"claim\"] = durable_claim(controls)")&&X.helper.indexOf("record[\"claim\"] = durable_claim(controls)")<X.helper.indexOf("record[\"capture\"] = capture(SOURCE_ROOT)"),"durable claim precedes actual fixture invocation");
 need(X.helper.includes('native_candidate"] is None')&&X.helper.includes('"native_execution":0')&&X.helper.includes('"canonical_tests_executed":0'),"explicit source-only result scope");
 need(X.helper.includes('"assembly": ("p196-final-physical-migration-union-assembly-20261225", 26)')&&X.helper.includes('"transport": ("p196-final-immutable-base-transport-closure-20261225", 28)'),"exact current26/28 ownership predicates");
 need(X.workflow.includes("github.event.created == false")&&X.workflow.includes("github.event.deleted == false")&&X.workflow.includes("github.event.forced == false")&&X.workflow.includes("github.event.before == '682d49d01b369983335b0ed353319161e884b9f0'"),"exact first-update workflow gate");
 need(X.workflow.includes("continue-on-error: true")&&X.workflow.includes("steps.fixture.outcome")&&X.workflow.includes("steps.publication.outcome"),"failure custody and separate terminal test/publication gates");
 function outcomes(text){
  const found=[];
  for(const line of text.split(/\r?\n/)){
   const m=line.match(/^(test_[A-Za-z0-9_]+) \(([^\r\n)]+)\) \.\.\. (.+)$/);
   if(m){const [,name,scope,outcome]=m;if(!names.includes(name)||!["__main__.CurrentFullSourceFixtures","__main__.CurrentFullSourceFixtures."+name].includes(scope)||outcome!=="ok")throw Error("identity/outcome");found.push(name);}
  }
  const sums=[...text.matchAll(/^Ran ([0-9]+) tests in ([0-9]+(?:\.[0-9]+)?)s$/gm)];
  if(found.length!==14||new Set(found).size!==14||names.some(n=>!found.includes(n)))throw Error("names");
  if(sums.length!==1||sums[0][1]!=="14")throw Error("summary");
  if(text.split(/\r?\n/).filter(l=>l.trim()).at(-1)!=="OK")throw Error("terminal");
  if(/^(?:FAILED|ERROR:|FAIL:|OK \()|\.\.\. (?:skipped|expected failure|unexpected success)/im.test(text))throw Error("nonpass");
  return true;
 }
 function model(name,text,expected){let actual;try{actual=outcomes(text);}catch(_){actual=false;}models.push({name,expected,actual,pass:actual===expected});need(actual===expected,"qualified outcome model "+name);}
 const good=names.map(n=>n+" (__main__.CurrentFullSourceFixtures."+n+") ... ok").join("\n")+"\n\n----------------------------------------------------------------------\nRan 14 tests in 0.041s\n\nOK\n";
 model("fourteen complete current names",good,true);
 model("older unittest scope spelling",good.replaceAll(/\.test_[A-Za-z0-9_]+\)/g,")"),true);
 model("one missing result",good.replace(good.split("\n")[0]+"\n",""),false);
 model("duplicate result",good.replace(names[13],names[0]),false);
 model("wrong count",good.replace("Ran 14","Ran 15"),false);
 model("skipped case",good.replace("... ok","... skipped 'fixture'"),false);
 model("error case",good.replace("... ok","... ERROR"),false);
 model("failure case",good.replace("... ok","... FAIL"),false);
 model("expected failure",good.replace("... ok","... expected failure"),false);
 model("unexpected success",good.replace("... ok","... unexpected success"),false);
 model("different class",good.replace("__main__.CurrentFullSourceFixtures","other.CurrentFullSourceFixtures"),false);
 model("duplicate terminal count",good.replace("Ran 14 tests in 0.041s","Ran 14 tests in 0.041s\nRan 14 tests in 0.041s"),false);
 model("missing terminal OK",good.replace(/OK\n$/,""),false);
 model("qualified skipped terminal",good.replace(/OK\n$/,"OK (skipped=1)\n"),false);
 model("fake result only in unrelated stdout","",false);
 const calls={bootstrap:8,four_source_reads:4,claim:{producer_ref:1,custody404:1,blob_create_read:2,tree_create_read:2,commit_create_read:2,ref_create_read:2},publication:{two_current_refs:2,eight_blob_creates:8,tree_create_read:2,commit_create_read:2,ref_update_read:2,eight_whole_blob_readbacks:8}};
 const sum=v=>typeof v==="number"?v:Object.values(v).reduce((n,x)=>n+sum(x),0);
 need(sum(calls)===46&&sum(calls)<=48,"complete fixed successful route uses46 ordinary Git calls under48");
 need(X.templates.SOURCE.status===null&&X.templates.INPUT.status===null&&X.templates.AUTHORITY.status===null,"all actual approval/status fields unissued");
 need(X.templates.SOURCE.independent_review===null&&X.templates.INPUT.parent_actual_review===null&&X.templates.AUTHORITY.issued_at===null&&X.templates.AUTHORITY.expires_at===null,"no invented reviews/parent grant/window");
 need(X.templates.AUTHORITY.ownership.assembly.fence===26&&X.templates.AUTHORITY.ownership.transport.fence===28,"current future control fence selectors");
 need(Object.values(X.templates.AUTHORITY.ownership).every(x=>x.owner_agent===null&&x.active===null&&x.complete_original_evidence===null),"genuine ownership evidence remains unissued");
 need(X.contract.pending.actual_14_fixture_results===null&&X.contract.pending.actual_controller===null&&X.contract.actual_author_executions.Python===0,"no actual runtime credit");
 return {schema:"p196.final11.fixture-producer.author-source-evidence.v1",status:"PASS_STATIC_SOURCE_ONLY",checks,qualified_JS_models:models,call_budget_derivation:calls,counts:{checks:checks.length,models:models.length,Python_executions:0,fixture_executions:0,original_Actions_requests:0,ref_writes:0},qualification:"Source and qualified JavaScript models only. No Python parser/compiler or the14 fixtures have run. Root independent SOURCE/actual review and a genuine new runtime are required."};
};