function validateNative654Primary(old,templates,funcs,numbers){
 const checks=[],numeric=[];const ck=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const allowed=new Map([["695","700"],["362","367"],["724","734"],["30","29"],["195","189"],["297440013","304191108"],["1297076255","1307091228"],["2222041710","2238807778"]]);
 for(const file of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]){const a=numbers(old[file]),b=numbers(templates[file]);ck("Numeric token count "+file,a.length===b.length);for(let i=0;i<a.length;i++){const literal=a[i].token===b[i].token;ck("Numeric token "+file+" "+i,literal||allowed.get(a[i].token)===b[i].token);numeric.push({file,ordinal:i,changed:!literal,before:a[i],after:b[i]});}}
 ck("29 complete functions",funcs.length===29);ck("22 literal full functions",funcs.filter(x=>x.literal).length===22);ck("Strict verifier literal",funcs.find(x=>x.name==="verify_success").literal);
 const crc=numeric.filter(x=>x.before.token==="32"&&/crc32|CRC|\*\*32/.test(x.before.context));ck("All three CRC32 widths literal",crc.length===3&&crc.every(x=>!x.changed));
 const run=templates["run_new_targets.py"],rest=templates["restore_runtime36.py"],wf=templates["workflow.template.yml.txt"],compact=run.replace(/\s+/g," ");
 for(const [name,ok] of [
 ["Full batch exact367 reachability",run.includes('require(reachable == emitted, "Selected367 is not the exact29-target accepted closure")')],
 ["Zero provider difference",run.includes('len(set(origins) - selected) == 0')],
 ["734 staged proof files",run.includes('len(actual_staged) == 734')],
 ["Both terminal29 labels",run.includes("Incomplete29-target originals")&&run.includes("PASS_29_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING")],
 ["189 exact audits",run.includes("== 189")],
 ["Provider receipt transport ID derivation",rest.includes('rec["transport_artifact_id"] = provider["receipt_expected"]["artifact_id"]')],
 ["Runtime/provider artifact ID join",compact.includes('runtime["transport_artifact_id"] == plan["providers"][0]["receipt_expected"]["artifact_id"]')],
 ["Runtime/provider artifact hash join",compact.includes('runtime["transport_artifact_sha256"] == plan["providers"][0]["receipt_expected"]["actual_zip_sha256"]')],
 ["One pending plan digest per Python",["run_new_targets.py","restore_runtime36.py"].every(f=>templates[f].split("__NATIVE654_PLAN_SHA_PENDING_FINAL_BINDINGS__").length===2)],
 ["Five current Copy367 work-child occurrences",(wf.match(/p196_native654_original652_copy367/g)||[]).length===5],
 ["No old Copy362 current work labels",!wf.includes("copy362")&&!wf.includes("exact362")],
 ["Current367 displayed pair count",wf.includes("Copy the exact367 saved pairs")],
 ["Six workflow steps",(wf.match(/^      - name:/gm)||[]).length===6],
 ["One provider command",(wf.match(/python3 -I "\$packet\/copy_original652_selected367.py"/g)||[]).length===1],
 ["One enclosing ZIP exclusion",(wf.match(/^            !/gm)||[]).length===1&&wf.includes("P196_Original652_52171748365.zip")],
 ["One new exact branch",new Set([...wf.matchAll(/ci\/ffba-middle-fifteen-native654-20261223/g)].map(m=>m[0])).size===1&&wf.includes("github.run_attempt == 1")],
 ["No old executable provider identifiers",![run,rest,templates["validate_static.py"],wf].some(t=>/original651|Original651|ORIGINAL651|copy651|selected362|Selected362|SELECTED362|all362|core695/.test(t))]
 ])ck(name,ok);
 return{schema:"p196-native654-primary-static-results/v1",status:"PASS",checks,checks_count:checks.length,numeric_tokens:numeric.length,numeric_changes:numeric.filter(x=>x.changed).length,numeric_comparison:numeric,crc32_widths:crc.length,subject_execution:false};
}