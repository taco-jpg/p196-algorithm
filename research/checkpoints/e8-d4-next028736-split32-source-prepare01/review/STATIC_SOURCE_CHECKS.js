function verifyStatic() {
 const P="d4next028736prep:",S="d4next028736source:",pin=eval(load("second03recover:pin_source"));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const same=(a,b)=>eq(canon(a),canon(b)),checks=[],ok=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const cp=load(P+"config"),st=load(P+"new_staging"),plan=load(P+"proof_plan"),outer=load(P+"outer_plan"),driver=load(P+"driver"),wf=load(P+"workflow"),stat=load(P+"static");
 const old=load(P+"baseline_constants").values,d=load(S+"dependencies").value,packet=load(S+"packet").value,contract=load(S+"contract").value;
 const constants=eval("("+load("phase8preppeersix:constant_extract_source")+")")(driver.text);
 ok("Same61 unique column-zero globals",Object.keys(constants.values).length===61&&new Set([...driver.text.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)].map(x=>x[1])).size===61);
 for(const [name,value] of Object.entries(old)){
  const expected=Object.hasOwn(load(P+"constant_values_changed"),name)?load(P+"constant_values_changed")[name]:value;
  ok("Complete global binding "+name,same(constants.values[name],expected));
 }
 const lexical=eval("("+load("d4next512result:lexical_source")+")")(driver.text);store(P+"lexical_check",lexical);
 ok("Complete Python delimiter lexical check",lexical.balanced===true||lexical.pass===true||lexical.ok===true,lexical);
 const defs=eval("("+load("d4next512result:declarations_source")+")")(driver.text);
 ok("All41 original function names",eq(defs.map(x=>x.name),load(P+"baseline_functions").map(x=>x.name)));
 for(const f of load(P+"baseline_functions"))ok("Function declaration reviewed "+f.name,load(P+"changed_functions").includes(f.name)||defs.find(x=>x.name===f.name).text===f.text);
 for(const name of ["restore","original_recovered","first_attempt","resource_limits","limited_source_command","source_maintenance","reuse_maintenance_tests"])
  ok("Unchanged substantive original function "+name,defs.find(x=>x.name===name).text===load(P+"baseline_functions").find(x=>x.name===name).text);
 for(const key of ["helpers","artifacts","source","original_intake","accepted_input","limits"])ok("Outer original "+key,same(outer.value[key],load(P+"baseline_outer_plan").value[key]));
 ok("Outer exact staging",same(outer.value.staging,st));ok("Outer runner exact",outer.value.runner.sha256===driver.sha256&&outer.value.runner.bytes===driver.bytes);
 ok("Actual646 complete map exact",load(P+"original646_map").sha256===old.ACCEPTED.modules_sha256&&Object.keys(load(P+"original646_map").value).length===646);
 const map=load(P+"original646_map").value;
 for(const [name,record] of Object.entries(d.exact_accepted_records))ok("Full original203 record "+name,same(map[name],record));
 ok("Exactly203 required external modules",d.required_accepted_modules.length===203&&same(d.required_accepted_modules,st.required_project_dependency_names));
 ok("Target order exact20",st.target_order.length===20&&same(st.target_order,packet.source_files.map(x=>x.module)));
 for(const file of packet.source_files){
  const body=load(S+"source:"+file.module),target=st.source_modules[file.module];
  ok("Source unchanged "+file.module,body.sha256===file.sha256&&body.bytes===file.bytes&&body.git_blob===file.git_blob);
  ok("Target descriptor exact "+file.module,same(target,d.targets.find(x=>x.module===file.module)));
  ok("No accepted target "+file.module,!Object.hasOwn(map,file.module));
  ok("Target source public body bound "+file.module,target.path===file.source_plan_path&&target.endpoints.length===1&&target.endpoints[0]===file.endpoint);
 }
 ok("Same16 internal edges",st.same_cohort_edges.length===16&&same(st.same_cohort_edges,d.same_cohort_edges));
 ok("Same exact new scope",same(plan.value.scope,load(P+"new_scope")));
 ok("Complete new source stage",same(plan.value.d4_next028736_split32_staging,st.source_stage)&&!Object.hasOwn(plan.value,"d4_next028224_split32_staging"));
 ok("Correct both original203 descriptor locations",same(st.original203_binding,st.source_stage.original203_binding));
 ok("Original465 evidence prefix preserved",same(plan.value.evidence.slice(0,465),load(P+"baseline_proof_plan").value.evidence.slice(0,465)));
 ok("Exact520 evidence",plan.value.evidence.length===520);
 ok("Closed73 bundle members",stat.value.bundle_files.length===73&&st.original_bundle_members===73);
 ok("All52 evidence copies present",st.evidence_copies.length===52);
 ok("Exactly76 fresh writes",driver.text.includes('== 76, "Exact fresh write scope differs"'));
 ok("Strict integer-zero source guard",driver.text.includes('type(packet["accepted_proofs_repeated"]) is int and packet["accepted_proofs_repeated"] == 0'));
 ok("Actual source contract fields consumed",driver.text.includes('contract["source_bindings"] == STAGING["source_files"]')&&same(contract.source_bindings,st.source_files));
 ok("Fresh source/no overwrite guard unchanged",driver.text.includes('all(not os.path.lexists(c["source_repo"] / relative(path)) for path, _ in prepared)'));
 ok("No666 or676 synthesis",st.source_stage.actual651_or666_or676_created===false&&contract.canonical_map===null);
 for(const asset of load(P+"bundle_assets")){
  const body=load(asset.body_store);
  ok("Complete input "+asset.bundle_path,body&&body.git_blob===asset.git_blob&&body.sha256===asset.sha256&&body.bytes===asset.bytes&&same(pin(body.text),{git_blob:asset.git_blob,sha256:asset.sha256,bytes:asset.bytes}));
 }
 const protectedPlanKeys=Object.keys(load(P+"baseline_proof_plan").value).filter(k=>!["branch","target_order","modules","evidence","scope","d4_next028224_split32_staging"].includes(k));
 for(const key of protectedPlanKeys)ok("Unchanged proof-plan original field "+key,same(plan.value[key],load(P+"baseline_proof_plan").value[key]));
 ok("New result/helper identities unchanged",plan.value.required_result_intake.sha256===old.RESULT_INTAKE&&plan.value.runner_sha256===old.NEW_GATE);
 ok("New first-attempt branch/workflow exact",wf.text.includes("branches: ["+cp.branch+"]")&&wf.text.includes("github.ref == 'refs/heads/"+cp.branch+"'"));
 ok("Original job/phase budgets unchanged",wf.text.match(/timeout-minutes: \d+/g).join("|")===load(P+"baseline_workflow").text.match(/timeout-minutes: \d+/g).join("|"));
 ok("Original action immutable versions exact",wf.text.match(/uses: .+/g).join("|")===load(P+"baseline_workflow").text.match(/uses: .+/g).join("|"));
 ok("Original1260s phase budgets exact",(wf.text.match(/1260s/g)||[]).length===(load(P+"baseline_workflow").text.match(/1260s/g)||[]).length);
 ok("Exact128 sparse inputs",load(P+"sparse_paths").length===128&&new Set(load(P+"sparse_paths")).size===128);
 ok("All47 inherited inputs exact metadata",load(P+"inherited_sparse_checks").length===47&&load(P+"inherited_sparse_checks").every(x=>x.pass!==false));
 ok("All future actual outputs remain null",["new_source_freeze","new_native_object","new_intake"].every(k=>st.source_stage[k]===null));
 store(P+"static_checks_rows",checks);return {pass:true,count:checks.length,lexical,source_helper_runtime_calls:0};
}
