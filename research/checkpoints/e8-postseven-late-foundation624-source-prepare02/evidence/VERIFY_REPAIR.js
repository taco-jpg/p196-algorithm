(function verifyRepair(I,R,A,G,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b))}),ck=(name,x)=>checks.push({name,pass:!!x});
const rename=s=>s.replaceAll("e8-postseven-late-foundation624-source-prepare01","e8-postseven-late-foundation624-source-prepare02").replaceAll("e8_postseven_late_foundation624_source_prepare01_v1","e8_postseven_late_foundation624_source_prepare02_v1").replaceAll("postseven_late_foundation62401","postseven_late_foundation62402").replaceAll("e8-native-source/e8-postseven-late-foundation624-01","e8-native-source/e8-postseven-late-foundation624-02");
for(const[k,x]of Object.entries(I))eq("complete input "+k,G.textPin(x.text),x.pin);
for(const k of ["driver","outer","proof","static","workflow","checkout"])eq("complete current "+k,G.textPin(R[k].text),R[k].pin);
eq("source hypotheses unchanged",R.proof.value.modules,I.proof.value.modules);
eq("target order unchanged",R.proof.value.target_order,I.proof.value.target_order);
eq("runtime unchanged",R.proof.value.runtime,I.proof.value.runtime);eq("proof limits unchanged",R.proof.value.limits,I.proof.value.limits);
eq("input map unchanged",R.proof.value.native_input,I.proof.value.native_input);
eq("future result intake unchanged",R.proof.value.required_result_intake,I.proof.value.required_result_intake);
eq("original evidence dictionaries preserved",R.proof.value.evidence.slice(0,465),I.proof.value.evidence.slice(0,465));
eq("all evidence is only path-versioned",R.proof.value.evidence,JSON.parse(rename(JSON.stringify(I.proof.value.evidence))));
eq("all original support records retained",R.proof.value.support_files.slice(0,28),I.proof.value.support_files);
eq("one required historical support added",R.proof.value.support_files.slice(28),[{path:R.historical.path,sha256:R.historical.sha256,bytes:R.historical.bytes}]);
eq("exact unchanged historical provider",I.historical.pin.git_blob,"c45838dcea434ff52728e78acfd5a5039999550d");
for(const s of ['HISTORICAL_AFTER622_FILENAME = "intake_after_scalar_moving622_c458_history.py"','HISTORICAL_AFTER622_SHA = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"','HISTORICAL_AFTER622_BYTES = 78898','assert path.is_file() and not path.is_symlink()','assert path.stat().st_size == HISTORICAL_AFTER622_BYTES','assert sha(path) == HISTORICAL_AFTER622_SHA'])ck("unchanged loader guard "+s,I.current.text.includes(s));
eq("eight installed controls",R.outer.value.staging.source_control_bindings.length,8);
eq("proof/runtime full helper binding",R.proof.value.postseven_late_foundation624_staging.source_control_installations,R.outer.value.staging.source_control_bindings);
eq("fixed write counts",[R.outer.value.staging.fresh_data_write_count,R.outer.value.staging.fresh_write_count,R.proof.value.support_files.length],[24,32,29]);
eq("unchanged restoration algorithm",R.outer.value.helpers.delta_content.sha256,I.outer.value.helpers.delta_content.sha256);
eq("unchanged validator",R.outer.value.original_intake.controller_sha256,I.outer.value.original_intake.controller_sha256);
eq("source bundle files",R.static.value.bundle_file_count,21);
for(const row of R.static.value.bundle_files.filter(x=>x.path!=="bundle/proof_plan.json"))eq("unchanged bundle body "+row.path,row,I.static.value.bundle_files.find(y=>y.path===row.path));
eq("proofplan in static",R.static.value.bundle_files.find(x=>x.path==="bundle/proof_plan.json"),{path:"bundle/proof_plan.json",sha256:R.proof.pin.sha256,bytes:R.proof.pin.bytes});
eq("static in runtime",R.outer.value.staging.static_inputs.sha256,R.static.pin.sha256);eq("proofplan in runtime",R.outer.value.staging.proof_plan.sha256,R.proof.pin.sha256);
eq("actual 125 selectors",R.paths.length,125);eq("one new historical selector",R.paths.filter(x=>!I.checkout.value.exact_paths.map(rename).includes(x)),[R.historical.control_path]);
eq("whole selector set",R.checkout.value.exact_paths,R.paths);
eq("125 distinct physical bindings",new Set([...R.checkout.value.inherited,...R.checkout.value.graft,...R.checkout.value.current].map(x=>x.path)).size,125);
eq("34 current leaves",R.checkout.value.current.length,34);
ck("workflow helper fetched",R.workflow.text.includes("            /"+R.historical.control_path+"\n"));
ck("fallback retains historical helper",R.workflow.text.includes("/e8-postseven-late-foundation624-checkout/"+R.historical.path+"\n"));
ck("new firstref only",R.workflow.text.includes("branches: ["+R.config.branch+"]")&&R.workflow.text.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"));
ck("exact new runner hash",R.workflow.text.includes(R.outer.pin.sha256)&&R.outer.value.runner.sha256===R.driver.pin.sha256);
const current=A.full_function_sources.find(x=>x.role==="current_prepare02_driver"),prior=A.full_function_sources.find(x=>x.role==="observed_failed_prepare01_driver");
eq("42 exact signatures",current.declarations.length,42);for(const d of current.declarations){const old=prior.declarations.find(x=>x.name===d.name);eq("signature "+d.name,d.header,old.header);eq("complete definition "+d.name,R.driver.text.slice(d.start_utf16,d.end_utf16),d.definition);eq("complete definition hash "+d.name,G.textPin(d.definition),d.definition_pin);}
eq("only two function bodies changed",A.driver_comparison.filter(x=>!x.body_unchanged).map(x=>x.name),["common","prepare"]);
for(const n of ["install_input_controls","original_recovered","intake_plan","restore","validate_primitive_plan","freeze","resource_limits","command","first_attempt"])eq("unchanged operational function "+n,current.declarations.find(x=>x.name===n).definition,prior.declarations.find(x=>x.name===n).definition);
const provider=A.full_function_sources.find(x=>x.role==="unchanged_required_historical_c458");
eq("complete historical provider",provider.source,I.historical.pin);for(const d of provider.declarations){eq("historical header "+d.name,I.historical.text.slice(d.start_utf16,d.header_end_utf16),d.header);eq("historical body "+d.name,I.historical.text.slice(d.start_utf16,d.end_utf16),d.definition);}
eq("no prior ref repeated",R.config.branch,"research/e8-postseven-late-foundation624-source-prepare02");
let back=R.driver.text;for(const op of [...R.inverse.operations].reverse())for(const p of [...op.new_positions].reverse()){eq("inverse region "+op.label+" "+p,back.slice(p,p+op.after.length),op.after);back=back.slice(0,p)+op.before+back.slice(p+op.after.length);}
eq("complete reverse to observed01",back,I.driver.text);
eq("future source fields remain null",Object.values(A.null_future).every(x=>x===null),true);
return {schema:"e8-postseven-late-prepare02-author-static-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_REPAIR_UNRUN":"FAIL",checks,count:checks.length,failed:checks.filter(x=>!x.pass),compiler_calls:0,proof_acceptance:0};
})
