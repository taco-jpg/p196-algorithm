return function checkSource(H,R,S,F){
 const checks=[],need=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);},equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=x=>H.pin(x);
 const expectedOld={controller:"8a3c32756422fc6e64d72e95c3859862bedf3d34",spec:"35a94484deaad48e143c3094e8828d42c15fa99d",tests:"e4653eb564bdf1165cb7f3ad1be753d963754cac",runtime:"0e343b4d9244d08e72e60926d60703e6f84d00ae",root:"ba1c1fe548d02f55fb5adb310b3c7f243e1d41c0"};
 for(const [name,key]of[["controller","before/controller.py"],["spec","before/spec.json"],["tests","before/tests.py"],["runtime","before/runtime-SOURCE.json"],["root","before/Root-SOURCE.json"]])need(p(F[key]).git_blob===expectedOld[name],"EXACT_CURRENT_PREDECESSOR:"+name);
 const oldSpec=JSON.parse(F["before/spec.json"]),newSpec=JSON.parse(F["current/spec.json"]),oldView=JSON.parse(F["before/runtime-SOURCE.json"]),root=JSON.parse(F["before/Root-SOURCE.json"]);
 need(equal(root.source,p(F["before/runtime-SOURCE.json"]))&&root.status==="ACCEPTED_SOURCE_ONLY_PENDING_OWNED_EXECUTION_AND_ACTUAL_GATES","GENUINE_PREDECESSOR_SOURCE_JOIN");
 need(S.schema==="p196.ledger-append.runtime.SOURCE.v1"&&S.repair_kind==="explicit-complete-object-hydration-after-actual-baseline-refusal","DIRECT_CONSUMABLE_CURRENT_SCHEMA");
 need(S.current_Python===null&&S.current_runtime===null&&S.current_candidate===null&&S.canonical_gates===null&&S.native_acceptance===null&&S.authority===null,"NO_NEW_EXECUTION_OR_AUTHORITY_CREDIT");
 need(equal(S.genuine_recovery_DATA,p(F["Root-recovery-DATA.json"]))&&S.genuine_recovery_DATA.git_blob==="c9c8483e3dfd389a677238968367e42fca2822c3","CURRENT_GENUINE_RECOVERY_DATA");
 const reconstructed=JSON.parse(JSON.stringify(oldSpec));reconstructed.wrapper_case_count=29;reconstructed.wrapper_cases=newSpec.wrapper_cases;
 need(equal(reconstructed,newSpec),"ONLY_SPEC_CASE_COUNT_AND_NAMES_CHANGE");
 need(equal(oldSpec.limits,newSpec.limits)&&newSpec.limits.required_commits===15&&newSpec.limits.phase_seconds===1200,"ALL_RESOURCE_LIMITS_LITERAL");
 const selected=JSON.parse(JSON.stringify(oldView.bundle_files));
 selected["runtime-spec.json"]=p(F["current/spec.json"]);selected["integration_controller.py"]=p(F["current/controller.py"]);selected["test_integration_controller.py"]=p(F["current/tests.py"]);
 need(equal(selected,S.bundle_files)&&Object.keys(selected).length===41,"EXACT41_CURRENT_DELIVERY_FILES");
 for(const name of Object.keys(selected))if(!["runtime-spec.json","integration_controller.py","test_integration_controller.py"].includes(name))need(equal(selected[name],oldView.bundle_files[name]),"LITERAL_DEPENDENCY_PIN:"+name);
 need(equal(S.required_actual_cases,{append:22,wrapper:29,metadata:31,guard:12,total:94}),"EXACT94_PENDING_CASES");
 need(S.bootstrap.git_blob==="e3fb9c330fb415c9580ec53b53c10109c322afd3"&&equal(S.bootstrap,p(F["literal/bootstrap.py"])),"LITERAL_BOOTSTRAP");
 need(S.renderer.git_blob==="bcda05f6446c2c9bf4e0479ca323f70dde47959b"&&equal(S.renderer,p(F["literal/render.js"])),"LITERAL_RENDERER");
 for(const text of ["CAP = 25165824","BUDGET = 67108864","MAX_GETS = 47","0 < len(files) <= 41","p196.ledger-append.runtime.SOURCE.v1"])need(F["literal/bootstrap.py"].includes(text),"UNCHANGED_BOOTSTRAP_CONTRACT:"+text);
 const edits=JSON.parse(F["proof/exact-edits.json"]);let made=F["before/controller.py"];
 need(edits.production.length===4,"FOUR_EXPLICIT_PRODUCTION_EDITS");
 for(const e of edits.production){need(made.split(e.before).length===2,"UNIQUE_PRODUCTION_BEFOREIMAGE:"+e.name);made=made.replace(e.before,e.after);}
 made=made.replace(/^SPEC_PIN = \{.*\}$/m,"SPEC_PIN = "+JSON.stringify(p(F["current/spec.json"])));
 need(made===F["current/controller.py"],"WHOLE_PRODUCTION_DERIVATION");
 const A=R(F["before/controller.py"]),B=R(F["current/controller.py"]),changed=["hydration_filter","Runtime.required_objects","Runtime.hydrate_isolated_baseline","Runtime.hydrate_isolated_metadata_target"];
 need(equal(Object.keys(A),Object.keys(B))&&Object.keys(A).length===62,"SAME62_PRODUCTION_FUNCTION_DOMAIN");
 for(const name of Object.keys(A))if(!changed.includes(name))need(A[name].body===B[name].body,"LITERAL_PRODUCTION_FUNCTION:"+name);
 const h=B.hydration_filter.body,r=B["Runtime.required_objects"].body,ib=B["Runtime.hydrate_isolated_baseline"].body,im=B["Runtime.hydrate_isolated_metadata_target"].body;
 need(h.replace('return ["--no-filter"]',"return []")===A.hydration_filter.body,"ONLY_FULL_ROLE_FILTER_RESET");
 need(h.includes('return ["--filter=blob:none"]')&&h.includes('return ["--filter=blob:limit=131072"]'),"PARTIAL_ROLE_FILTERS_LITERAL");
 need(!r.includes('"probe-"')&&r.includes('["fetch", "--no-tags", "--no-recurse-submodules", "--depth=1", "--refetch"]')&&r.includes('hydration_filter(name) + [remote, expected["commit"]], network=True, seconds=1200)'),"UNCONDITIONAL_EXACT_COMMIT_REFETCH");
 need(ib.includes('"--refetch", "--no-filter", remote, baseline["commit"]')&&im.includes('"--depth=1","--refetch","--filter=blob:limit=131072"'),"BOTH_ISOLATED_REHYDRATION_PATHS");
 for(const predicate of ["REQUIRED_COMMIT_OBJECT_HASH","REQUIRED_COMMIT_ROOT","COMPLETE_REQUIRED_TREE","REQUIRED_BASELINE_OBJECT_DOMAIN","ALL_REQUIRED_BASELINE_BLOBS_PRESENT","EXACT_CLEAN_INPUT_CHECKOUT"])need(r.includes('"'+predicate+'"'),"RETAINED_FINAL_PREDICATE:"+predicate);
 need(B.clean_environment.body===A.clean_environment.body&&B.clean_environment.body.includes('"GIT_NO_LAZY_FETCH": "1"'),"LAZY_FETCH_REMAINS_DISABLED");
 need(B["Runtime.proc"].body===A["Runtime.proc"].body&&B["Runtime.proc"].body.includes('self.phase_number <= 130'),"EXACT130_PROCESS_CAP");
 need(B.hydration_domain.body===A.hydration_domain.body,"REQUIRED_BLOB_DOMAIN_LITERAL");
 need(B["Runtime.required_objects"].body.slice(B["Runtime.required_objects"].body.indexOf('            _, commit_raw'))===A["Runtime.required_objects"].body.slice(A["Runtime.required_objects"].body.indexOf('            _, commit_raw')),"WHOLE_POST_FETCH_COMMIT_TREE_BATCH_LOGIC_LITERAL");
 let madeTests=F["before/tests.py"];for(const e of edits.tests){need(madeTests.split(e.before).length===2,"UNIQUE_TEST_BEFOREIMAGE:"+e.name);madeTests=madeTests.replace(e.before,e.after);}
 need(madeTests===F["current/tests.py"],"WHOLE_TEST_DERIVATION");
 const TA=R(F["before/tests.py"]),TB=R(F["current/tests.py"]),oldNames=Object.keys(TA).filter(n=>/^BoundaryCases\.test[^.]+$/.test(n)),newNames=Object.keys(TB).filter(n=>/^BoundaryCases\.test[^.]+$/.test(n));
 need(oldNames.length===23&&newNames.length===29,"SIX_ADDED_OWNED_CASES");
 for(const name of oldNames)if(!name.startsWith("BoundaryCases.test21_"))need(TA[name].body===TB[name].body,"LITERAL_OLD_TEST:"+name);
 const n21=oldNames.find(n=>n.startsWith("BoundaryCases.test21_"));
 need(TB[n21].body.replace('C.hydration_filter("baseline"), ["--no-filter"]','C.hydration_filter("baseline"), []').replace('C.hydration_filter("target"), ["--no-filter"]','C.hydration_filter("target"), []')===TA[n21].body,"TWO_EXPECTATION_ONLY_TEST21_CHANGES");
 need(equal(newSpec.wrapper_cases,newNames.map(n=>n.split(".")[1]))&&new Set(newSpec.wrapper_cases).size===29,"EXACT_CURRENT_METHOD_SELECTION");
 for(const n of ["test24_present_commits_are_rehydrated_before_blob_custody","test25_missing_or_malformed_complete_batches_still_refuse","test26_real_git_inherited_filter_on_new_baseline_is_overridden","test27_real_git_present_partial_commit_is_fully_refetched","test28_isolated_baseline_and_metadata_fetches_force_rehydration","test29_full_fifteen_commit_domain_uses_sixty_three_phases"])need(newSpec.wrapper_cases.includes(n),"REQUIRED_REGRESSION_CASE:"+n);
 const fixture=TB.local_partial_clone_fixture.body;
 for(const text of ['remote.as_uri()','"protocol.allow=never"','"protocol.file.allow=always"','"protocol.https.allow=never"','"protocol.http.allow=never"','"GIT_NO_LAZY_FETCH"','timeout=10','count,36','"remote."+url+".partialclonefilter","blob:none"','"--refetch"','C.hydration_filter("baseline")','blob+" missing\\n"'])need(fixture.includes(text),"BOUNDED_REAL_GIT_FIXTURE:"+text);
 need(4*15+3===63&&5*15+3===78&&63<78,"REQUIRED_HYDRATION_PHASE_BOUND_DECREASES");
 const modelFilter=n=>n==="source-base"||/^stage-[0-9]{2}$/.test(n)?["--filter=blob:none"]:/^metadata-stage-[0-9]{2}$/.test(n)?["--filter=blob:limit=131072"]:n==="target"||n==="baseline"?["--no-filter"]:(()=>{throw Error("EXACT_HYDRATION_ROLE");})();
 const models=[];
 for(const [name,want]of[["target",["--no-filter"]],["baseline",["--no-filter"]],["source-base",["--filter=blob:none"]],["stage-08",["--filter=blob:none"]],["metadata-stage-03",["--filter=blob:limit=131072"]]]){need(equal(modelFilter(name),want),"QUALIFIED_JS_ROLE_MODEL:"+name);models.push({name,pass:true,scope:"Finite JS source model; not Python or Git execution."});}
 let refused=false;try{modelFilter("unselected");}catch(e){refused=e.message==="EXACT_HYDRATION_ROLE";}need(refused,"QUALIFIED_JS_UNKNOWN_ROLE_REFUSAL");models.push({name:"unknown-role-refusal",pass:refused,scope:"Finite JS source model; not Python or Git execution."});
 return {schema:"p196.baseline-hydration.SOURCE.check.v1",status:"PASS_SOURCE_ONLY_CURRENT94_UNRUN",source_conditions:checks.length,checks,
 literal_production_functions:58,changed_production_functions:changed,literal_old_tests:22,expectation_adjusted_old_tests:1,added_tests:6,
 required_actual_cases:S.required_actual_cases,qualified_JS_models:models,required_commit_limit:15,phase_cap:130,required_hydration_max_phases_before:78,required_hydration_max_phases_after:63,current_Python:null,current_Git_fixture_outcomes:null,current_runtime:null,candidate:null,native_acceptance:null};
};