(function VerifySeventhPrepare03InstallationBinding(input,H,G){
 const checks=[]; const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,pass,details=null)=>checks.push({name,pass:pass===true,...(details===null?{}:{details})});
 const texts=input.texts, driver=texts[input.pins.driver], outer=JSON.parse(texts[input.pins.outer]), plan=JSON.parse(texts[input.pins.plan]), api=JSON.parse(texts[input.pins.api]);
 for(const [role,sha] of Object.entries(input.pins))ck("complete immutable "+role,G.textPin(texts[sha]).git_blob===sha);
 const prefix="SOURCE_CONTROL_BINDINGS = ",start=driver.indexOf(prefix),end=driver.indexOf("\n\n",start);
 const bindings=JSON.parse(driver.slice(start+prefix.length,end));
 ck("exact one installation constant",start>=0&&driver.indexOf(prefix,start+prefix.length)<0);
 ck("driver agrees with current outer installation list",same(bindings,outer.staging.source_control_bindings));
 ck("nine complete installation records",bindings.length===9&&plan.phase_nine_seventh_carry625_staging.source_control_installations.length===9);
 const old=plan.phase_nine_seventh_carry625_staging.source_control_installations;
 ck("only field at index6 differs",old.every((r,i)=>i===6?same({...r,control_path:bindings[i].control_path},bindings[i]):same(r,bindings[i])));
 ck("selected current path prepare03",bindings[6].control_path===input.expected_current_path);
 ck("frozen plan path remains prepare02",old[6].control_path===input.expected_historical_path);
 ck("source-plan installation equality is false",!same(old,bindings));
 ck("API still describes historical installation list",same(api.source_control_bindings,old));
 const guard='stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS';
 ck("exact unchanged runtime equality is present",driver.includes(guard));
 const build=api.functions.find(x=>x.name==="build_actual_specification").after.text;
 ck("build function reads frozen plan without replacing installations",build.includes('plan = read_json(regular(bundle, "proof_plan.json"))')&&build.includes("return bundle, plan")&&!build.includes("source_control_installations")&&!build.includes("SOURCE_CONTROL_BINDINGS"));
 ck("all nine installed source digests and target paths remain identical",old.every((r,i)=>r.path===bindings[i].path&&r.sha256===bindings[i].sha256&&r.bytes===bindings[i].bytes&&r.role===bindings[i].role));
 const pass=checks.every(x=>x.pass);
 return{schema:"p196.e8.seventh-prepare03-current-installation-guard-blocker.v1",status:pass?"CONFIRMED_STATIC_CONTROL_GUARD_BLOCKER":"INDETERMINATE_REVIEW_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,guard,witness:{index:6,plan:old[6],driver:bindings[6],api:api.source_control_bindings[6]},source_unchanged:true,observed_native_failure:false,qualification:"This is a static contradiction in the selected preparation guard, not a newly executed failure. The prior evidence-order repair remains valid. No source proof or accepted prerequisite needs modification.",actions:{runtime:0,compiler:0,originals:0,logs:0,opaque_reads:0,LOCAL_GET:0,refs:0}};
})
