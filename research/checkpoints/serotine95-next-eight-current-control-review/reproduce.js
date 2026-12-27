function reproduceControl(files,texts) {
 const parse=n=>JSON.parse(files[n]);
 const refs=parse("INPUT_REFERENCES.json").references,meta=parse("INPUT_METADATA.json");
 const H=new Function(files["hash_runtime.js"]+";return H;")();
 for(const[k,p]of Object.entries(refs)){const got=H(texts[k]);for(const f of ["bytes","sha256","git_blob"])if(got[f]!==p[f])throw Error("Input binding mismatch: "+k+" / "+f);}
 const blocks=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+).*$/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));};
 const current=blocks(texts.current_controller),header=texts.current_controller.slice(0,texts.current_controller.indexOf(current.sha));
 const literal=n=>JSON.parse(header.match(new RegExp("^"+n+"=([\\s\\S]*?)(?=\\n[A-Z_][A-Z0-9_]*=|$(?![\\s\\S]))","m"))[1].trim());
 const names=["EXPECTED_MODULES","EXPECTED_ENDPOINTS","EXPECTED_BASE_MODULES","EXPECTED_EXTRA_MODULES","EXPECTED_EXISTING_FOUR_MODULES","EXPECTED_RECEIVED_SIX_MODULES","EXPECTED_BASE104_MODULES","EXPECTED_HISTORY6_MODULES","EXPECTED_UNION110_MODULES","EXPECTED_RECEIVED174_MODULES","EXPECTED_UNION111_MODULES","EXPECTED_HISTORY3_MODULES","EXPECTED_OLD_MODULES","INPUT_PINS","CONTROL_FILES","EXECUTABLE_INPUT_FILES"];
 const deltaInput={delta:JSON.parse(texts.delta),functions:JSON.parse(texts.functions),baseline:{controller:texts.baseline_controller,reader:texts.baseline_reader,workflow:texts.baseline_workflow},current:{controller:texts.current_controller,reader:texts.current_reader,workflow:texts.current_workflow}};
 const bindingInput={...meta,globals:Object.fromEntries(names.map(n=>[n,literal(n)])),bindFunction:current.bind_control_review,contract:JSON.parse(texts.current_contract),originalContract:JSON.parse(texts.original_contract),scope:JSON.parse(texts.scope),unions:Object.fromEntries([104,110,111,114].map(n=>[n,JSON.parse(texts["union"+n])])),runtimeTargets:JSON.parse(texts.runtime_targets),fullTypes:JSON.parse(texts.full_types),cacheBinding:JSON.parse(texts.cache_binding),currentBodies:{"prepare_next_history_gate.py":texts.current_controller,"git_origin_cache.py":texts.current_reader,"research-serotine95-next-history.yml.txt":texts.current_workflow,"ORIGIN_CACHE_BINDING.json":texts.cache_binding,"source_review_contract.py":texts.source_adapter}};
 const delta=new Function(files["check_delta.js"]+";return checkDelta;")()(deltaInput,H);
 const bindings=new Function(files["check_bindings.js"]+";return checkBindings;")()(bindingInput,H);
 if(JSON.stringify(delta)!==JSON.stringify(parse("DELTA_CHECKS.json"))||JSON.stringify(bindings)!==JSON.stringify(parse("BINDING_CHECKS.json")))throw Error("Recorded reports differ from reproduction");
 return{status:delta.status==="PASS"&&bindings.status==="PASS"?"PASS":"FAIL",checks_passed:delta.checks_passed+bindings.checks_passed,checks_failed:delta.checks_failed+bindings.checks_failed,exact_input_texts:Object.keys(refs).length,original_endpoint_requests:0,native_processes:0};
}
