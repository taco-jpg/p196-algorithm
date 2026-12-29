function continue217Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root217_controller_files"),d=load("root217_controller_descriptor"),delta=load("root217_controller_delta"),checks=load("root217_initial_carrier_selector_checks").filter(x=>x.pass),pins=Object.fromEntries(Object.entries(f).map(([p,b])=>[p,h.fingerprint(b)]));
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root217_root_control_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const pin=(body,p)=>{const a=h.fingerprint(body);return["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);},samePin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const runner=f["HOSTED_RUNNER.py"],parse=eval("("+load("root516_python_data_literal_parser_code")+")"),targets=parse(runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1].trim()),selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1]),manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),identity=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_49.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 store("root217_exact_target_specs",targets);
 const name="OneEightLow111FifteenNineRepeatLower",actual=load("root207_accepted_carrier"),row=manifest.objects.find(x=>x.module===name);
 ck("actual207 original carrier parts",eq(row.parts.map(({exact_blob_readback,...p})=>p),actual.parts)&&row.parts.every(p=>p.exact_blob_readback===true));
 ck("actual207 Root admission",pins["accepted207/ROOT_COMPONENT_ADMISSION.json"].git_blob_sha1===actual.admission.git_blob_sha1&&row.admission.commit===actual.admission.commit&&row.admission.path===actual.admission.path&&["bytes","sha256"].every(k=>actual.admission[k]===undefined||pins["accepted207/ROOT_COMPONENT_ADMISSION.json"][k]===actual.admission[k]));
 ck("raw actual207 receipt preserved",f["accepted207/LEAN_VERIFICATION.redacted.json"]===load("root207_actual_receipt_raw"));
 const priorIdentity=JSON.parse(f["reference/baseline213/ACCEPTED_OBJECT_IDENTITIES_49.json"]);
 ck("all prior48 original identity rows unchanged",eq(identity.objects.slice(0,48),priorIdentity.objects.slice(0,48)));
 const added=identity.objects[48],obj=actual.expected_object;
 ck("new207 identity exact and no local presence claimed",["bytes","sha256","git_blob_sha1","permissions"].every(k=>added[k]===obj[k])&&added.exists===null&&added.resolved_path===null);
 const imports=manifest.accepted_imports,seen=new Set();function walk(n){if(n==="Std"||seen.has(n))return;ck("reachable provider "+n,Array.isArray(imports[n]));for(const dep of imports[n])walk(dep);seen.add(n);}for(const n of targets[0].source_imports)walk(n);
 ck("exact minimal source closure",eq([...seen].sort(),[...selected].sort())&&eq(imports,graph.accepted_imports));
 for(const n of selected)ck("provider dependency order "+n,imports[n].every(dep=>dep==="Std"||selected.indexOf(dep)<selected.indexOf(n)));
 ck("exact95 parts and90977656 bytes",manifest.objects.reduce((s,r)=>s+r.parts.length,0)===95&&manifest.objects.reduce((s,r)=>s+r.expected_object.bytes,0)===90977656&&graph.total_object_bytes===90977656);
 const gates=JSON.parse(f["COUNT_JOIN_EVIDENCE.json"]);ck("count evidence all six explicit joins",gates.actual_source_lines.length===6&&gates.recorded===49&&gates.selected===47&&gates.carrier_rows===47&&gates.restored===47&&gates.finalized===47&&gates.grant===47);
 for(const text of gates.actual_source_lines)ck("actual count gate "+text.trim(),runner.split(text).length-1===1);
 const target=targets[0],source=f["source/"+target.module+".lean.txt"],audit=f["source/"+target.module+"Audit.lean.txt"],sf=load("root217_q15_files");
 ck("unchanged genuinely reviewed source and audit",source===sf["source/"+target.module+".lean"]&&audit===sf["source/"+target.module+"Audit.lean"]);
 ck("genuine current Root source peer retained",f["reference/source_peer/ROOT_INDEPENDENT_SOURCE_REVIEW.json"]===JSON.stringify(load("root217_root_source_review"),null,2)+"\n");
 for(const[k,body,count]of [["source",source,2],["audit",audit,2]]){ck("actual "+k+" imports",eq([...body.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1].trim()),target[k+"_imports"]));ck("exact "+k+" command list",eq(body.match(/^#(?:check|print axioms) [^\n]+/gm)||[],target[k+"_commands"])&&target[k+"_commands"].length===count&&target[k+"_queries"].length===count);}
 ck("one full literal declaration",(audit.match(/^(?:theorem|example) /gm)||[]).length===1&&target.literal_declarations===1);
 ck("approved helper unchanged",f["PUBLIC_EVIDENCE_EXPORT.py"]===load("root209_evidence_helper_approved_body"));
 ck("Std and failure hook unchanged",f["STANDARD_LIBRARY_PINS.json"]===load("root213_controller_files")["STANDARD_LIBRARY_PINS.json"]&&f["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]===load("root213_controller_files")["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]);
 for(const[name,p]of Object.entries(inputs.pins))ck("every input complete current pin "+name,Object.values(pins).some(x=>samePin(x,p)));
 ck("disabled current authority",template.enabled===false&&template.task===null&&template.current_control_review_pin===null&&template.approved_preparation_commit===null&&template.activation_id===null);
 ck("exact unchanged resources",eq(template.limits,load("root213_native_activation").limits)&&template.runner_budget_seconds===750);
 ck("ungranted amount and old unknown retained",template.prior_accounting.all_column50_known_lower_bound_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 ck("no provider repeat granted",template.provider_restoration.accepted_modules===47&&template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0);
 store("root217_activation_template",template);
 return{checks:checks.length,all_pass:true,providers:47,parts:95,source_changes:0,native_runs:0};
}
