function continue203Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root203_controller_files"),d=load("root203_controller_descriptor"),checks=load("root203_initial_admission_selector_checks").filter(x=>x.pass),pins=Object.fromEntries(Object.entries(f).map(([p,b])=>[p,h.fingerprint(b)]));
 const ck=(name,pass)=>{if(checks.some(x=>x.name===name&&x.pass===!!pass))return;checks.push({name,pass:!!pass});store("root203_root_control_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const samePin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const runner=f["HOSTED_RUNNER.py"],targets=load("root203_exact_target_specs"),selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1]),manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),identity=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_50.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 for(const [name,key,admissionPath]of [["OneEightLow111ZeroNineFutureEntry","root202_zero9_accepted_carrier","accepted200/ROOT_NATIVE_PREFIX_ADMISSION.json"],["OneEightLow111ZeroPositiveMatchedReturn","root206_accepted_carrier","accepted206/ROOT_COMPONENT_ADMISSION.json"]]){
  const row=manifest.objects.find(x=>x.module===name),actual=load(key);
  ck("actual expected object "+name,eq(row.expected_object,{module:name,...actual.expected_object}));
  ck("actual original carrier parts "+name,eq(row.parts,actual.parts));
  ck("actual Root admission "+name,pins[admissionPath].git_blob_sha1===actual.admission.git_blob_sha1&&row.admission.commit===actual.admission.commit&&row.admission.path===actual.admission.path&&["bytes","sha256"].every(k=>actual.admission[k]===undefined||pins[admissionPath][k]===actual.admission[k]));
 }
 ck("raw actual206 receipt preserved",f["accepted206/LEAN_VERIFICATION.redacted.json"]===load("root206_actual_receipt_raw"));
 const priorIdentity=JSON.parse(f["accepted200/ACTUAL206_INPUT_IDENTITIES_49.json"]);
 ck("all prior49 identity rows unchanged",eq(identity.objects.slice(0,49),priorIdentity.objects));
 const added=identity.objects[49],actual206=load("root206_accepted_carrier").expected_object;
 ck("new206 identity exact and no local presence claimed",["bytes","sha256","git_blob_sha1","permissions"].every(k=>added[k]===actual206[k])&&added.exists===null&&added.resolved_path===null);
 const imports=manifest.accepted_imports,seen=new Set();function walk(n){if(n==="Std"||seen.has(n))return;ck("reachable provider "+n,Array.isArray(imports[n]));for(const dep of imports[n])walk(dep);seen.add(n);}for(const n of targets[0].source_imports)walk(n);
 ck("exact minimal source closure",eq([...seen].sort(),[...selected].sort())&&eq(imports,graph.accepted_imports));
 for(const n of selected)ck("provider dependency order "+n,imports[n].every(dep=>dep==="Std"||selected.indexOf(dep)<selected.indexOf(n)));
 ck("exact104 parts and94586944 bytes",manifest.objects.reduce((s,r)=>s+r.parts.length,0)===104&&manifest.objects.reduce((s,r)=>s+r.expected_object.bytes,0)===94586944&&graph.total_object_bytes===94586944);
 const gates=JSON.parse(f["COUNT_JOIN_EVIDENCE.json"]);ck("count evidence six explicit gates",gates.gates.length===6&&gates.recorded===50&&gates.selected===49&&gates.restored===49&&gates.finalized===49);
 for(const text of gates.gates)ck("actual count gate "+text.trim(),runner.split(text).length-1===1);
 ck("no stale47 provider restoration/finalization guards",!/len\((?:self\.provider_paths|self\.report\["restored_accepted_objects"\]|SELECTED_PROVIDERS|carriers)\)\s*==\s*47/.test(runner));
 const target=targets[0],source=f["source/"+target.module+".lean.txt"],audit=f["source/"+target.module+"Audit.lean.txt"];
 ck("unchanged original source and audit",source===load("root_filter203_source_raw")&&audit===load("root_filter203_audit_raw"));
 ck("original genuine source peer retained",f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]===load("root203_prior_source_peer_raw")&&f["reference/source_peer/SOURCE_READBACK.json"]===load("root203_prior_peer_whole_readback_raw"));
 for(const[k,body,count]of [["source",source,4],["audit",audit,8]]){ck("actual "+k+" imports",eq([...body.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1].trim()),target[k+"_imports"]));ck("exact "+k+" command list",eq(body.match(/^#(?:check|print axioms) [^\n]+/gm)||[],target[k+"_commands"])&&target[k+"_commands"].length===count&&target[k+"_queries"].length===count);}
 ck("four full literal declarations",(audit.match(/^(?:theorem|example) /gm)||[]).length===4&&target.literal_declarations===4);
 ck("approved helper unchanged",f["PUBLIC_EVIDENCE_EXPORT.py"]===load("root209_evidence_helper_approved_body"));
 ck("Std and failure hook unchanged",f["STANDARD_LIBRARY_PINS.json"]===load("root213_controller_files")["STANDARD_LIBRARY_PINS.json"]&&f["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]===load("root213_controller_files")["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]);
 for(const[name,p]of Object.entries(inputs.pins))ck("every input complete current pin "+name,Object.values(pins).some(x=>samePin(x,p)));
 ck("disabled current authority",template.enabled===false&&template.task===null&&template.current_control_review_pin===null&&template.approved_preparation_commit===null&&template.activation_id===null);
 ck("exact unchanged resources",eq(template.limits,load("root213_native_activation").limits)&&template.runner_budget_seconds===750);
 ck("ungranted amount and old unknown retained",template.prior_accounting.all_column50_known_lower_bound_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 ck("no provider repeat granted",template.provider_restoration.accepted_modules===49&&template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0);
 store("root203_activation_template",template);
 return{checks:checks.length,all_pass:true,providers:49,parts:104,source_changes:0,native_runs:0};
}
