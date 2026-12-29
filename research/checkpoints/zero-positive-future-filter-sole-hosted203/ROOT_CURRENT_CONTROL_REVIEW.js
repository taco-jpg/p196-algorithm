function review203Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root203_controller_files"),d=load("root203_controller_descriptor"),delta=load("root203_controller_delta"),checks=[],pins=Object.fromEntries(Object.entries(f).map(([p,b])=>[p,h.fingerprint(b)]));
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root203_root_control_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const pin=(body,p)=>{const a=h.fingerprint(body);return["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);},samePin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 ck("complete52 files",Object.keys(f).length===52&&d.files.length===52);
 for(const row of d.files)ck("whole member "+row.path,samePin(pins[row.path],row));
 ck("whole carrier",pin(load("root203_controller_carrier_raw"),d.carrier));ck("whole readback",pin(load("root203_controller_readback_raw"),d.readback));
 for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","INPUT_BINDINGS.json","PRESERVED_HISTORY.json"])ck("exact actually accepted213 baseline "+p,f["reference/baseline213/"+p]===load("root213_controller_files")[p]);
 ck("genuine baseline213 review",samePin(pins["reference/baseline213/ROOT_CURRENT_CONTROL_REVIEW.json"],d.baseline.current_control_review));
 for(const [name,oldPath,newPath]of [["runner","reference/baseline213/HOSTED_RUNNER.py","HOSTED_RUNNER.py"],["workflow","reference/baseline213/HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt"]]){
  let s=f[oldPath];ck(name+" exact before",pin(s,delta[name].before));ck(name+" exact after",samePin(pins[newPath],delta[name].after));
  for(const op of delta[name].groups){ck(name+" forward count "+op.id,s.split(op.before).length-1===op.occurrences);s=s.split(op.before).join(op.after);}ck(name+" complete forward",s===f[newPath]);
  for(const op of [...delta[name].groups].reverse()){ck(name+" inverse count "+op.id,s.split(op.after).length-1===op.occurrences);s=s.split(op.after).join(op.before);}ck(name+" whole inverse",s===f[oldPath]);
 }
 function apply(value,ops,reverse,label){const out=clone(value);for(const orig of reverse?[...ops].reverse():ops){let kind=orig.op,before=orig.before,after=orig.after;if(reverse){[before,after]=[after,before];kind=kind==="add"?"remove":kind==="remove"?"add":kind;}const path=orig.path.split("/").slice(1).map(p=>p.replace(/~1/g,"/").replace(/~0/g,"~"));let p=out;for(const k of path.slice(0,-1))p=p[k];const k=path.at(-1);
  if(kind==="add"){if(Array.isArray(p))p.splice(Number(k),0,clone(after));else{ck(label+" absent "+orig.path,!Object.hasOwn(p,k));p[k]=clone(after);}}
  else{ck(label+" exact "+orig.path,eq(p[k],before));if(kind==="remove"){if(Array.isArray(p))p.splice(Number(k),1);else delete p[k];}else p[k]=clone(after);}
 }return out;}
 function reorder(v,m){if(Array.isArray(m)){if(!Array.isArray(v)||v.length!==m.length)throw Error("Array shape");return v.map((x,i)=>reorder(x,m[i]));}if(m&&typeof m==="object"){if(!eq(Object.keys(v).sort(),Object.keys(m).sort()))throw Error("Key shape");return Object.fromEntries(Object.keys(m).map(k=>[k,reorder(v[k],m[k])]));}return v;}
 const paths={identity:["accepted200/ACTUAL206_INPUT_IDENTITIES_49.json","ACCEPTED_OBJECT_IDENTITIES_50.json"],closure_graph:["reference/baseline213/SOURCE_IMPORT_CLOSURE.json","SOURCE_IMPORT_CLOSURE.json"],closed_manifest:["reference/baseline213/CLOSED_ACCEPTED_OBJECT_MANIFEST.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],activation_template:["reference/baseline213/ACTIVATION.TEMPLATE.json","ACTIVATION.TEMPLATE.json"],input_bindings:["reference/baseline213/INPUT_BINDINGS.json","INPUT_BINDINGS.json"],history:["reference/baseline213/PRESERVED_HISTORY.json","PRESERVED_HISTORY.json"]};
 for(const[k,[bp,cp]]of Object.entries(paths)){const spec=delta.metadata[k],b=JSON.parse(f[bp]),c=JSON.parse(f[cp]);ck(k+" before exact",samePin(pins[bp],spec.before));ck(k+" after exact",samePin(pins[cp],spec.after));ck(k+" full forward",JSON.stringify(reorder(apply(b,spec.operations,false,k),c),null,2)+"\n"===f[cp]);ck(k+" whole inverse",JSON.stringify(reorder(apply(c,spec.operations,true,k),b),null,2)+"\n"===f[bp]);}
 const runner=f["HOSTED_RUNNER.py"],parse=eval("("+load("root516_python_data_literal_parser_code")+")"),targets=parse(runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1].trim()),selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1]),manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),identity=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_50.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 store("root203_exact_target_specs",targets);
 ck("sole original FutureFilter selected",targets.length===1&&targets[0].module==="OneEightLow111ZeroPositiveFutureFilter"&&eq(targets[0],d.target.queries));
 ck("complete target metadata joins",eq(manifest.target_order,targets.map(x=>x.module))&&eq(inputs.ordered_targets,targets)&&eq(template.target_order,manifest.target_order));
 ck("49 unique selected and manifest sets",selected.length===49&&new Set(selected).size===49&&manifest.objects.length===49&&eq([...selected].sort(),manifest.objects.map(x=>x.module).sort()));
 ck("50 unique original recorded identities",identity.objects.length===50&&new Set(identity.objects.map(x=>x.module)).size===50);
 ck("exact graph order",eq(selected,graph.topological_order));
 const original=load("root200_closed_manifest"),map=new Map(original.objects.map(x=>[x.module,x]));
 for(const row of manifest.objects.filter(x=>map.has(x.module)))ck("47 original rows unchanged "+row.module,eq(row,map.get(row.module)));
 ck("exactly47 originals",manifest.objects.filter(x=>map.has(x.module)).length===47);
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
