function review217Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root217_controller_files"),d=load("root217_controller_descriptor"),delta=load("root217_controller_delta"),checks=[],pins=Object.fromEntries(Object.entries(f).map(([p,b])=>[p,h.fingerprint(b)]));
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root217_root_control_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const pin=(body,p)=>{const a=h.fingerprint(body);return["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);},samePin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 ck("complete43 files",Object.keys(f).length===43&&d.files.length===43);
 for(const row of d.files)ck("whole member "+row.path,samePin(pins[row.path],row));
 ck("whole carrier",pin(load("root217_controller_carrier_raw"),d.carrier));ck("whole readback",pin(load("root217_controller_readback_raw"),d.readback));
 for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","INPUT_BINDINGS.json","ACCEPTED_OBJECT_IDENTITIES_49.json"])ck("exact actually accepted213 baseline "+p,f["reference/baseline213/"+p]===load("root213_controller_files")[p]);
 ck("exact preceding203 history",f["reference/history203/PRESERVED_HISTORY.json"]===load("root203_controller_files")["PRESERVED_HISTORY.json"]);
 ck("genuine baseline213 review",samePin(pins["reference/baseline213/ROOT_CURRENT_CONTROL_REVIEW.json"],d.baseline.current_control_review));
 ck("actual213 original admission",samePin(pins["reference/baseline213/ROOT_COMPONENT_ADMISSION.json"],d.baseline.actual_admission)&&pins["reference/baseline213/ROOT_COMPONENT_ADMISSION.json"].git_blob_sha1==="95553294ea7431c1fa3a926b6c8585ff12b8262a");
 for(const [name,oldPath,newPath]of [["runner","reference/baseline213/HOSTED_RUNNER.py","HOSTED_RUNNER.py"],["workflow","reference/baseline213/HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt"]]){
  let s=f[oldPath];ck(name+" exact before",pin(s,delta.baseline[name]));ck(name+" exact after",samePin(pins[newPath],delta.current[name]));
  for(const op of delta[name+"_groups"]){ck(name+" forward count "+op.id,s.split(op.before).length-1===op.occurrences);s=s.split(op.before).join(op.after);}ck(name+" complete forward",s===f[newPath]);
  for(const op of [...delta[name+"_groups"]].reverse()){ck(name+" inverse count "+op.id,s.split(op.after).length-1===op.occurrences);s=s.split(op.after).join(op.before);}ck(name+" whole inverse",s===f[oldPath]);
 }
 function apply(value,ops,reverse,label){const out=clone(value);for(const orig of reverse?[...ops].reverse():ops){let kind=orig.op,before=orig.before,after=orig.after;if(reverse){[before,after]=[after,before];kind=kind==="add"?"remove":kind==="remove"?"add":kind;}const path=orig.path.split("/").slice(1).map(p=>p.replace(/~1/g,"/").replace(/~0/g,"~"));let p=out;for(const k of path.slice(0,-1))p=p[k];const k=path.at(-1);
  if(kind==="add"){if(Array.isArray(p))p.splice(Number(k),0,clone(after));else{ck(label+" absent "+orig.path,!Object.hasOwn(p,k));p[k]=clone(after);}}
  else{ck(label+" exact "+orig.path,eq(p[k],before));if(kind==="remove"){if(Array.isArray(p))p.splice(Number(k),1);else delete p[k];}else p[k]=clone(after);}
 }return out;}
 function reorder(v,m){if(Array.isArray(m)){if(!Array.isArray(v)||v.length!==m.length)throw Error("Array shape");return v.map((x,i)=>reorder(x,m[i]));}if(m&&typeof m==="object"){if(!eq(Object.keys(v).sort(),Object.keys(m).sort()))throw Error("Key shape");return Object.fromEntries(Object.keys(m).map(k=>[k,reorder(v[k],m[k])]));}return v;}
 const paths={identity:["reference/baseline213/ACCEPTED_OBJECT_IDENTITIES_49.json","ACCEPTED_OBJECT_IDENTITIES_49.json"],closure_graph:["reference/baseline213/SOURCE_IMPORT_CLOSURE.json","SOURCE_IMPORT_CLOSURE.json"],closed_manifest:["reference/baseline213/CLOSED_ACCEPTED_OBJECT_MANIFEST.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],activation_template:["reference/baseline213/ACTIVATION.TEMPLATE.json","ACTIVATION.TEMPLATE.json"],input_bindings:["reference/baseline213/INPUT_BINDINGS.json","INPUT_BINDINGS.json"],history:["reference/history203/PRESERVED_HISTORY.json","PRESERVED_HISTORY.json"]};
 for(const[k,[bp,cp]]of Object.entries(paths)){const spec=delta.metadata[k],b=JSON.parse(f[bp]),c=JSON.parse(f[cp]);ck(k+" before exact",samePin(pins[bp],spec.before));ck(k+" after exact",samePin(pins[cp],spec.after));ck(k+" full forward",JSON.stringify(reorder(apply(b,spec.operations,false,k),c),null,2)+"\n"===f[cp]);ck(k+" whole inverse",JSON.stringify(reorder(apply(c,spec.operations,true,k),b),null,2)+"\n"===f[bp]);}
 const runner=f["HOSTED_RUNNER.py"],parse=eval("("+load("root516_python_data_literal_parser_code")+")"),targets=parse(runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1].trim()),selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1]),manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),identity=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_49.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 store("root217_exact_target_specs",targets);
 ck("sole generic217 core selected",targets.length===1&&targets[0].module==="OneEightLow111FifteenFifteenSmallReturn"&&eq(targets[0],d.target.query_binding));
 ck("complete target metadata joins",eq(manifest.target_order,targets.map(x=>x.module))&&eq(inputs.ordered_targets,targets)&&eq(template.target_order,manifest.target_order));
 ck("47 unique selected and manifest sets",selected.length===47&&new Set(selected).size===47&&manifest.objects.length===47&&eq([...selected].sort(),manifest.objects.map(x=>x.module).sort()));
 ck("49 unique original recorded identities",identity.objects.length===49&&new Set(identity.objects.map(x=>x.module)).size===49);
 ck("exact graph order",eq(selected,graph.topological_order));
 const original=load("root200_closed_manifest"),map=new Map(original.objects.map(x=>[x.module,x]));
 for(const row of manifest.objects.filter(x=>map.has(x.module)))ck("46 original rows unchanged "+row.module,eq(row,map.get(row.module)));
 ck("exactly46 originals",manifest.objects.filter(x=>map.has(x.module)).length===46);
 const name="OneEightLow111FifteenNineRepeatLower",actual=load("root207_accepted_carrier"),row=manifest.objects.find(x=>x.module===name);
 ck("actual207 expected object",eq(row.expected_object,{module:name,...actual.expected_object}));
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
