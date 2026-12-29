function review213Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root213_controller_files"),desc=load("root213_controller_descriptor"),delta=load("root213_controller_delta"),checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass){store("root213_root_control_checks",checks);throw Error(name);}};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(body,p)=>{const a=h.fingerprint(body);return ["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);};
 for(const r of desc.manifest)ck("whole body "+r.path,typeof f[r.path]==="string"&&pin(f[r.path],r));
 ck("complete44 bodies",Object.keys(f).length===44&&desc.manifest.length===44);
 ck("whole descriptor carrier",pin(load("root213_controller_carrier_raw"),desc.carrier));
 ck("whole descriptor readback",pin(load("root213_controller_readback_raw"),desc.readback));
 ck("original actual209 baseline runner",f["reference/baseline209/HOSTED_RUNNER.py"]===load("root209_controller_files")["HOSTED_RUNNER.py"]);
 ck("original actual209 baseline workflow",f["reference/baseline209/HOSTED_WORKFLOW.yml.txt"]===load("root209_controller_files")["HOSTED_WORKFLOW.yml.txt"]);
 for(const [name,b,c,ops]of [["runner","reference/baseline209/HOSTED_RUNNER.py","HOSTED_RUNNER.py",delta.runner_transformations],["workflow","reference/baseline209/HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt",delta.workflow_transformations]]){
  let s=f[b];for(const op of ops){ck(name+" exact occurrence "+op.id,s.split(op.before).length-1===op.occurrences);s=s.split(op.before).join(op.after);}ck(name+" full forward",s===f[c]);
  for(const op of [...ops].reverse()){ck(name+" exact reverse occurrence "+op.id,s.split(op.after).length-1===op.occurrences);s=s.split(op.after).join(op.before);}ck(name+" full inverse",s===f[b]);
 }
 const clone=x=>JSON.parse(JSON.stringify(x));
 function applyOps(input,ops,reverse){const obj=clone(input);for(const op0 of reverse?[...ops].reverse():ops){let op=op0.op,before=op0.before,after=op0.after;if(reverse){[before,after]=[after,before];op=op==="add"?"remove":op==="remove"?"add":op;}
  const path=op0.path.split("/").slice(1).map(p=>p.replace(/~1/g,"/").replace(/~0/g,"~"));let parent=obj;for(const p of path.slice(0,-1))parent=parent[p];const key=path.at(-1);
  if(op==="add"){if(Array.isArray(parent))parent.splice(Number(key),0,clone(after));else{ck("metadata add absent "+op0.path,!Object.prototype.hasOwnProperty.call(parent,key));parent[key]=clone(after);}}
  else{ck("metadata exact old "+op0.path,eq(parent[key],before));if(op==="remove"){if(Array.isArray(parent))parent.splice(Number(key),1);else delete parent[key];}else if(op==="replace")parent[key]=clone(after);else throw Error("Unknown JSON operation");}
 }return obj;}
 function reorder(value,model){if(Array.isArray(model)){if(!Array.isArray(value)||value.length!==model.length)throw Error("Array shape");return value.map((x,i)=>reorder(x,model[i]));}if(model&&typeof model==="object"){if(!eq(Object.keys(value).sort(),Object.keys(model).sort()))throw Error("Key shape");return Object.fromEntries(Object.keys(model).map(k=>[k,reorder(value[k],model[k])]));}return value;}
 const mapping={identity:"ACCEPTED_OBJECT_IDENTITIES_49.json",closed_manifest:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",activation_template:"ACTIVATION.TEMPLATE.json",input_bindings:"INPUT_BINDINGS.json"};
 for(const[k,path]of Object.entries(mapping)){const m=delta.metadata[k],br=f["reference/baseline209/"+path],cr=f[path],b=JSON.parse(br),c=JSON.parse(cr);ck("metadata baseline pin "+k,pin(br,m.baseline));ck("metadata candidate pin "+k,pin(cr,m.candidate));
 const forward=applyOps(b,m.operations,false);ck("metadata complete forward "+k,JSON.stringify(reorder(forward,c),null,2)+"\n"===cr);
 const reverse=applyOps(c,m.operations,true);ck("metadata complete inverse "+k,JSON.stringify(reorder(reverse,b),null,2)+"\n"===br);}
 const manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),original=load("root200_closed_manifest"),graph=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),identity=JSON.parse(f["ACCEPTED_OBJECT_IDENTITIES_49.json"]);
 const parse=eval("("+load("root516_python_data_literal_parser_code")+")"),runner=f["HOSTED_RUNNER.py"];
 const tm=runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/);ck("authenticated TARGETS present",!!tm);const targets=parse(tm[1].trim());store("root213_exact_target_specs",targets);
 const selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1].trim());
 ck("sole213 no wrapper19",targets.length===1&&targets[0].module==="OneEightLow111SeventeenLowerPositiveReturn"&&eq(manifest.target_order,targets.map(x=>x.module)));
 ck("exact minimal47 order",eq(selected,graph.topological_order)&&selected.length===47&&new Set(selected).size===47);
 ck("manifest47 matches selected",eq(manifest.objects.map(x=>x.module),selected));
 const oldMap=new Map(original.objects.map(x=>[x.module,x]));
 for(const row of manifest.objects.filter(x=>x.module!=="OneEightLow111SeventeenMatchedSuccessor"))ck("existing accepted provider unchanged "+row.module,eq(row,oldMap.get(row.module)));
 const newrow=manifest.objects.find(x=>x.module==="OneEightLow111SeventeenMatchedSuccessor"),actual=load("root210_accepted_carrier");
 ck("actual210 exact object",eq(newrow.expected_object,{module:actual.module,...actual.expected_object}));
 ck("actual210 original part paths and pins",eq(newrow.parts,actual.parts.map(p=>({...p,exact_blob_readback:true}))));
 ck("actual210 raw admitted receipt",f["accepted210/LEAN_VERIFICATION.redacted.json"]===load("root210_actual_receipt_raw"));
 ck("actual210 Root admission original bytes",pin(f["accepted210/ROOT_COMPONENT_ADMISSION.json"],actual.admission));
 const af=load("root210_component_admission_files"),prefix=load("root210_admission_prefix");for(const part of actual.parts){const rel="objects_encoded/"+part.path.split("/").at(-1);ck("actual210 unchanged carrier text "+part.order,f["accepted210/"+rel]===af[prefix+"/"+rel]);}
 for(const [path,body]of Object.entries(f).filter(([p])=>p.startsWith("accepted210/logs/")))ck("actual210 unchanged original log "+path,body===af[prefix+"/"+path.slice("accepted210/".length)]);
 ck("original48 identities unchanged",eq(identity.objects.slice(0,48),load("root198_recovered_custody").objects));
 ck("original physical snapshot raw preserved",f["reference/ORIGINAL_PHYSICAL_CUSTODY_48.json"]===load("root198_recovered_custody_raw"));
 ck("standard library unchanged",f["STANDARD_LIBRARY_PINS.json"]===load("root209_controller_files")["STANDARD_LIBRARY_PINS.json"]);
 const imports=manifest.accepted_imports,visited=new Set(),ordered=[];function walk(n){if(n==="Std")return;if(visited.has(n))return;ck("actual reachable import "+n,Array.isArray(imports[n]));for(const dep of imports[n])walk(dep);visited.add(n);ordered.push(n);}for(const n of graph.direct_imports)walk(n);
 ck("no extra or missing provider",eq([...visited].sort(),[...selected].sort()));
 ck("closure graph imports exact",eq(imports,graph.accepted_imports));
 ck("raw object total",manifest.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===90812632&&graph.total_object_bytes===90812632);
 const source=f["source/OneEightLow111SeventeenLowerPositiveReturn.lean.txt"],audit=f["source/OneEightLow111SeventeenLowerPositiveReturnAudit.lean.txt"];
 ck("source direct import",eq([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1].trim()),graph.direct_imports));
 ck("whole source and audit retained",pin(source,desc.pins.source)&&pin(audit,desc.pins.audit));
 ck("source query count",(source.match(/^#(?:check|print axioms) /gm)||[]).length===4);
 ck("full audit query count",(audit.match(/^#(?:check|print axioms) /gm)||[]).length===4);
 ck("full audit two declarations",(audit.match(/^(?:example|theorem) /gm)||[]).length===2);
 ck("Root source review unchanged",pin(f["reference/ROOT_INDEPENDENT_SOURCE_REVIEW.json"],desc.pins.source_peer));
 ck("approved helper exact bytes",f["PUBLIC_EVIDENCE_EXPORT.py"]===load("root209_evidence_helper_approved_body"));
 const template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]);
 ck("disabled no authority",template.enabled===false&&template.task===null&&template.approved_preparation_commit===null&&template.current_control_review_pin===null&&template.approved_task_id===null);
 ck("exact resources inherited",eq(template.limits,load("root209_native_activation").limits)&&template.runner_budget_seconds===750);
 ck("unknown historical total retained",template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 ck("current amount ungranted",template.prior_accounting.all_column50_known_lower_bound_seconds===null);
 const pinValues=Object.values(inputs.pins);for(let i=0;i<pinValues.length;i++){const p=pinValues[i];ck("input pin existing complete body "+i,Object.values(f).some(body=>pin(body,p)));}
 store("root213_root_control_checks",checks);store("root213_activation_template",template);
 return {checks:checks.length,all_pass:true,providers:47,parts:manifest.objects.reduce((s,x)=>s+x.parts.length,0),project_edges:Object.values(imports).reduce((s,x)=>s+x.filter(y=>y!=="Std").length,0),targets:targets.map(x=>x.module)};
}
