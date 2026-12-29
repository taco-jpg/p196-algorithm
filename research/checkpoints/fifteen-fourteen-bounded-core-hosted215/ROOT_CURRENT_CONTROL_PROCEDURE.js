function review215Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root215_controller_files"),desc=load("root215_controller_descriptor"),delta=load("root215_controller_delta"),rb=load("root215_controller_readback"),checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root215_root_control_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(body,p)=>{if(typeof body!=="string"||!p)return false;const a=h.fingerprint(body);return ["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);};
 for(const r of rb.files)ck("whole body "+r.path,pin(f[r.path],r));
 ck("complete32 bodies",Object.keys(f).length===32&&rb.files.length===32);
 ck("whole carrier",pin(load("root215_controller_carrier_raw"),desc.carrier));
 ck("whole readback",pin(load("root215_controller_readback_raw"),desc.readback));
 const base=load("root213_controller_files");
 const bm={"HOSTED_RUNNER.py":"HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt":"HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json":"ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json":"INPUT_BINDINGS.json","CLOSED_MANIFEST.json":"CLOSED_ACCEPTED_OBJECT_MANIFEST.json","PROVIDER_GRAPH.json":"SOURCE_IMPORT_CLOSURE.json","IDENTITIES_49.json":"ACCEPTED_OBJECT_IDENTITIES_49.json"};
 for(const [suffix,bp]of Object.entries(bm))ck("actual213 baseline "+suffix,f["reference/BASELINE213_"+suffix]===base[bp]);
 ck("genuine213 peer binding",pin(f["reference/BASELINE213_ROOT_CURRENT_CONTROL_REVIEW.json"],desc.baseline.current_genuine_Root_review));
 for(const [name,b,c] of [["runner","reference/BASELINE213_HOSTED_RUNNER.py","HOSTED_RUNNER.py"],["workflow","reference/BASELINE213_HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt"]]){
  const d=delta[name];ck(name+" baseline pin",pin(f[b],d.before));ck(name+" candidate pin",pin(f[c],d.after));
  let s=f[b];d.operations.forEach((op,i)=>{ck(name+" forward occurrence "+i,s.split(op.before).length-1===op.occurrences);s=s.split(op.before).join(op.after);});ck(name+" complete forward",s===f[c]);
  [...d.operations].reverse().forEach((op,i)=>{ck(name+" reverse occurrence "+i,s.split(op.after).length-1===op.occurrences);s=s.split(op.after).join(op.before);});ck(name+" complete inverse",s===f[b]);
 }
 const clone=x=>JSON.parse(JSON.stringify(x));
 function applyOps(input,ops,reverse,label){const obj=clone(input);for(const o of reverse?[...ops].reverse():ops){let kind=o.kind,before=o.before,after=o.after;if(reverse){[before,after]=[after,before];kind=kind==="add"?"remove":kind==="remove"?"add":kind;}
  let p=obj;for(const key of o.path.slice(0,-1))p=p[key];const k=o.path.at(-1),tag=label+" "+(reverse?"inverse ":"forward ")+o.path.join("/");
  if(kind==="add"){ck(tag+" absent",!Object.prototype.hasOwnProperty.call(p,k));p[k]=clone(after);}else{ck(tag+" exact",eq(p[k],before));if(kind==="remove")delete p[k];else if(kind==="replace")p[k]=clone(after);else throw Error("Unsupported metadata operation");}
 }return obj;}
 function reorder(v,m){if(Array.isArray(m)){if(!Array.isArray(v)||v.length!==m.length)throw Error("Array shape");return v.map((x,i)=>reorder(x,m[i]));}if(m&&typeof m==="object"){if(!eq(Object.keys(v).sort(),Object.keys(m).sort()))throw Error("Key shape");return Object.fromEntries(Object.keys(m).map(k=>[k,reorder(v[k],m[k])]));}return v;}
 const paths={template:["reference/BASELINE213_ACTIVATION.TEMPLATE.json","ACTIVATION.TEMPLATE.json"],inputs:["reference/BASELINE213_INPUT_BINDINGS.json","INPUT_BINDINGS.json"],manifest:["reference/BASELINE213_CLOSED_MANIFEST.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],graph:["reference/BASELINE213_PROVIDER_GRAPH.json","MINIMAL_PROVIDER_CLOSURE.json"]};
 for(const [name,[bp,cp]]of Object.entries(paths)){const d=delta.json_deltas[name],b=JSON.parse(f[bp]),c=JSON.parse(f[cp]);ck(name+" baseline bytes",pin(f[bp],d.before));ck(name+" candidate bytes",pin(f[cp],d.after));const fw=applyOps(b,d.operations,false,name),rev=applyOps(c,d.operations,true,name);ck(name+" complete forward bytes",JSON.stringify(reorder(fw,c),null,2)+"\n"===f[cp]);ck(name+" complete inverse bytes",JSON.stringify(reorder(rev,b),null,2)+"\n"===f[bp]);}
 const manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(f["MINIMAL_PROVIDER_CLOSURE.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),queries=JSON.parse(f["QUERY_EXPECTATIONS.json"]),runner=f["HOSTED_RUNNER.py"];
 const parse=eval("("+load("root516_python_data_literal_parser_code")+")"),tm=runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/);
 ck("TARGETS present",!!tm);const targets=parse(tm[1].trim()),selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1].trim()),target=targets[0];store("root215_exact_target_specs",targets);
 ck("sole215 exact core",targets.length===1&&target.module==="OneEightLow111FifteenFourteenBoundedReturn"&&eq(manifest.target_order,targets.map(x=>x.module)));
 ck("ordered inputs target exact",eq(inputs.ordered_targets,targets));
 ck("44 selected unique",selected.length===44&&new Set(selected).size===44&&eq(selected,graph.topological_order));
 ck("manifest selected set and original order exact",eq([...selected].sort(),manifest.objects.map(x=>x.module).sort())&&eq(manifest.objects.map(x=>x.module),load("root200_closed_manifest").objects.filter(x=>selected.includes(x.module)).map(x=>x.module)));
 const original=load("root200_closed_manifest"),map=new Map(original.objects.map(x=>[x.module,x]));
 for(const row of manifest.objects)ck("original accepted provider unchanged "+row.module,eq(row,map.get(row.module)));
 ck("original48 physical bytes unchanged",f["ORIGINAL_ACCEPTED_OBJECT_IDENTITIES.json"]===load("root198_recovered_custody_raw"));
 ck("original48 manifest unchanged",pin(f["reference/ORIGINAL48_CLOSED_MANIFEST.json"],graph.original_closed48));
 ck("no generated provider",graph.new_generated_providers===0&&inputs.provider_selection.new_generated_provider_rows===0);
 const imports=manifest.accepted_imports,seen=new Set();function walk(n){if(n==="Std"||seen.has(n))return;ck("reachable import "+n,Array.isArray(imports[n]));for(const dep of imports[n])walk(dep);seen.add(n);}for(const n of target.source_imports)walk(n);
 ck("minimal reachable closure",eq([...seen].sort(),[...selected].sort()));ck("all import graphs equal",eq(imports,graph.accepted_imports));
 for(const n of selected)ck("provider order "+n,imports[n].every(dep=>dep==="Std"||selected.indexOf(dep)<selected.indexOf(n)));
 ck("exact bytes and parts",manifest.objects.reduce((s,r)=>s+r.expected_object.bytes,0)===88046016&&manifest.objects.reduce((s,r)=>s+r.parts.length,0)===90&&graph.total_object_bytes===88046016&&graph.carrier_part_count===90);
 const source=f["source/"+target.module+".lean.txt"],audit=f["source/"+target.module+"Audit.lean.txt"],peer=load("root215_peer_carrier").files;
 ck("genuine peer exact source",source===peer["candidate/source/"+target.module+".lean"]);ck("genuine peer exact literal audit",audit===peer["candidate/source/"+target.module+"Audit.lean"]);
 ck("actual source import",eq([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1].trim()),target.source_imports)&&eq(target.source_imports,graph.direct_imports));
 ck("actual audit import",eq([...audit.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1].trim()),target.audit_imports));
 for(const [kind,body]of [["source",source],["audit",audit]]){const cmds=body.match(/^#(?:check|print axioms) [^\n]+/gm)||[];ck(kind+" ordered exact commands",eq(cmds,target[kind+"_commands"])&&eq(cmds,queries[kind+"_commands"]));ck(kind+" query identities",eq(target[kind+"_queries"],queries[kind+"_queries"])&&target[kind+"_queries"].length===2);}
 ck("one full literal",target.literal_declarations===1&&(audit.match(/^(?:example|theorem) /gm)||[]).length===1&&queries.full_literal_arity===26);
 ck("source peer exact bytes",f["reference/CURRENT_INDEPENDENT_SOURCE_REVIEW.json"]===load("root215_peer_main_raw")&&pin(f["reference/CURRENT_INDEPENDENT_SOURCE_REVIEW.json"],desc.source_authority));
 ck("approved helper exact body",f["reference/APPROVED_PUBLIC_EVIDENCE_EXPORT.py"]===load("root209_evidence_helper_approved_body"));
 ck("standard pins unchanged",f["STANDARD_LIBRARY_PINS.json"]===base["STANDARD_LIBRARY_PINS.json"]);
 for(const [name,p]of Object.entries(inputs.pins))ck("current input whole pin "+name,Object.values(f).some(body=>pin(body,p)));
 ck("disabled ungranted",template.enabled===false&&template.task===null&&template.current_control_review_pin===null&&template.approved_preparation_commit===null&&template.approved_task_id===null&&template.activation_id===null);
 ck("authority input empty",Object.values(inputs.authority).every(x=>x===null));
 ck("original resources retained",eq(template.limits,load("root213_native_activation").limits)&&template.runner_budget_seconds===750);
 ck("ledger unset and unknown retained",template.prior_accounting.all_column50_known_lower_bound_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 const oldHistory=JSON.parse(f["reference/BASELINE213_ACTIVATION.TEMPLATE.json"]).prior_accounting.historical_evidence,newHistory=template.prior_accounting.historical_evidence;ck("old history retained with explicit append",newHistory.length===oldHistory.length+1&&eq(newHistory.slice(0,oldHistory.length),oldHistory)&&newHistory.at(-1).charge_added_by_preparer===0&&newHistory.at(-1).known_lower_bound_seconds==="4575.3526864699926"&&newHistory.at(-1).exact_total_seconds===null&&newHistory.at(-1).old70705==="INTERRUPTED_UNKNOWN");
 ck("no provider native permitted",template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0&&template.provider_restoration.accepted_modules===44);
 ck("runner binding consistent",template.approved_runner_sha256===h.fingerprint(runner).sha256&&template.approved_workflow_sha256===h.fingerprint(f["HOSTED_WORKFLOW.yml.txt"]).sha256);
 store("root215_activation_template",template);
 return {checks:checks.length,all_pass:true,providers:44,parts:90,project_edges:Object.values(imports).reduce((n,a)=>n+a.filter(x=>x!=="Std").length,0),source_changes:0,native_runs:0};
}
