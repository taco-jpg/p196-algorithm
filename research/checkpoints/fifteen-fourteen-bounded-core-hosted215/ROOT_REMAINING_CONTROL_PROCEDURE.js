function continue215Controls(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const f=load("root215_controller_files"),desc=load("root215_controller_descriptor"),checks=load("root215_review_initial_selector_checks").filter(x=>x.pass),base=load("root213_controller_files");
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root215_root_control_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(body,p)=>{if(typeof body!=="string"||!p)return false;const a=h.fingerprint(body);return ["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);};
 const manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(f["MINIMAL_PROVIDER_CLOSURE.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),queries=JSON.parse(f["QUERY_EXPECTATIONS.json"]),runner=f["HOSTED_RUNNER.py"],targets=load("root215_exact_target_specs"),target=targets[0],selected=graph.topological_order;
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
 ck("old historical event bodies retained",eq(template.prior_accounting.historical_evidence,JSON.parse(f["reference/BASELINE213_ACTIVATION.TEMPLATE.json"]).prior_accounting.historical_evidence));
 ck("no provider native permitted",template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0&&template.provider_restoration.accepted_modules===44);
 ck("runner binding consistent",template.approved_runner_sha256===h.fingerprint(runner).sha256&&template.approved_workflow_sha256===h.fingerprint(f["HOSTED_WORKFLOW.yml.txt"]).sha256);
 store("root215_activation_template",template);
 return {checks:checks.length,all_pass:true,providers:44,parts:90,project_edges:Object.values(imports).reduce((n,a)=>n+a.filter(x=>x!=="Std").length,0),source_changes:0,native_runs:0};
}
