function verifyRetryCurrent(base, files, delta, target, configuration, H) {
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail:detail===undefined?null:detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(files[p]),pin=p=>H.fingerprint(files[p]);
 function applyText(s,ops,reverse){for(const op of reverse?[...ops].reverse():ops){const from=reverse?op.after:op.before,to=reverse?op.before:op.after;check((reverse?"inverse:":"forward:")+op.label,s.split(from).length-1===op.count);s=s.split(from).join(to);}return s;}
 check("runner six groups",delta.runner_operations.length===6);
 check("workflow five groups",delta.workflow_operations.length===5);
 check("runner whole forward",applyText(base["HOSTED_RUNNER.py"],delta.runner_operations,false)===files["HOSTED_RUNNER.py"]);
 check("runner whole inverse",applyText(files["HOSTED_RUNNER.py"],delta.runner_operations,true)===base["HOSTED_RUNNER.py"]);
 check("workflow whole forward",applyText(base["HOSTED_WORKFLOW.yml.txt"],delta.workflow_operations,false)===files["HOSTED_WORKFLOW.yml.txt"]);
 check("workflow whole inverse",applyText(files["HOSTED_WORKFLOW.yml.txt"],delta.workflow_operations,true)===base["HOSTED_WORKFLOW.yml.txt"]);
 for(const doc of delta.metadata.documents){
  const before=JSON.parse(base[doc.after_path]),after=J(doc.after_path);
  const apply=(obj,rev)=>{obj=JSON.parse(JSON.stringify(obj));for(const op of rev?[...doc.operations].reverse():doc.operations){const kind=rev?(op.kind==="add"?"remove":op.kind==="remove"?"add":"replace"):op.kind,pre=rev?op.after:op.before,post=rev?op.before:op.after;if(kind!=="add"&&!same(obj[op.key],pre))throw Error("metadata preimage "+doc.id+" "+op.key);if(kind==="remove")delete obj[op.key];else obj[op.key]=post;}const out={};for(const k of rev?doc.before_key_order:doc.after_key_order)out[k]=obj[k];return JSON.stringify(out,null,2)+"\n";};
  check("metadata forward "+doc.id,apply(before,false)===files[doc.after_path]);
  check("metadata inverse "+doc.id,apply(after,true)===base[doc.after_path]);
  check("metadata preimage body "+doc.id,files[doc.before_path]===base[doc.after_path]);
 }
 check("8 metadata groups",delta.metadata.document_count===8&&delta.metadata.documents.length===8);
 check("79 metadata operations",delta.metadata.operation_count===79);
 const input=J("INPUT_BINDINGS.json"),template=J("ACTIVATION.TEMPLATE.json"),graph=J("SOURCE_IMPORT_CLOSURE.json"),closed=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),identity=J("ACCEPTED_OBJECT_IDENTITIES_52.json");
 for(const [name,path]of Object.entries(input.pin_paths)){const p=pin(path),q=input.pins[name];check("current pin "+name,q.path===path&&p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===q.git_blob_sha1);}
 const runner=files["HOSTED_RUNNER.py"],wf=files["HOSTED_WORKFLOW.yml.txt"];
 const start=runner.indexOf("TARGETS = "),end=runner.indexOf("\nSTANDARD_PINS =",start);
 const parsed=JSON.parse(runner.slice(start+"TARGETS = ".length,end));
 check("sole complete current TARGETS",same(parsed,[target]));
 check("TARGET_SPEC exact",same(J("TARGET_SPEC.json"),[target]));
 check("input target exact",same(input.ordered_targets,[target]));
 const sourcePath="source/OneEightLow111MatchedEightSecondSuccessor.lean.txt",auditPath="source/OneEightLow111MatchedEightSecondSuccessorAudit.lean.txt";
 check("exact source11918",pin(sourcePath).bytes===11918&&pin(sourcePath).sha256==="84c5a46801aab21803e5e96ab5ea6be35da4c3ab57922290daea370684dc903a"&&pin(sourcePath).git_blob_sha1==="8693203476e2f9b2812f24b63c9ad54c61f0a85b");
 check("full audit whole unchanged",files[auditPath]===base[auditPath]&&pin(auditPath).git_blob_sha1==="74b091ab184ed581766c3ac3e84031f0934148a6");
 check("source target exact",same(target.source_pin,[pin(sourcePath).bytes,pin(sourcePath).sha256])&&target.source_git_sha1===pin(sourcePath).git_blob_sha1);
 check("audit target exact",same(target.audit_pin,[pin(auditPath).bytes,pin(auditPath).sha256])&&target.audit_git_sha1===pin(auditPath).git_blob_sha1);
 const commands=s=>s.split("\n").map(x=>x.trim()).filter(x=>/^#(?:check|print axioms)\b/.test(x));
 check("four current source commands",same(commands(files[sourcePath]),target.source_commands)&&target.source_commands.length===4);
 check("four current audit commands",same(commands(files[auditPath]),target.audit_commands)&&target.audit_commands.length===4);
 check("query inventory whole unchanged",files["QUERY_INVENTORY.json"]===base["QUERY_INVENTORY.json"]);
 const oldTarget=JSON.parse(base["TARGET_SPEC.json"])[0];
 for(const key of ["source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])check("unchanged target field "+key,same(target[key],oldTarget[key]));
 check("exact52 identity whole",files["ACCEPTED_OBJECT_IDENTITIES_52.json"]===base["ACCEPTED_OBJECT_IDENTITIES_52.json"]&&identity.objects.length===52);
 const oldClosed=JSON.parse(base["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldGraph=JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]);
 check("36 original carrier rows exact",closed.objects.length===36&&same(closed.objects,oldClosed.objects));
 check("accepted provider graph exact",same(closed.accepted_imports,oldClosed.accepted_imports)&&same(graph.accepted_imports,oldGraph.accepted_imports));
 check("72 original part pins",closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 const selected=JSON.parse(runner.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
 const objectMap=Object.fromEntries(identity.objects.map(x=>[x.module,x]));
 check("36 selected unique",selected.length===36&&new Set(selected).size===36);
 check("81937768 raw provider bytes",selected.reduce((n,name)=>n+objectMap[name].bytes,0)===81937768);
 check("no new target as provider",!selected.includes(target.module));
 const seen=new Set();function visit(name){if(name==="Std"||seen.has(name))return;seen.add(name);const deps=closed.accepted_imports[name];if(!Array.isArray(deps))throw Error("Unresolved import "+name);for(const d of deps)visit(d);}
 for(const dep of target.source_imports)visit(dep);
 check("exact minimal36 reachable",seen.size===36&&selected.every(x=>seen.has(x)));
 check("closed target and identity pins",same(closed.target_order,[target.module])&&closed.physical_custody_sha256===pin("ACCEPTED_OBJECT_IDENTITIES_52.json").sha256);
 check("closed current graph pin",same(closed.provenance.graph,pin("SOURCE_IMPORT_CLOSURE.json")));
 const counts=J("COUNT_JOIN_EVIDENCE.json");check("six literal counts",same(counts.counts,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 for(const gate of counts.gates)check("actual executable count "+gate.name,runner.split("\n")[gate.line-1]===gate.text&&gate.text.includes(gate.selector));
 check("template provider count36",template.provider_restoration.accepted_modules===36&&template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0);
 check("input six counts",same(input.count_joins,counts.counts));
 check("input provider scope exact",same(input.provider_selection,JSON.parse(base["INPUT_BINDINGS.json"]).provider_selection));
 check("template disabled fresh task",template.enabled===false&&template.task===null&&template.approved_task_id===null&&template.activation_id===null&&template.current_control_review_pin===null&&template.approved_preparation_commit===null);
 check("fresh input authority all null",Object.values(input.authority).every(x=>x===null));
 check("actual797 guard retained",runner.includes('task.get("agentNumber") == 797'));
 check("runner and workflow pin joins",template.approved_runner_sha256===pin("HOSTED_RUNNER.py").sha256&&template.approved_workflow_sha256===pin("HOSTED_WORKFLOW.yml.txt").sha256&&wf.split(pin("HOSTED_RUNNER.py").sha256).length-1===2);
 check("manifest template pin",same(template.closed_manifest_pin,[pin("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").bytes,pin("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").sha256]));
 check("fresh scope and workflow",input.proposed_root===configuration.root&&input.proposed_workflow===configuration.workflowPath&&runner.includes('PACKET = "'+configuration.root+'"')&&wf.includes(configuration.root+"/ACTIVATION.json")&&wf.includes(configuration.workflowPath));
 check("resources exact",same(input.resources,JSON.parse(base["INPUT_BINDINGS.json"]).resources)&&same(template.limits,JSON.parse(base["ACTIVATION.TEMPLATE.json"]).limits)&&input.resources.cpu_seconds===600&&input.resources.wall_seconds===600);
 check("outer budgets unchanged",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14&&wf.includes("timeout-minutes: 13"));
 for(const span of configuration.protected_spans){const part=s=>{const a=s.indexOf(span.start_anchor),b=s.indexOf(span.end_anchor,a+span.start_anchor.length);if(a<0||b<0)throw Error("span "+span.name);return s.slice(a,b);};check("protected "+span.name,part(runner)===part(base["HOSTED_RUNNER.py"]));}
 const bs=configuration.bootstrap_span,bpart=s=>s.slice(s.indexOf(bs.start_anchor),s.indexOf(bs.end_anchor,s.indexOf(bs.start_anchor)+bs.start_anchor.length));
 check("transport02 retry whole exact",bpart(wf)===bpart(base["HOSTED_WORKFLOW.yml.txt"]));
 check("current source authority52/9",J("CURRENT_SOURCE_AUTHORITY.json").current_peer.comparisons===52&&J("CURRENT_SOURCE_AUTHORITY.json").current_peer.assessments===9);
 check("prior source158/18 retained",same(J("CURRENT_SOURCE_AUTHORITY.json").prior_full_mathematical_authority,JSON.parse(base["CURRENT_SOURCE_AUTHORITY.json"])));
 check("historical actual229 controls whole",files["reference/original229/ACTUAL_RUNNER.py"]===base["HOSTED_RUNNER.py"]&&files["reference/original229/ACTUAL_WORKFLOW.yml.txt"]===base["HOSTED_WORKFLOW.yml.txt"]);
 check("original failed source retained",files["failure/original229/ORIGINAL_FAILED_SOURCE.lean.txt"]===base[sourcePath]);
 check("old consumed activation separate",pin("reference/original229/ACTUAL_ACTIVATION.json").git_blob_sha1==="14a1afb92a70b06f9b974f3afc7af88b73bc4390");
 const acct=J("CURRENT_ACCOUNTING_OBSERVATION.json"),failure=J("ORIGINAL229_FAILURE_CUSTODY.json");
 check("known preparation observation",acct.known_lower_bound_seconds==="5829.4234324899926");
 check("exactnull permanent70705",acct.exact_total_seconds===null&&acct.old70705==="INTERRUPTED_UNKNOWN"&&acct.unknown_remainder==="UNQUANTIFIED");
 check("failed229 whole pending not zero",failure.actual_whole_wrapper_seconds===null&&failure.complete_public_receipt===null&&failure.closed_leaf_seconds==="158.302853161"&&failure.leaf_added_separately===false&&failure.unknown_cost_is_not_zero===true);
 check("receipt required before activation",template.required_original229_complete_receipt_and_charge_before_activation===true);
 check("no current claim or admitted object",template.task===null&&failure.accepted_outputs.length===0);
 check("no operative ACTIVATION body",files["ACTIVATION.json"]===undefined);
 return {schema:"p196-sole229r1-new-author-current-comparisons-v1",comparisons:rows.length,failed:rows.filter(x=>!x.pass),rows};
}
