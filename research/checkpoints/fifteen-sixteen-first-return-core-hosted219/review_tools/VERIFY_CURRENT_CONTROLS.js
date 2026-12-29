
function verify219Controls(files,H,applySpans,metadata){
 const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const basePrefix="reference/baseline217/",r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],oldR=files[basePrefix+"HOSTED_RUNNER.py"],oldW=files[basePrefix+"HOSTED_WORKFLOW.yml.txt"];
 const delta=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]),input=JSON.parse(files["INPUT_BINDINGS.json"]),template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]),manifest=JSON.parse(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldManifest=JSON.parse(files[basePrefix+"CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),graph=JSON.parse(files["SOURCE_IMPORT_CLOSURE.json"]),oldGraph=JSON.parse(files[basePrefix+"SOURCE_IMPORT_CLOSURE.json"]),identity=JSON.parse(files["ACCEPTED_OBJECT_IDENTITIES_49.json"]);
 const target=input.ordered_targets[0],mod="OneEightLow111FifteenSixteenFirstReturn";
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=H.fingerprint;
 ck("exact five runner transforms",delta.runner.groups.length===5);
 ck("whole runner forward",applySpans(oldR,delta.runner.groups)===r);
 ck("whole runner inverse",applySpans(r,delta.runner.groups,true)===oldR);
 ck("exact five workflow transforms",delta.workflow.groups.length===5);
 ck("whole workflow forward",applySpans(oldW,delta.workflow.groups)===w);
 ck("whole workflow inverse",applySpans(w,delta.workflow.groups,true)===oldW);
 for(const[path,d]of Object.entries(delta.metadata)){
  ck("metadata whole forward "+path,metadata.apply(files[d.before_path],d.operations,d.after_key_order_shape)===files[path]);
  ck("metadata whole inverse "+path,metadata.apply(files[path],d.operations,d.before_key_order_shape,true)===files[d.before_path]);
 }
 const selectedBlock=r.slice(r.indexOf("SELECTED_PROVIDERS = ")+21,r.indexOf("\nTARGETS = "));
 const selected=JSON.parse(selectedBlock);
 const targetBlock=r.slice(r.indexOf("TARGETS = ")+10,r.indexOf("\nSTANDARD_PINS = "));
 const targets=JSON.parse(targetBlock);
 ck("sole actual Python-data target",targets.length===1&&same(targets,[target])&&target.module===mod);
 ck("TARGETS has no Python-null boolean token hazard",!/(?:^|[:,\[]\s*)(?:null|true|false)(?=\s*[,\]}])/m.test(targetBlock));
 ck("no old or wrapper target",!targets.some(x=>x.module==="OneEightLow111FifteenFifteenSmallReturn"||x.module.startsWith("OneEightLow111Q4")));
 ck("selected provider list unchanged",selectedBlock===oldR.slice(oldR.indexOf("SELECTED_PROVIDERS = ")+21,oldR.indexOf("\nTARGETS = ")));
 ck("source closure selected47",selected.length===47&&new Set(selected).size===47&&same(selected,graph.topological_order));
 ck("recorded identities49",identity.objects.length===49&&new Set(identity.objects.map(x=>x.module)).size===49);
 ck("47 carrier rows 95 parts",manifest.objects.length===47&&manifest.objects.reduce((n,x)=>n+x.parts.length,0)===95);
 ck("complete exact unambiguous union",manifest.complete===true&&manifest.unresolved.length===0&&same(manifest.objects.map(x=>x.module),selected));
 ck("target is not already a provider",!selected.includes(mod)&&!selected.includes("OneEightLow111FifteenFifteenSmallReturn"));
 ck("manifest target order",same(manifest.target_order,[mod]));
 ck("47 graph rows unchanged",same(manifest.accepted_imports,oldManifest.accepted_imports)&&same(graph.accepted_imports,oldGraph.accepted_imports));
 ck("selected topological rows unchanged",same(graph.topological_order,oldGraph.topological_order));
 ck("46original plus actual207",graph.original_selected===46&&graph.new_Root_admitted_provider==="OneEightLow111FifteenNineRepeatLower"&&graph.selected_total===47);
 const byId=Object.fromEntries(identity.objects.map(x=>[x.module,x]));
 let raw=0;
 manifest.objects.forEach((row,i)=>{
  ck("unchanged accepted carrier row "+row.module,same(row,oldManifest.objects[i]));
  ck("unchanged accepted import row "+row.module,same(graph.accepted_imports[row.module],oldGraph.accepted_imports[row.module]));
  const id=byId[row.module],obj=row.expected_object;raw+=obj.bytes;
  ck("recorded exact object binding "+row.module,!!id&&id.bytes===obj.bytes&&id.sha256===obj.sha256&&id.git_blob_sha1===obj.git_blob_sha1&&id.permissions===obj.permissions&&id.binding_match===true&&id.symlink===false);
 });
 ck("same original raw byte total",raw===90977656&&graph.total_object_bytes===raw);
 const seen=new Set(),externalSeen=new Set();function walk(n){if(n==="Std"){externalSeen.add(n);return;}if(seen.has(n))return;if(!Object.hasOwn(graph.accepted_imports,n))throw Error("Missing import "+n);for(const d of graph.accepted_imports[n])walk(d);seen.add(n);}
 target.source_imports.forEach(walk);
 ck("exact reachable47 closure",seen.size===47&&selected.every(x=>seen.has(x)));
 ck("only pinned external Std import",externalSeen.size===1&&externalSeen.has("Std")&&input.runtime.standard_objects===1471);
 const countRules=[
 ["recorded",49,/require\(len\(recorded\) == (\d+) and/],
 ["selected",47,/require\(len\(SELECTED_PROVIDERS\) == (\d+) and/],
 ["carrier",47,/require\(len\(carriers\) == (\d+) and/],
 ["restored",47,/require\(len\(self\.provider_paths\) == (\d+),/],
 ["finalized",47,/len\(self\.report\["restored_accepted_objects"\]\) == (\d+)\)/],
 ["grant",47,/"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": (\d+),/]
 ];
 const countEvidence=[];
 for(const[label,n,re]of countRules){const match=re.exec(r);ck("explicit live count "+label,!!match&&Number(match[1])===n);countEvidence.push({label,expected:n,actual:match?Number(match[1]):null,exact_current_span:match?.[0]});}
 ck("template admitted provider count47",template.provider_restoration.accepted_modules===47&&template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0);
 ck("sole final success count",r.includes('return len(admitted) == 1')&&r.includes('if len(admitted) == 1 else'));
 const source=files["source/"+mod+".lean.txt"],audit=files["source/"+mod+"Audit.lean.txt"],sourceP=fp(source),auditP=fp(audit);
 ck("current unchanged source pin",sourceP.git_blob_sha1==="853b342933c232dc9fb41b2ab3b5ce4c1a53da1a"&&same(target.source_pin,[sourceP.bytes,sourceP.sha256])&&target.source_git_sha1===sourceP.git_blob_sha1);
 ck("current unchanged full audit pin",auditP.git_blob_sha1==="df4258ce0150cfcf152d7190f2c5f72aecc8633d"&&same(target.audit_pin,[auditP.bytes,auditP.sha256])&&target.audit_git_sha1===auditP.git_blob_sha1);
 for(const[k,body,imports,commands,queries,ns]of [
  ["source",source,target.source_imports,target.source_commands,target.source_queries,"P196.Research."+mod],
  ["audit",audit,target.audit_imports,target.audit_commands,target.audit_queries,"P196.Research."+mod+"LiteralAudit"]
 ]){
  const actualImports=[...body.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]),actualCommands=body.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  ck("actual exact import inventory "+k,same(actualImports,imports));
  ck("actual exact query command inventory "+k,same(actualCommands,commands)&&actualCommands.length===2);
  const actualQueries=actualCommands.map(x=>x.startsWith("#check ")?["check",ns+"."+x.slice(7)]:["axioms",ns+"."+x.slice(14)]);
  ck("actual exact qualified output inventory "+k,same(actualQueries,queries));
  ck("exact namespace "+k,body.includes("namespace "+ns+"\n")&&body.includes("end "+ns));
 }
 ck("one full literal declaration",target.literal_declarations===1&&(audit.match(/^theorem literal_/gm)||[]).length===1);
 const peer=JSON.parse(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]);
 ck("genuine204/18 source authority reused",peer.current_evidence.independent_comparisons_pass===204&&peer.current_evidence.independent_comparisons_fail===0&&peer.current_evidence.manual_proof_type_assessments===18);
 ck("actual source peer publication bound",target.source_review_commit==="7013abd498b587cfcdf72397e8074ff2928663c6"&&target.source_review_blob===fp(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1);
 const pinPaths={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",source:"source/"+mod+".lean.txt",full_literal_audit:"source/"+mod+"Audit.lean.txt",source_handoff:"reference/source_peer/SOURCE_HANDOFF.json",source_readback:"reference/source_peer/SOURCE_READBACK.json",identity49:"ACCEPTED_OBJECT_IDENTITIES_49.json",closed47:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",standard_library:"STANDARD_LIBRARY_PINS.json",parent207_admission:"accepted207/ROOT_COMPONENT_ADMISSION.json",parent207_transport:"accepted207/OBJECT_TRANSPORT.json",parent207_data_binding:"accepted207/PROVIDER_CARRIER_DATA_BINDING.json",current_source_peer:"reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json",source_peer_descriptor:"reference/source_peer/PEER_COMPLETE.json",source_peer_readback:"reference/source_peer/PEER_READBACK.json"};
 for(const[k,p]of Object.entries(pinPaths))ck("complete current input pin "+k,same(input.pins[k],fp(files[p])));
 ck("input pins count17",Object.keys(input.pins).length===17);
 ck("workflow exact runner pin twice",w.split(fp(r).sha256).length===3&&template.approved_runner_sha256===fp(r).sha256);
 ck("template exact workflow pin",template.approved_workflow_sha256===fp(w).sha256);
 ck("template exact manifest",same(template.closed_manifest_pin,[fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 ck("workflow dedicated push only",w.includes("research/checkpoints/fifteen-sixteen-first-return-core-hosted219/ACTIVATION.json")&&!w.includes("hosted217"));
 ck("workflow fixed existing branch",w.includes("p196-custody/f86-v163-recovery")&&w.includes("permissions: {}")&&w.includes("cancel-in-progress: false"));
 ck("native resource limits unchanged",same(template.limits,JSON.parse(files[basePrefix+"ACTIVATION.TEMPLATE.json"]).limits)&&same(input.resources,template.limits));
 ck("runner wall reserve budgets unchanged",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9")&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
 ck("same mandatory artifact block",w.slice(w.indexOf("      - name: Preserve complete actual evidence")).replaceAll("fifteen-sixteen-first-return-core","fifteen-fifteen-small-return-core")===oldW.slice(oldW.indexOf("      - name: Preserve complete actual evidence")));
 ck("whole approved helper exact in runner",r.includes(files["PUBLIC_EVIDENCE_EXPORT.py"].trim())&&oldR.includes(files["PUBLIC_EVIDENCE_EXPORT.py"].trim()));
 ck("whole approved failure hook exact",r.includes(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"].trim())&&oldR.includes(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"].trim()));
 ck("all finalize and helper call code unchanged",r.slice(r.indexOf("def main("))===oldR.slice(oldR.indexOf("def main(")));
 ck("helper after finalization and failure hook before it",r.lastIndexOf("emit_leaf_failure_excerpt(run.report, evidence)")<r.lastIndexOf("complete = run.finalize()")&&r.lastIndexOf("complete = run.finalize()")<r.lastIndexOf("emit_public_admitted_evidence("));
 const history=JSON.parse(files["PRESERVED_HISTORY.json"]),oldHistory=JSON.parse(files[basePrefix+"PRESERVED_HISTORY.json"]);
 ck("all original events preserved as exact prefix",same(history.events.slice(0,oldHistory.events.length),oldHistory.events));
 ck("only one current accounting snapshot appended",history.events.length===oldHistory.events.length+1);
 ck("latest lower bound4964 retained",history.latest_observation.known_lower_bound_seconds==="4964.8650550499926"&&input.accounting.latest_observed_known_lower_bound==="4964.8650550499926");
 ck("permanent unknown and exact null retained",history.latest_observation.exact_total_seconds===null&&history.latest_observation.old70705==="INTERRUPTED_UNKNOWN"&&history.latest_observation.unknown_remainder==="UNQUANTIFIED"&&input.accounting.exact_total===null);
 ck("fresh operative ledger unset",template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.all_column50_known_lower_bound_seconds===null&&input.accounting.fresh_activation_known_lower_bound===null);
 ck("disabled fresh authority",template.enabled===false&&template.task===null&&template.approved_task_id===null&&template.activation_id===null&&template.current_control_review_pin===null&&template.approved_preparation_commit===null&&Object.values(input.authority).every(x=>x===null));
 ck("fresh dedup not presumed",template.deduplication.no_other_selected_target_launch_active===false&&template.deduplication.no_observed_selected_target_acceptance===false&&template.deduplication.selected_target_scope_checked===false);
 ck("no actual activation body",!Object.keys(files).some(p=>p==="ACTIVATION.json"));
 const oldPeer=JSON.parse(files[basePrefix+"ROOT_CURRENT_CONTROL_REVIEW.json"]),admission=JSON.parse(files[basePrefix+"ROOT_COMPONENT_ADMISSION.json"]);
 ck("genuine baseline672/9 retained",oldPeer.current_comparisons.pass===672&&oldPeer.current_comparisons.fail===0&&oldPeer.manual_assessments.length===9);
 ck("actual217 three successful gates retained",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.actual_gate_commands.length===3&&admission.actual_gate_commands.every(x=>x.returncode===0));
 ck("original215 control failure retained as whole receipt",fp(files["history/actual215/ORIGINAL_FAILED_CONTROL_RECEIPT.json"]).git_blob_sha1==="295dd8629d38805ca042cd983100f228430e11f3");
 ck("source and old suite execution counters zero",Object.values(input.execution).every(x=>x===0));
 return {checks,count_evidence:countEvidence,source_query_inventory:target,provider_count:47,identity_count:49,part_count:95,raw_bytes:raw,input_pin_paths:pinPaths};
}
