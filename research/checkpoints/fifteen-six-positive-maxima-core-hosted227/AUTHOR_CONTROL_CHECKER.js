function verify227CurrentControls(files,baseline,expectedTarget,scope,H) {
 const checks=[],small=x=>{const s=JSON.stringify(x);return s&&s.length>1200?{whole_value:H.fingerprint(s)}:x;};
 function ck(label,a,b){const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({label,pass,actual:small(a),expected:small(b)});if(!pass)throw Object.assign(Error(label),{checks});}
 const obj=p=>JSON.parse(files[p]),runner=files["HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"];
 const input=obj("INPUT_BINDINGS.json"),template=obj("ACTIVATION.TEMPLATE.json"),closed=obj("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=obj("ACCEPTED_OBJECT_IDENTITIES_51.json"),graph=obj("SOURCE_IMPORT_CLOSURE.json"),delta=obj("EXACT_CONTROLLER_DELTA.json");
 const oldClosed=JSON.parse(baseline["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldIds=JSON.parse(baseline["ACCEPTED_OBJECT_IDENTITIES_50.json"]);
 ck("executed221 baseline runner exact",H.fingerprint(baseline["HOSTED_RUNNER.py"]).git_blob_sha1,"a25d2d3130c50c649736882eadd9c51f24618e91");
 ck("executed221 baseline workflow exact",H.fingerprint(baseline["HOSTED_WORKFLOW.yml.txt"]).git_blob_sha1,"b2e031e302122067b33a3cff55de62f906dff0da");
 ck("runner16 exact groups",delta.runner_groups.length,16);ck("workflow7 exact groups",delta.workflow_groups.length,7);
 ck("runner operation labels",delta.runner_groups.map(x=>x.label),["scope_docstring","packet_root","historical51_identity_pins","exact_source_derived35_provider_selection","sole_generic18_full18_query_contract","historical_identity_count","selected_count","carrier_count","restored_count","final_restoration_count","authority_provider_count","result_schema","success_status","authority_status","actual_recovered_Root797_guard","historical_identity_filename"]);
 ck("workflow operation labels",delta.workflow_groups.map(x=>x.label),["workflow_name","isolated_scope_paths","working_scope227","workflow_step_name","current_runner_pin","historical51_identity_filename","historical51_identity_binding"]);
 for(const [label,old,current,groups]of [["runner",baseline["HOSTED_RUNNER.py"],runner,delta.runner_groups],["workflow",baseline["HOSTED_WORKFLOW.yml.txt"],workflow,delta.workflow_groups]]){
  let forward=old;
  for(const g of groups){ck(label+" forward preimage "+g.label,H.fingerprint(forward),g.whole_before);ck(label+" exact occurrence "+g.label,forward.split(g.before).length-1,g.occurrences);forward=forward.split(g.before).join(g.after);ck(label+" forward postimage "+g.label,H.fingerprint(forward),g.whole_after);}
  ck(label+" complete forward",forward,current);
  let inverse=current;for(const g of [...groups].reverse()){ck(label+" inverse occurrence "+g.label,inverse.split(g.after).length-1,g.occurrences);inverse=inverse.split(g.after).join(g.before);}
  ck(label+" complete executed-baseline inverse",inverse,old);
 }
 const make=new Function(files["METADATA_INVERSE_REFERENCE.js"]+";return makeMetadataInverse;")();
 for(const record of delta.metadata){const before=files[record.before_path],after=files[record.after_path];ck("metadata current full inverse "+record.after_path,make(before,after,H.fingerprint),Object.fromEntries(Object.entries(record).filter(([k])=>!["before_path","after_path"].includes(k))));}
 const selected=JSON.parse(runner.slice(runner.indexOf("SELECTED_PROVIDERS = ")+21,runner.indexOf("TARGETS = ")).trim());
 const targets=JSON.parse(runner.slice(runner.indexOf("TARGETS = ")+10,runner.indexOf("STANDARD_PINS = ")).trim());
 ck("sole complete target contract",targets,[expectedTarget]);ck("target count1",targets.length,1);
 ck("selected provider35 distinct",selected.length,35);ck("selected no duplicates",new Set(selected).size,35);
 ck("same source-derived selected order",selected,graph.topological_order);
 ck("identity51 distinct",ids.objects.length,51);ck("identity51 names distinct",new Set(ids.objects.map(x=>x.module)).size,51);
 ck("all50 historical identity rows exact",ids.objects.slice(0,50),oldIds.objects);
 ck("closed35 exact",closed.objects.length,35);ck("closed35 names",closed.objects.map(x=>x.module),selected);
 ck("all34 inherited carrier rows exact",closed.objects.slice(0,34),oldClosed.objects);
 ck("all34 inherited import rows exact",Object.fromEntries(Object.keys(oldClosed.accepted_imports).map(k=>[k,closed.accepted_imports[k]])),oldClosed.accepted_imports);
 ck("source227 sole221 import",expectedTarget.source_imports,["OneEightLow111FifteenSixReduction"]);
 const actual221source=files["reference/actual221/OneEightLow111FifteenSixReduction.lean.txt"];
 ck("whole accepted221 source pin",H.fingerprint(actual221source).git_blob_sha1,"bff3256ab85d94c2da1c5a9f1a82353955686a93");
 ck("actual221 sole208 import",[...actual221source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["OneEightLow111ZeroNineFiniteRun"]);
 ck("new graph221 edge",closed.accepted_imports.OneEightLow111FifteenSixReduction,["OneEightLow111ZeroNineFiniteRun"]);
 ck("graph provider keys exactly35",Object.keys(closed.accepted_imports).sort(),[...selected].sort());
 const visited=new Set(),active=new Set();
 function visit(name){if(name==="Std")return;if(active.has(name))throw Error("Cycle "+name);if(visited.has(name))return;active.add(name);const edges=closed.accepted_imports[name];if(!edges)throw Error("Missing graph node "+name);for(const dep of edges)visit(dep);active.delete(name);visited.add(name);}
 for(const dep of targets[0].source_imports)visit(dep);
 ck("exact reachable35 dependency union",[...visited].sort(),[...selected].sort());
 ck("whole graph mapping",graph.accepted_imports,closed.accepted_imports);
 ck("current target never provider",selected.includes(expectedTarget.module),false);
 ck("full26 wrapper not selected",selected.some(x=>x.includes("Q4FifteenSix"))||targets.some(x=>x.module.includes("Q4FifteenSix")),false);
 ck("226 generic not imported",selected.includes("SixElevenFutureSupport"),false);
 ck("197 absent from minimal cone",selected.includes("HeadTenTransientReflectedCarries"),false);
 ck("207 absent from minimal cone",selected.includes("OneEightLow111FifteenNineRepeatLower"),false);
 const admission=obj("reference/actual221/ROOT_COMPONENT_ADMISSION.json"),transport=obj("reference/actual221/OBJECT_TRANSPORT.json"),newRow=closed.objects.at(-1),identity=ids.objects.at(-1);
 ck("actual221 admission complete pin",H.fingerprint(files["reference/actual221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1,"11ba739b66d273f31272d9dc966af0ba9bb15923");
 ck("opaque actual221 receipt exact",H.fingerprint(files["reference/actual221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1,"f321e34ce9cf780c6a5c98dbda49337034ae0798");
 ck("actual221 transport complete pin",H.fingerprint(files["reference/actual221/OBJECT_TRANSPORT.json"]).git_blob_sha1,"20c81cd51a8622a120e6a8d66a07cbfe8f9c79ec");
 ck("actual221 generated object joins admission",transport.original_object,admission.actual_generated_object);
 ck("new221 exact object row",newRow.expected_object,{module:admission.module,...admission.actual_generated_object});
 ck("new221 identity exact bytes/SHA/Git/mode",{bytes:identity.bytes,sha256:identity.sha256,git_blob_sha1:identity.git_blob_sha1,permissions:identity.permissions},admission.actual_generated_object);
 ck("original221 actual run unchanged",admission.native.run_id,52504854872);
 ck("new221 exactly9 original parts",newRow.parts,transport.parts.map(x=>({...x,commit:"34a3b0cd8b1764b392ee2e79b79e4b1bd36594b5"})));
 ck("source-reachable raw object total",closed.objects.reduce((n,r)=>n+r.expected_object.bytes,0),78043736);
 ck("ordered encoded parts total",closed.objects.reduce((n,r)=>n+r.parts.length,0),62);
 ck("source-reachable graph totals",{bytes:graph.total_object_bytes,parts:graph.encoded_parts},{bytes:78043736,parts:62});
 ck("manifest complete/unresolved/disabled",{complete:closed.complete,unresolved:closed.unresolved,enabled:closed.activation_enabled},{complete:true,unresolved:[],enabled:false});
 const countStatements=[
 ["historical51",'len(recorded) == 51 and len({row["module"] for row in recorded}) == 51'],
 ["selected35","len(SELECTED_PROVIDERS) == 35 and len(set(SELECTED_PROVIDERS)) == 35"],
 ["carrier35",'len(carriers) == 35 and len({row["module"] for row in carriers}) == 35'],
 ["restore35","len(self.provider_paths) == 35"],
 ["final35",'len(self.report["restored_accepted_objects"]) == 35'],
 ["authority35",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 35']];
 for(const [label,text]of countStatements)ck("actual operative "+label,runner.split(text).length-1,1);
 ck("no stale operative restore34 or47",/len\(self\.provider_paths\) == (34|47)\b/.test(runner),false);
 ck("six metadata count joins",input.count_joins,{historical:51,selected:35,carriers:35,restored:35,finalized:35,authority:35});
 ck("authority restore35",template.provider_restoration.accepted_modules,35);
 ck("only one accepted new target required",runner.split("len(admitted) == 1").length-1,2);
 ck("recorded identity filename current",runner.includes("control/ACCEPTED_OBJECT_IDENTITIES_51.json"),true);
 ck("workflow identity file current twice",workflow.split("ACCEPTED_OBJECT_IDENTITIES_51.json").length-1,2);
 const idPin=H.fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_51.json"]),rPin=H.fingerprint(runner),wPin=H.fingerprint(workflow),clPin=H.fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 ck("runner current custody size/SHA",runner.includes('PHYSICAL_CUSTODY = ('+idPin.bytes+', "'+idPin.sha256+'")'),true);
 ck("runner current custody Git",runner.includes('PHYSICAL_CUSTODY_GIT = "'+idPin.git_blob_sha1+'"'),true);
 ck("workflow current custody size/SHA",workflow.includes('assert len(custody)=='+idPin.bytes+' and hashlib.sha256(custody).hexdigest()=="'+idPin.sha256+'"'),true);
 ck("workflow current runner SHA twice",workflow.split(rPin.sha256).length-1,2);
 ck("template runner SHA",template.approved_runner_sha256,rPin.sha256);ck("template workflow SHA",template.approved_workflow_sha256,wPin.sha256);
 ck("template identity SHA",template.physical_custody_sha256,idPin.sha256);ck("closed identity SHA",closed.physical_custody_sha256,idPin.sha256);
 ck("template complete closed manifest pin",template.closed_manifest_pin,[clPin.bytes,clPin.sha256]);
 ck("current owner797 exact",runner.split('task["agentNumber"] == 797').length-1,1);
 ck("old owner516 not operative",runner.includes('task["agentNumber"] == 516'),false);
 ck("owner nonempty task fence status expiry unchanged",runner.includes('task["owner"] == "bowen"')&&runner.includes('bool(task["taskId"].strip())')&&runner.includes('task["taskId"] == activation["approved_task_id"]')&&runner.includes('task["fence"] >= 1')&&runner.includes('task["status"] == "active"')&&runner.includes('int(time.time() * 1000) < task["expiresAt"]'),true);
 ck("disabled template",template.enabled,false);ck("disabled status",template.status.startsWith("DISABLED_SOLE227"),true);
 for(const key of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])ck("fresh template "+key,template[key],null);
 for(const [key,value]of Object.entries(input.authority))ck("fresh input authority "+key,value,null);
 ck("operative ledger remains unset",template.prior_accounting.all_column50_known_lower_bound_seconds,null);
 ck("known lower latest preparation observation",input.accounting.latest_observed_known_lower_bound,"5553.3050077439926");
 ck("exact total unknown",input.accounting.exact_total,null);ck("70705 unknown retained",input.accounting.unknown_remainder,"UNQUANTIFIED");
 ck("pending223 cost not zero",input.accounting.pending223.wrapper_cost_seconds,null);
 ck("new source/full audit no edit",{source:H.fingerprint(files[input.pin_paths.source]),audit:H.fingerprint(files[input.pin_paths.full_literal_audit])},{source:{bytes:9246,sha256:"aa809bfe4b732ede107d3a85d39f4532f0dc290b347adefb7ad1cc4963685b2c",git_blob_sha1:"135875aa134722f50b301bb98a2386719c97a645",mode:"100644"},audit:{bytes:13054,sha256:"07c263f5c7d7c9efd02254fba4ca6b43b35b132dc65c64b095d81b006b787b33",git_blob_sha1:"99e18b606498cf1fe0ac5a0240d1f37ceda57996",mode:"100644"}});
 for(const kind of ["source","audit"]){
  const path=kind==="source"?input.pin_paths.source:input.pin_paths.full_literal_audit,body=files[path];
  ck(kind+" exact import inventory",[...body.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),expectedTarget[kind+"_imports"]);
  ck(kind+" complete ordered commands",body.split("\n").filter(x=>x.trimStart().startsWith("#")),expectedTarget[kind+"_commands"]);
  ck(kind+" exact2 ordered outputs",expectedTarget[kind+"_queries"].length,2);
 }
 ck("full literal18 one declaration",(files[input.pin_paths.full_literal_audit].match(/^theorem literal_/gm)||[]).length,1);
 ck("input sole target",input.ordered_targets,[expectedTarget]);
 ck("public18/full18 source scope",input.source_scope,{generic_only:true,public_arities:[18],full_literal_arities:[18],literal_declarations:1,source_checks:1,source_axiom_queries:1,audit_checks:1,audit_axiom_queries:1,ordered_outputs:4,wrapper26_selected:false,source_edited:false});
 for(const [key,path]of Object.entries(input.pin_paths))ck("whole current INPUT pin "+key,H.fingerprint(files[path]),input.pins[key]);
 const oldInput=JSON.parse(baseline["INPUT_BINDINGS.json"]),oldTemplate=JSON.parse(baseline["ACTIVATION.TEMPLATE.json"]);
 ck("same600/600 resource envelope",input.resources,oldInput.resources);ck("same actual resource JSON",template.limits,oldTemplate.limits);
 ck("same native runtime map metadata",input.runtime,oldInput.runtime);
 ck("same1471 standard map",files["STANDARD_LIBRARY_PINS.json"],baseline["STANDARD_LIBRARY_PINS.json"]);
 ck("same approved exact helper",files["PUBLIC_EVIDENCE_EXPORT.py"],baseline["PUBLIC_EVIDENCE_EXPORT.py"]);
 ck("helper original pin",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1,"13b175237f43a0599a6207560144fa0b198273df");
 ck("shared failure hook unchanged",input.shared_failure_hook,oldInput.shared_failure_hook);
 ck("strict compile options retained",runner.includes('"-DwarningAsError=true"')&&runner.includes('"-DautoImplicit=false"')&&runner.includes('"-DElab.async=false"'),true);
 ck("same-object replay required",runner.includes("default_same_object_replay"),true);
 ck("full audit gate retained",runner.includes("full_literal_audit")&&runner.includes("spec[\"audit_queries\"]"),true);
 ck("helper remains after finalize",runner.indexOf("run.finalize()")>=0&&runner.lastIndexOf("emit_public_admitted_evidence(")>runner.indexOf("run.finalize()"),true);
 ck("unchanged final cleanup and upload route",workflow.includes("if: always()")&&workflow.includes("if-no-files-found: error")&&workflow.includes("retention-days: 90"),true);
 ck("scope root current",runner.includes('PACKET = "'+scope.root+'"')&&workflow.includes(scope.root+"/ACTIVATION.json"),true);
 ck("dedicated workflow self-binding",workflow.includes(scope.workflow_path),true);
 ck("no operative activation file",Object.keys(files).some(p=>p==="ACTIVATION.json"||p.startsWith(".github/")),false);
 ck("no controller/helper/native execution",Object.values(input.execution).every(x=>x===0),true);
 ck("full old history events retained",obj("PRESERVED_HISTORY.json").events.slice(0,JSON.parse(baseline["PRESERVED_HISTORY.json"]).events.length),JSON.parse(baseline["PRESERVED_HISTORY.json"]).events);
 ck("current history excludes exact-total reset",obj("PRESERVED_HISTORY.json").latest_observation.exact_total_seconds,null);
 ck("opaque receipt not reserialized",obj("PRESERVED_HISTORY.json").raw_native_receipts_reserialized,false);
 return {schema:"p196-native227-current-author-control-comparisons-v1",status:"ALL_CURRENT_CONTROL_DATA_COMPARISONS_PASS",checks,count:checks.length,failed:checks.filter(x=>!x.pass),native:0,provider_compile_replay:0,source_proof_suite:0,old_control_suite:0};
}