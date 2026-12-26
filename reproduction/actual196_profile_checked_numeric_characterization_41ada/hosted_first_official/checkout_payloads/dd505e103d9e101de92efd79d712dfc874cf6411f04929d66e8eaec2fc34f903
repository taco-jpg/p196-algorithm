function validate(s,H) {
 const checks=[], check=(label,ok)=>{checks.push({label,pass:!!ok});if(!ok){const e=Error(label);e.checks=checks;throw e;}},J=JSON.stringify;
 const base=JSON.parse(s.F["reference/accepted_numeric_first_official_requirements.json"]),known=JSON.parse(s.F["reference/accepted_numeric_import_inventory.json"]),rec=JSON.parse(s.F["reference/recovered_dependency_inventory.json"]);
 const rows=new Map(s.inventory.modules.map(r=>[r.module,r])),dest=new Map(s.requirements.destinations.map(r=>[r.path,r]));
 check("unique complete imports",rows.size===s.inventory.modules.length&&rows.size===87);check("sole target excluded",!rows.has(s.inventory.module));
 for(const old of known.modules){const cur=rows.get(old.module);for(const[k,v]of Object.entries(old))check("original import "+old.module+" "+k,J(cur[k])===J(v));}
 for(const row of rec.modules){const exp=JSON.parse(J(row));if(exp.module.endsWith(".ClauseSemantics")){exp.source="anchored_successor_normalization/native/"+exp.source;exp.object="anchored_successor_normalization/native/"+exp.object;}check("completed import exact "+row.module,J(rows.get(row.module))===J(exp));}
 const reached=new Set(),todo=[...s.inventory.direct_imports];while(todo.length){const n=todo.pop();if(reached.has(n))continue;check("closed import "+n,rows.has(n));reached.add(n);todo.push(...rows.get(n).direct_p196_imports);}check("exact transitive 87",reached.size===87);
 for(const old of base.destinations)check("original destination "+old.path,J(dest.get(old.path))===J(old));
 for(const[k,v]of Object.entries(base.contents))check("original payload "+k,J(s.requirements.contents[k])===J(v));
 check("original artifact descriptors",J(s.requirements.artifacts)===J(base.artifacts));check("original runtime descriptor",J(s.requirements.runtime)===J(base.runtime));
 for(const row of s.requirements.destinations){const v=s.requirements.contents[row.content_key];check("restoration binding "+row.path,row.content_key===row.sha256&&v?.sha256===row.sha256&&v.bytes===row.bytes);check("owned destination "+row.path,row.path.startsWith(s.ROOT+"/")&&!row.path.includes("/../")&&!row.path.includes("\\"));}
 for(const row of rows.values())for(const[k,bytes]of[["source","source_bytes"],["object","object_bytes"]]){const d=dest.get(s.ROOT+"/"+row[k]);check("accepted installed pair "+row.module+" "+k,d?.sha256===row[k+"_sha256"]&&d?.bytes===row[bytes]);}
 check("fresh runtime disjoint",!s.requirements.destinations.some(x=>x.path===s.D+"/hosted_runtime"||x.path.startsWith(s.D+"/hosted_runtime/")));
 const target=s.ROOT+"/anchored_successor_normalization/native/lean/"+s.inventory.module.replaceAll(".","/");
 check("target source absent before install",!dest.has(target+".lean"));check("target object absent",!dest.has(target+".olean"));
 const pri=JSON.parse(s.F["actual_dependency_evidence/numeric/primary.json"]),full=JSON.parse(s.F["actual_dependency_evidence/numeric/independent_review.json"]),off=JSON.parse(s.F["actual_dependency_evidence/numeric/official.json"]),inv=JSON.parse(s.F["actual_dependency_evidence/numeric/invocation.json"]),cr=JSON.parse(s.F["actual_dependency_evidence/numeric/compile.json"]);
 check("Numeric root complete same record",J(full.module)===J(pri.modules[0]));check("actual Numeric schema",pri.schema==="p196-compact-numeric-original-full-result-v1"&&Array.isArray(pri.incomplete_modules)&&pri.incomplete_modules.length===0);
 for(const map of [pri.protected_inputs,inv.protected_before,inv.protected_after,cr.protected_inputs_before,cr.protected_inputs_after])for(const[k,v]of Object.entries(map)){const abs=k.startsWith("/")?k:s.ROOT+"/"+k;check("retained actual Numeric protected pin "+abs,dest.get(abs)?.sha256===v);}
 const canon=x=>J(Object.fromEntries(Object.entries(x).sort(([a],[b])=>a.localeCompare(b)))),np={...pri.accepted_module_pins,[pri.modules[0].module]:{source:pri.modules[0].source_sha256,object:pri.modules[0].object_sha256}};
 check("Numeric same-object closure",canon(np)===canon(off.before)&&canon(np)===canon(off.after)&&canon(np)===canon(inv.expected_closure));
 for(const[k,v]of Object.entries(np))check("same accepted pair "+k,rows.get(k)?.source_sha256===v.source&&rows.get(k)?.object_sha256===v.object);
 const source=s.F["compile_source/ProfileFactoredNumericCorrespondence.lean.txt"],ns=s.endpointPlan.namespace,short=[...source.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),eps=short.map(e=>ns+"."+e);
 check("four ordered source endpoints",J(eps)===J(s.plan.endpoints)&&eps.length===4);
 check("source namespace",source.includes("namespace "+ns+"\n")&&source.endsWith("end "+ns+"\n"));
 check("source unchanged 18475",H.describe(source).bytes===18475&&H.sha256(source)==="e663e5d58c4ae7e62a60e6616f95fe2232cb2d4dbbd3bd827ae55827146a16c3");
 check("exact two source imports",J(source.split("\n").filter(l=>l.startsWith("import P196.")).flatMap(l=>l.trim().split(/\s+/).slice(1)))===J(s.inventory.direct_imports));
 check("no NativeWitness direct target dependency",!s.inventory.direct_imports.some(n=>n.endsWith(".ProfileCompactNativeWitness")));
 check("native enablement remains false",s.plan.native_enablement_bound===false&&s.plan.native_queries===0);
 const cl=s.contracts.clause_semantics,bd=s.binding.clause_semantics,report=JSON.parse(s.F[bd.verification.path]),selector=JSON.parse(s.F[bd.selector.path]),pub=JSON.parse(s.F[bd.published_acceptance.path]),custody=JSON.parse(s.F[bd.custody.path]),objects=JSON.parse(s.F[bd.accepted_objects.path]),objectrow=objects.modules.find(x=>x.module===cl.module);
 check("ClauseSemantics actual 22 qualified endpoints",J(report.endpoint_audits.NativeCNFClauseCompleteness.requested.slice(0,22))===J(cl.endpoints)&&cl.endpoints.length===22);
 check("ClauseSemantics source short audit arguments",J([...s.F[bd.source.path].matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]))===J(cl.short_endpoints));
 check("ClauseSemantics original accepted key",report.phases.kernel_replay.accepted_module_keys[cl.module]===cl.accepted_module_key&&objectrow.accepted_key===cl.accepted_module_key&&custody.recomputed_accepted_module_key===cl.accepted_module_key);
 check("ClauseSemantics exact published acceptance selector",J(selector.value)===J(pub.extensions[11])&&selector.source_file.sha256===H.sha256(s.F[bd.published_acceptance.path]));
 for(const role of ["source","trace","object"]){const d=bd[role],name=role==="source"?"source.lean":role==="trace"?"module.trace":"module.olean";check("ClauseSemantics original member "+role,objectrow.files[name].sha256===d.sha256&&objectrow.files[name].bytes===d.bytes&&cl[role+"_sha256"]===d.sha256);}
 check("ClauseSemantics report digest",H.sha256(s.F[bd.verification.path])===cl.report_sha256&&objects.report_sha256===cl.report_sha256);
 const p=s.plan,files={"workflow_sha256":"workflow.yml.draft","source_api_review_sha256":"compile_source/independent_source_API_review.json","source_preparation_review_sha256":"compile_source/independent_source_API_review.json","parent_source_inventory_sha256":"history/parent_source_inventory.json","harness_sha256":"compile_source/harness/compile_new_module.py","execution_inputs_sha256":"compile_source/harness/execution_inputs.json","inventory_sha256":"compile_source/harness/import_inventory.json","endpoint_plan_sha256":"compile_source/harness/endpoint_plan.json","compile_contract_sha256":"compile_source/first_compile_contract.json","dependency_guard_sha256":"require_actual_dependencies.py","dependency_binding_sha256":"dependency_binding.json","acceptance_contracts_sha256":"acceptance_contracts.json","requirements_sha256":"requirements.json","restorer_sha256":"restore_inputs.py","installer_sha256":"install_new_source.py","runtime_restorer_sha256":"helpers/restore_runtime_portable.py","artifact_downloader_sha256":"helpers/download_bootstrap_artifacts.py"};
 for(const[k,path]of Object.entries(files))check("plan named file "+path,p[k]===H.sha256(s.F[path]));
 for(const row of p.compile_source_files)check("compile source row "+row.path,row.sha256===s.A["compile_source/"+row.path].sha256&&row.bytes===s.A["compile_source/"+row.path].bytes);
 const runner=s.F["run_first_compile.py"],guard=s.F["require_actual_dependencies.py"],installer=s.F["install_new_source.py"],restorer=s.F["restore_inputs.py"],harness=s.F["compile_source/harness/compile_new_module.py"];
 check("runner exact plan constant",runner.includes("PLAN_SHA = '"+H.sha256(s.F["plan.json"])+"'"));
 check("restorer exact requirements constant",restorer.includes("REQUIREMENTS_SHA = '"+p.requirements_sha256+"'"));
 check("installer exact contract constant",installer.includes("hexdigest()=='"+p.compile_contract_sha256+"'"));
 check("harness exact execution-input constant",harness.includes('"'+p.execution_inputs_sha256+'"'));
 check("both postcompile source size gates",runner.split("plan['source_sha256'], 18475").length-1===2);
 check("both runner endpoint-count gates",runner.includes("review['endpoint_count'] == 4")&&runner.includes("plan['endpoint_count'] == 4"));
 check("exact runner ordered endpoints",runner.includes("plan['endpoints'] == ["+p.endpoints.map(x=>"'"+x+"'").join(", ")+"]"));
 for(const[path,constant]of [["reference/original_source_record.json","BOUNDARY_SHA"],["reference/accepted_numeric_import_inventory.json","INVENTORY_SHA"],["reference/recovered_dependency_inventory.json","IMPORT_PINS_SHA"],["reference/accepted_numeric_first_official_requirements.json","BASE_REQUIREMENTS_SHA"],["compile_source/independent_source_API_review.json","SOURCE_REVIEW_SHA"]])check("guard named constant "+path,guard.includes(constant+" = '"+H.sha256(s.F[path])+"'"));
 for(const[path,row]of Object.entries(s.A)){if(s.F[path]!==undefined){const d=H.describe(s.F[path]);check("packet identity "+path,d.git_blob===row.git_blob&&d.sha256===row.sha256&&d.bytes===row.bytes);}}
 check("new IDs remain unbound",["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"].every(k=>p[k]===null));
 check("strict one-target resource contract",p.module_count===1&&p.endpoint_count===4&&p.hosted_target_compile_limit===1&&p.first_timeout_seconds===60&&p.per_attempt_maximum_seconds===1200&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.stack_kib===262144);
 check("source-only zero operations",p.old_import_compiles===0&&p.old_proof_replays===0&&p.official_replays===0&&p.solver_calls===0&&p.native_queries===0);
 return checks;
}
