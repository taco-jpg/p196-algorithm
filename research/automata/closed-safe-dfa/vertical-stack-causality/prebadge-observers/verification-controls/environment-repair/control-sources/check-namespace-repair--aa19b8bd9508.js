function checkCurrent8EnvironmentRepair(x,H) {
 const checks=[],failures=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)failures.push(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const parse=s=>JSON.parse(s);
 const old=parse(x.old_manifest),m=parse(x.manifest),d=parse(x.delta),ns=x.namespace;
 const sourceIDs=["4cb534806f1a87b85b8fdaadb65d73cf547875f7","e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71"];
 const functionMap=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((v,i)=>[v[1],s.slice(v.index,i+1<ms.length?ms[i+1].index:s.length)]));};
 const oldF=functionMap(x.old_controller),newF=functionMap(x.controller);
 function roundtrip(before,after,spans){let a=before,b=after;for(const s of spans){if(a.split(s.before).length!==2)return false;a=a.replace(s.before,s.after);}for(const s of [...spans].reverse()){if(b.split(s.after).length!==2)return false;b=b.replace(s.after,s.before);}return a===after&&b===before;}
 ck("controller exact six-span forward and inverse",d.controller.spans.length===6&&roundtrip(x.old_controller,x.controller,d.controller.spans));
 ck("controller basis and current identities",eq(H(x.old_controller),d.controller.basis)&&eq(H(x.controller),d.controller.successor)&&eq(H(x.controller),m.controller_identity));
 ck("renderer exact three-span forward and inverse",d.renderer.spans.length===3&&roundtrip(x.old_renderer,x.renderer,d.renderer.spans));
 ck("renderer identities and manifest",eq(H(x.old_renderer),d.renderer.basis)&&eq(H(x.renderer),d.renderer.successor)&&eq(H(x.renderer),m.root_binding_details.typed_renderer));
 let wf=x.old_workflow;for(const s of d.workflow.replacements){ck("workflow exact replacement multiplicity "+s.before,wf.split(s.before).length-1===s.occurrences);wf=wf.split(s.before).join(s.after);}
 ck("workflow exact declared replacements only",wf===x.workflow&&eq(H(x.workflow),m.workflow_identity));
 ck("all Python function names unchanged",eq(Object.keys(oldF),Object.keys(newF)));
 for(const name of Object.keys(oldF).filter(n=>n!=="upload_package"))ck("literal Python function "+name,oldF[name]===newF[name]);
 ck("only upload_package function altered",oldF.upload_package!==newF.upload_package);
 ck("uploader body changes only artifact name",roundtrip(oldF.upload_package,newF.upload_package,d.controller.spans.filter(s=>s.name==="live artifact uploader namespace")));
 const oldPrefix=x.old_controller.match(/^\s+name = "(original196-[^"]+)-" \+ RUN \+ "-" \+ label$/m)?.[1];
 const prefix=x.controller.match(/^\s+name = "(original196-[^"]+)-" \+ RUN \+ "-" \+ label$/m)?.[1];
 const reader=x.renderer.match(/artifact\.name==="([^"]+)-"\+String\(run.id\)\+"-"\+suffix/)?.[1];
 const oldReader=x.old_renderer.match(/artifact\.name==="([^"]+)-"\+String\(run.id\)\+"-"\+suffix/)?.[1];
 ck("measured predecessor uploader and renderer mismatch reproduced",oldPrefix==="original196-prebadge-fixed-correlation-three-source-current7-artifact-only"&&oldReader==="original196-prebadge-geometry-observation-two-source-current8-continuation01-artifact-only"&&oldPrefix!==oldReader);
 ck("current uploader and strict renderer prefix agree",prefix===ns.slug&&reader===ns.slug);
 ck("current static bundle prefix and temporary root agree",x.controller.includes('PREFIX = "'+ns.prefix+'"')&&x.controller.includes('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+ns.slug+'-" + RUN)')&&m.prefix===ns.prefix);
 ck("current owner and marker exact",m.owner_anchor===8297535583&&m.claim_marker===ns.marker&&x.controller.includes('CLAIM_MARKER = "'+ns.marker+'"'));
 for(const name of ["audit-probe","initial-context-metadata","cohort-final"])ck("live "+name+" routed through single uploader",x.controller.includes('upload_package("'+name+'",'));
 ck("compile and result labels routed through same uploader",x.controller.includes('return upload_package(label + "-compile", paths)')&&x.controller.includes('return upload_package(label + "-result", paths)')&&(x.controller.match(/label = "target" \+ str\(index\)\.zfill\(3\)/g)||[]).length===2);
 const labels=["audit-probe","initial-context-metadata","target001-compile","target001-result","target002-compile","target002-result","cohort-final"];
 const run="99970001";const emitted=labels.map(label=>prefix+"-"+run+"-"+label);
 ck("all seven live producer names use fresh current namespace",new Set(emitted).size===7&&emitted.every(n=>n.startsWith(ns.slug+"-"+run+"-")));
 ck("both renderer pre-entry names equal uploader expressions",["audit-probe","initial-context-metadata"].every(label=>reader+"-"+run+"-"+label===prefix+"-"+run+"-"+label));
 ck("fallback namespace, root and run/attempt semantics preserved",x.workflow.includes("name: "+ns.slug+"-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}-fallback")&&x.workflow.includes('root = Path(os.environ["RUNNER_TEMP"]) / ("'+ns.slug+'-" + os.environ["GITHUB_RUN_ID"])'));
 ck("workflow manifest and current job agree",m.workflow_path===".github/workflows/"+ns.slug+".yml"&&m.workflow_job_name===ns.job&&x.workflow.includes("name: "+ns.job)&&x.workflow.includes(ns.prefix+"/ACTIVATE.json"));
 ck("workflow denied-network fallback guard literal",x.workflow.includes("if: "+String.fromCharCode(36)+"{{ always() && steps.preservation_policy.outputs.allowed == 'true' }}")&&x.workflow.includes("overwrite: false"));
 ck("action and launcher remain literal",eq(m.action_identity,old.action_identity)&&eq(m.launcher_identity,old.launcher_identity));
 const delimiters=["<!-- "+ns.admission+" -->","<!-- /"+ns.admission+" -->"];
 ck("current dedicated begin/end constants exact",x.controller.includes("ROOT_ADMISSION_BEGIN = "+JSON.stringify(delimiters[0]))&&x.controller.includes("ROOT_ADMISSION_END = "+JSON.stringify(delimiters[1]))&&eq(m.root_binding_details.admission_delimiters,delimiters));
 ck("admission schema is preserved separately from delimiters",m.root_binding_details.current_admission_schema===old.root_binding_details.current_admission_schema&&x.renderer.includes('admission={schema:"'+old.root_binding_details.current_admission_schema+'"'));
 ck("source and provider catalogue identities literal",eq(m.source_catalog,old.source_catalog)&&eq(m.provider_catalog,old.provider_catalog)&&eq(H(x.catalog),m.source_catalog)&&eq(H(x.providers),m.provider_catalog));
 ck("source selection and old original continuation policy literal",eq(m.source_selection,old.source_selection)&&eq(m.zero_entry_continuation_policy,old.zero_entry_continuation_policy));
 ck("original source namespace and sole continuation path literal",m.global_source_entry_prefix===old.global_source_entry_prefix&&m.global_continuation_entry_prefix===old.global_continuation_entry_prefix&&m.read_only_route.exact_current_continuation_contents_path===old.read_only_route.exact_current_continuation_contents_path);
 ck("original continuation and entry guard bodies literal",["reserve_original","resolve_direct_dependencies","validate_zero_entry_evidence","revalidate_continuation_before_process"].every(n=>oldF[n]&&oldF[n]===newF[n])&&oldF.root_file_creation_authority===newF.root_file_creation_authority);
 const a=JSON.parse(x.old_manifest),b=JSON.parse(x.manifest);
 for(const k of ["prefix","claim_marker","workflow_path","workflow_job_name","controller_identity","workflow_identity"]){delete a[k];delete b[k];}
 for(const q of [a,b]){delete q.execution_budget.model;delete q.root_binding_details.typed_renderer;delete q.root_binding_details.admission_delimiters;delete q.activation_policy.sole_added_activation_file;delete q.review_evidence.current_distinct_control_review;delete q.review_evidence.Root_freeze_review;delete q.review_evidence.environment_namespace_repair;}
 ck("all other prepared manifest fields literal",eq(a,b));
 const bo=parse(x.old_budget),bn=parse(x.budget);delete bo.controller;delete bn.controller;
 ck("all numerical and transport budgets literal",eq(bo,bn)&&eq(parse(x.budget).controller,H(x.controller))&&eq(m.execution_budget.model,H(x.budget)));
 ck("runtime limits and finite binding wait unchanged",m.limits.per_process_seconds===1200&&m.limits.address_space_bytes===8589934592&&m.limits.threads===1&&m.root_binding_wait_seconds===600&&m.root_binding_max_polls===20);
 const frozen=parse(x.old_frozen_manifest),prepared=JSON.parse(x.old_manifest);
 for(const q of[frozen,prepared]){delete q.status;delete q.review_evidence.current_distinct_control_review;delete q.review_evidence.Root_freeze_review;}
 ck("failed original frozen manifest joined to exact prepared basis",eq(frozen,prepared));
 const z=parse(x.zero_adoption),s=parse(x.zero_summary);
 ck("environment zero adoption exact run/job/head",z.run===53255625592&&z.job===164922715524&&z.head==="3c388046616bfee2ba49a5e81c9c2691d44b6727");
 ck("environment zero summary exact run/head",s.run_id===String(z.run)&&s.head===z.head&&eq(z.summary,H(x.zero_summary))&&eq(z.frozen_manifest,H(x.old_frozen_manifest)));
 ck("environment complete target rows match adoption",eq(z.targets,s.targets)&&eq(s.targets.map(t=>t.source.git_blob),sourceIDs));
 ck("environment statuses preserved distinctly",eq(s.targets.map(t=>t.status),["UNENTERED_INFRASTRUCTURE_STOP","UNENTERED_BLOCKED"]));
 ck("environment no compiler entries and no current bindings",s.targets.every(t=>t.invocations===0&&t.original_entry===null)&&Object.keys(s.root_bindings).length===0&&z.claims_created===0&&z.source_admission_appended===false);
 ck("environment original global and unused current paths retained",s.original_global_source_files_preserved===true&&s.recursive_continuation===false&&eq(s.current_claim_paths_absent_before_probe,sourceIDs.map((p,i)=>(i===0?m.global_source_entry_prefix:m.global_continuation_entry_prefix)+"/"+p+".json")));
 ck("environment stop is finite binding wait, not a source rejection",s.exception_stage==="WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"&&s.exception.type==="EntryBudgetReached"&&eq(z.exception,s.exception)&&s.accepted_provider_compiles===0&&s.accepted_provider_replays===0);
 for(const [label,c]of [["audit-probe",s.audit_probe.carrier],["initial-context-metadata",s.initial_context_carrier],["cohort-final",s.final_evidence_carrier]])ck("actual old "+label+" carrier matches measured stale uploader",c.artifact_name===oldPrefix+"-"+s.run_id+"-"+label&&c.transport.artifact_name===c.artifact_name&&c.transport.label===label);
 ck("actual three pre-entry artifact IDs preserved",eq([s.audit_probe.carrier.artifact_id,s.initial_context_carrier.artifact_id,s.final_evidence_carrier.artifact_id],[18448377120,18448975545,18449340817]));
 ck("environment evidence is not substituted for source zero authority",m.zero_entry_continuation_policy.pins.adoption.git_blob==="bf0cfd104e2c5cd3017bafffcf0fed7d2f79b616"&&m.review_evidence.environment_namespace_repair.actual_failed_run_zero_adoption.git_blob===H(x.zero_adoption).git_blob);
 const t=parse(x.templates),act=parse(x.activation_template);
 ck("templates current operative identities",eq(t.prepared_manifest,H(x.manifest))&&eq(t.controller,H(x.controller))&&eq(t.renderer,H(x.renderer)));
 ck("templates literal authority shapes",eq(t.output_contract.field_counts,[31,36])&&t.output_contract.original_authority_complete_fields===25&&t.output_contract.admission_fields.length===8&&eq(t.output_contract.admission_delimiters,delimiters));
 ck("activation template remains inert and fixed-source",act.manifest.bytes===null&&act.manifest.git_blob==="ROOT_FROZEN_MANIFEST_GIT_BLOB"&&eq(act.controller,H(x.controller))&&eq(act.source_git_blobs,sourceIDs)&&eq(t.activation_template,act));
 ck("only three Root freeze fields",eq(t.freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"])&&eq(m.activation_policy.permitted_freeze_fields,t.freeze_fields));
 const l=parse(x.L33_manifest),lp=x.L33_controller.match(/^\s+name = "(original196-[^"]+)-" \+ RUN \+ "-" \+ label$/m)?.[1];
 ck("prepared c056 current uploader already matches manifest",lp==="original196-stage33-literal-entry-one-source-current4-artifact-only"&&l.prefix==="research/checkpoints/"+lp&&l.workflow_path===".github/workflows/"+lp+".yml");
 ck("prepared c056 workflow fallback and local root agree",x.L33_workflow.includes("name: "+lp+"-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}-fallback")&&x.L33_workflow.includes('root = Path(os.environ["RUNNER_TEMP"]) / ("'+lp+'-" + os.environ["GITHUB_RUN_ID"])'));
 ck("prepared c056 typed renderer has no competing artifact namespace",!x.L33_renderer.includes("artifact.name")&&!x.L33_renderer.includes("original196-")&&x.L33_renderer.includes('"probe_artifact","initial_context_artifact"'));
 const historicalNames=s=>[...s.matchAll(/"artifact_name": "([^"]+)"/g)].map(q=>q[1]);
 ck("all embedded historical artifact names literal",eq(historicalNames(x.controller),historicalNames(x.old_controller)));
 ck("new metadata carries no native credit",m.preparation.native_processes===0&&m.preparation.source_entry_claims===0&&m.preparation.accepted_provider_compiles===0);
 return{schema:"CURRENT8_ENVIRONMENT_REPAIR_CHECKS_V1",comparison_count:checks.length,checks,failures,all_pass:failures.length===0,actual_python_execution:false,semantic_boundary:"Exact Python string-expression and cardinality translations plus unchanged-body comparisons; no general interpreter or native execution.",live_artifact_labels:labels,live_artifact_prefix:prefix,L33_artifact_prefix:lp,environment_zero_adoption:H(x.zero_adoption),environment_zero_summary:H(x.zero_summary)};
}
