function firstSixRepairIntegration(B,H) {
 const checks=[],canon=v=>Array.isArray(v)?v.map(canon):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v);
 const eq=(a,b)=>a!==undefined&&b!==undefined&&JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ok=(name,v)=>{checks.push({name,passed:v===true});if(v!==true)throw Error("Repair integration: "+name);};
 const same=(n,a,b)=>ok(n,eq(a,b)),clone=x=>JSON.parse(JSON.stringify(x));
 const {original_controller:old,controller:now,delta,M,oldM,C,P,oldBudget,budget,oldWorkflow,workflow,oldRenderer,renderer,oldTyped,typed,templates,typedReport,protocol,activation,namespace:ns,adoption,summary}=B;
 same("old controller pin",H(old),delta.original);same("new controller pin",H(now),delta.current);same("seven exact spans",delta.spans.length,7);
 let next=old;for(const s of [...delta.spans].reverse()){same("forward old span "+s.offset,next.slice(s.offset,s.offset+s.before.length),s.before);next=next.slice(0,s.offset)+s.after+next.slice(s.offset+s.before.length);}
 same("exact forward",next,now);
 for(const s of [...delta.spans].reverse()){same("inverse current span "+s.current_offset,next.slice(s.current_offset,s.current_offset+s.after.length),s.after);next=next.slice(0,s.current_offset)+s.before+next.slice(s.current_offset+s.after.length);}
 same("exact inverse",next,old);
 const defs=s=>Array.from(s.matchAll(/^def ([A-Za-z_]\w*)\(/gm),x=>x[1]);same("same declaration names/order",defs(now),defs(old));
 for(const name of ["validate_stage33_current17_originals","validate_stage33_current17_transports","validate_stage33_generic_original"]){same("validator literal "+name,B.functions[name].body,now.slice(now.indexOf("def "+name+"("),now.indexOf("def "+name+"(")+B.functions[name].body.length));}
 const replacements=[[ns.old_basename,ns.basename],["ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_ARTIFACT_ONLY_HOSTED_RESERVED",ns.claim],["FFBA_ROOT_STAGE33_SIX22_FILE_ADMISSIONS_V1","FFBA_ROOT_STAGE33_SIX22_REPAIR01_FILE_ADMISSIONS_V1"]];
 let normalized=now;for(const [a,b]of replacements)normalized=normalized.replaceAll(b,a);
 normalized=normalized.replace(delta.spans.find(x=>x.before==="").after,"");same("only two bindings plus namespace",normalized,old);
 const m=clone(M);m.prefix=oldM.prefix;m.claim_marker=oldM.claim_marker;m.workflow_path=oldM.workflow_path;m.workflow_job_name=oldM.workflow_job_name;
 m.controller_identity=oldM.controller_identity;m.workflow_identity=oldM.workflow_identity;m.root_binding_details.admission_delimiters=oldM.root_binding_details.admission_delimiters;
 m.activation_policy.sole_added_activation_file=oldM.activation_policy.sole_added_activation_file;m.review_evidence.budget=oldM.review_evidence.budget;delete m.review_evidence.first_six_missing_global_repair01;
 m.preparation.scalar_predicate_review=oldM.preparation.scalar_predicate_review;delete m.preparation.measured_prior_run;
 same("manifest only documented changes",m,oldM);
 same("source catalog literal",M.source_catalog,H(B.catalog_utf8));same("provider catalog literal",M.provider_catalog,H(B.provider_utf8));
 same("selected source-catalog pin unchanged",M.source_catalog,oldM.source_catalog);same("provider-catalog pin unchanged",M.provider_catalog,oldM.provider_catalog);
 same("six subjects",C.sources.length,6);same("22 providers",P.accepted_pairs.length+P.compiled_proof_providers.length,22);
 same("audit vector",C.sources.map(x=>x.exact_ordered_audit_names.length),[13,6,2,7,6,0]);
 const bb=clone(budget);bb.controller=oldBudget.controller;same("all finite budget values literal",bb,oldBudget);same("normal GET budget",budget.normal_all_PASS_GETs,146);same("conservative GET budget",budget.conservative_all_entered_GETs,309);same("4096 retained outcomes",budget.stage_model.enumerated_patterns,4096);
 same("workflow namespace and display only",workflow,oldWorkflow.replaceAll(ns.old_basename,ns.basename).replaceAll("Original196 stage33 first SIX current22 artifact-only",ns.job));
 same("renderer namespace only",renderer,oldRenderer.replaceAll(ns.old_basename,ns.basename).replaceAll("FFBA_ROOT_STAGE33_SIX22_FILE_ADMISSIONS_V1","FFBA_ROOT_STAGE33_SIX22_REPAIR01_FILE_ADMISSIONS_V1"));
 same("typed fixtures namespace only",typed,oldTyped.replaceAll(ns.old_basename,ns.basename).replaceAll("FFBA_ROOT_STAGE33_SIX22_FILE_ADMISSIONS_V1","FFBA_ROOT_STAGE33_SIX22_REPAIR01_FILE_ADMISSIONS_V1"));
 same("current typed plans",templates.bindings,typedReport.template_plan);same("typed positives",typedReport.count,208);same("typed negative count",typedReport.negative_count,85);
 same("all typed positives pass",typedReport.failed,[]);same("all typed negatives reject",typedReport.negative_failures,[]);
 same("binding fields",templates.binding_field_count,31);same("admission fields",templates.admission_field_count,7);same("exact delimiters",templates.admission_delimiters,{begin:ns.begin,end:ns.end});
 same("protocol manifest",protocol.prepared_manifest,H(JSON.stringify(M,null,2)+"\n"));same("protocol controller",protocol.controller,H(now));same("activation controller",activation.controller,H(now));
 same("activation sources",activation.source_git_blobs,C.sources.map(x=>x.source_identity.git_blob));same("activation inert",activation.inert_template,true);
 same("activation unresolved manifest bytes",activation.manifest.bytes,0);same("activation unresolved Git",activation.manifest.git_blob,"0".repeat(40));
 same("Root freeze only three fields",protocol.freeze.only_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]);
 same("original failure run",adoption.run_id,53221671778);same("original failure job",adoption.job_id,164813559067);same("failed controller",adoption.controller,H(old));
 same("original summary hash",adoption.summary,H(JSON.stringify(summary,null,2)+"\n"));same("whole original outcome rows",adoption.targets,summary.targets);
 same("original failure",summary.exception,{type:"NameError",message:"name 'ORIGINAL17_CATALOG_PIN' is not defined",redactions:0});same("stage",summary.exception_stage,"READ_ONLY_PREFLIGHT");
 same("summary run",summary.run_id,String(adoption.run_id));same("summary head",summary.head,adoption.head);same("six zero rows",summary.targets.length,6);
 for(let i=0;i<6;i++){const r=summary.targets[i],p=C.sources[i];same("zero source "+i,r.source,p.source_identity);same("zero module "+i,r.module,p.module);same("zero native "+i,r.invocations,0);same("null entry "+i,r.original_entry,null);same("null verification "+i,r.verification_status,null);same("unentered "+i,r.status,"UNENTERED_BLOCKED");}
 for(const k of ["root_source_creates","original_compiler_entries","native_processes","accepted_objects","probe_artifacts","context_artifacts","controller_artifacts","accepted_provider_compiles","accepted_provider_replays"])same("adoption zero "+k,adoption[k],0);
 same("adoption bindings absent",adoption.root_bindings,{});same("summary bindings absent",summary.root_bindings,{});
 same("original endpoint already consumed",adoption.original_endpoint_consumed,true);same("endpoint original count",adoption.original_endpoint_calls,1);
 same("source files still original fresh protocol",M.root_binding_policy,oldM.root_binding_policy);same("no continuation added",M.unentered_original_admissions,oldM.unentered_original_admissions);
 return{schema:"P196_FIRST_SIX_REPAIR01_INTEGRATION_CHECKS_V1",status:"PASS",count:checks.length,checks,python_executed:false,original_endpoint_reads:0,native_processes:0,source_entries:0,ref_mutations:0};
}
