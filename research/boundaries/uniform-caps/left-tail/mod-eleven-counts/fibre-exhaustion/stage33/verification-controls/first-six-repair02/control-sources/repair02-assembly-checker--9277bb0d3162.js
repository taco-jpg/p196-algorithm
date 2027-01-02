function firstSixRepair02Assembly(input,hash) {
 const {current:d,previous:p,namespaceMap,oldCatalog,newCatalog,catalogDelta,namespaceDelta}=input,checks=[];
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),ok=(name,b)=>{if(typeof b!=="boolean")throw Error(name);checks.push({name,passed:b});},same=(n,a,b)=>ok(n,eq(a,b));
 const json=r=>JSON.parse(d[r].utf8),old=r=>JSON.parse(p[r].utf8);
 for(const [role,v]of Object.entries(d))same("identity."+role,hash(v.utf8),v.identity);
 for(const [role,s]of Object.entries(namespaceDelta.namespace_edits)){
  const before=p[role].utf8,after=d[role].utf8;
  let f=before;for(const z of [...s.spans].reverse()){ok(role+".old_span."+z.offset,f.slice(z.offset,z.offset+z.before.length)===z.before);f=f.slice(0,z.offset)+z.after+f.slice(z.offset+z.before.length);}
  let inverse=after;for(const z of [...s.spans].reverse()){ok(role+".new_span."+z.current_offset,inverse.slice(z.current_offset,z.current_offset+z.after.length)===z.after);inverse=inverse.slice(0,z.current_offset)+z.before+inverse.slice(z.current_offset+z.after.length);}
  same(role+".exact_forward",f,after);same(role+".exact_inverse",inverse,before);
 }
 function paths(a,b,path=[],out=[]){if(eq(a,b))return out;if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){for(const k of new Set([...Object.keys(a),...Object.keys(b)]))paths(a[k],b[k],[...path,k],out);}else out.push(path.join("."));return out;}
 const expected=[];for(let i=0;i<5;i++){const j=oldCatalog.sources[i].audit_bindings.length-1;expected.push("sources."+i+".literal_audit_directives."+j,"sources."+i+".audit_bindings."+j+".source_directive");}
 same("catalog.exact_ten_field_paths",paths(oldCatalog,newCatalog).sort(),expected.sort());
 const oldCatalogText=JSON.stringify(oldCatalog,null,2)+"\n",newCatalogText=d.source_catalog.utf8;
 same("catalog.delta_old_identity",hash(oldCatalogText),catalogDelta.original);
 same("catalog.delta_current_identity",hash(newCatalogText),catalogDelta.current);
 same("catalog.delta_ten_spans",catalogDelta.spans.length,10);
 let catalogForward=oldCatalogText;
 for(const z of [...catalogDelta.spans].reverse()){ok("catalog.before_span."+z.offset,catalogForward.slice(z.offset,z.offset+z.before.length)===z.before);catalogForward=catalogForward.slice(0,z.offset)+z.after+catalogForward.slice(z.offset+z.before.length);}
 let catalogInverse=newCatalogText;
 for(const z of [...catalogDelta.spans].reverse()){ok("catalog.after_span."+z.current_offset,catalogInverse.slice(z.current_offset,z.current_offset+z.after.length)===z.after);catalogInverse=catalogInverse.slice(0,z.current_offset)+z.before+catalogInverse.slice(z.current_offset+z.after.length);}
 same("catalog.exact_byte_forward",catalogForward,newCatalogText);
 same("catalog.exact_byte_inverse",catalogInverse,oldCatalogText);
 for(let i=0;i<6;i++){const a=oldCatalog.sources[i],b=newCatalog.sources[i];for(const k of["full_source_utf8","source_identity","imports","exact_ordered_audit_names","exact_ordered_imported_audit_names","imported_audit_source_utf8","imported_audit_source_identity"])same("source"+(i+1)+"."+k,a[k],b[k]);}
 same("catalog.zero_audit_target_literal",oldCatalog.sources[5],newCatalog.sources[5]);
 same("catalog.exact_delta_new_hash",hash(d.source_catalog.utf8),d.source_catalog.identity);
 same("providers.literal",d.provider_catalog.utf8,p.provider_catalog.utf8);
 same("action.literal",d.action.utf8,p.action.utf8);same("launcher.literal",d.launcher.utf8,p.launcher.utf8);
 const m=json("prepared_manifest"),om=old("prepared_manifest"),b=json("budget"),ob=old("budget"),t=json("templates"),pr=json("protocol"),a=json("activation_template"),pp=json("typed_positives"),nn=json("typed_negatives");
 for(const k of["runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","unentered_original_admissions","excluded_prior_source_ids","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots","prior_source_current_disposition","preservation","cohort_budget_seconds","job_timeout_seconds","source_selection","provider_policy","read_only_route","artifact_accounting","execution_budget"])same("manifest.literal_policy."+k,m[k],om[k]);
 same("manifest.prepared_status",m.status,om.status);
 same("manifest.distinct_review_pending",m.review_evidence.current_distinct_control_review,{status:"PENDING_ROOT_DISTINCT_COMPLETE_CONTROLLER_REVIEW"});
 same("manifest.freeze_pending",m.review_evidence.Root_freeze_review,{status:"PENDING_ROOT_FREEZE_AND_UNIQUE_ACTIVATION"});
 for(const [field,role]of[["controller_identity","controller"],["launcher_identity","launcher"],["action_identity","action"],["workflow_identity","workflow"],["source_catalog","source_catalog"],["provider_catalog","provider_catalog"]])same("manifest.pin."+field,m[field],d[role].identity);
 same("manifest.review_catalog_pin",m.review_evidence.source_review_catalog,d.source_catalog.identity);
 same("manifest.budget_pin",m.review_evidence.budget,d.budget.identity);
 same("manifest.renderer_pin",m.root_binding_details.typed_renderer,d.renderer.identity);
 same("budget.controller",b.controller,d.controller.identity);
 same("budget.source_catalog",b.immutable_GETs.cached_metadata_pin_inventory[0].identity,d.source_catalog.identity);
 same("budget.metadata_max",b.transport_payloads.largest_metadata_blob_bytes,d.source_catalog.identity.bytes);
 const cleanBudget=x=>{const z=JSON.parse(JSON.stringify(x));delete z.controller;delete z.immutable_GETs.cached_metadata_pin_inventory[0].identity;delete z.transport_payloads.largest_metadata_blob_bytes;return z;};
 same("budget.every_other_bound_literal",cleanBudget(b),cleanBudget(ob));
 for(const [field,role]of[["prepared_manifest","prepared_manifest"],["source_catalog","source_catalog"],["provider_catalog","provider_catalog"],["renderer","renderer"],["positive_report","typed_positives"],["negative_report","typed_negatives"]])same("templates.pin."+field,t[field],d[role].identity);
 same("templates.admission_delimiters",t.admission_delimiters,m.root_binding_details.admission_delimiters);
 same("templates.binding_keys",t.binding_exact_keys,pp.field_names.binding);same("templates.admission_keys",t.admission_exact_keys,pp.field_names.admission);
 same("templates.binding_count",t.binding_field_count,31);same("templates.admission_count",t.admission_field_count,7);
 same("templates.six_plans",t.bindings,pp.template_plan);
 for(const [field,role]of[["prepared_manifest","prepared_manifest"],["controller","controller"],["workflow","workflow"],["action","action"],["launcher","launcher"],["source_catalog","source_catalog"],["provider_catalog","provider_catalog"],["typed_templates","templates"],["typed_renderer","renderer"],["activation_template","activation_template"]])same("protocol.pin."+field,pr[field],d[role].identity);
 same("protocol.limits_literal",pr.limits,old("protocol").limits);
 same("protocol.freeze_literal",pr.freeze,old("protocol").freeze);
 same("activation.source_ids",a.source_git_blobs,newCatalog.sources.map(s=>s.source_identity.git_blob));
 same("activation.controller",a.controller,d.controller.identity);same("activation.manifest_placeholder",a.manifest,{bytes:0,sha256:"0".repeat(64),git_blob:"0".repeat(40)});same("activation.inert",a.inert_template,true);
 same("typed.positive_count",pp.count,208);ok("typed.positives_pass",pp.checks.every(x=>x.passed===true));
 same("typed.negative_count",nn.fixture_count,85);same("typed.all_rejected",nn.all_rejected,true);
 const source=json("source_checks"),negative=json("source_negatives");same("source.comparisons",source.count,327);same("source.no_failures",source.failed,[]);same("source.all_builders",source.builders.length,6);same("source.exact_imported_counts",source.builders.map(x=>x.ordered_names.length),[13,6,2,7,6,0]);same("source.negative_count",negative.fixture_count,43);same("source.all_negative_reject",negative.all_rejected,true);
 const adoption=json("zero_entry_adoption");same("zero_entry.exact_run",adoption.run_id,53225006325);same("zero_entry.exact_job",adoption.job_id,164824392615);
 for(const k of["root_source_creates","original_compiler_entries","native_processes","accepted_objects","probe_artifacts","context_artifacts","accepted_provider_compiles","accepted_provider_replays"])same("zero_entry."+k,adoption[k],0);
 same("zero_entry.bindings",adoption.root_bindings,{});
 const py=d.controller.utf8;
 ok("guard.literal_regex",py.includes('re.findall(r"^\\s*(#print\\s+axioms\\s+\\S+)\\s*$", target["full_source_utf8"], re.M)'));
 ok("guard.literal_failure",py.includes('raise RuntimeError("Literal inline/imported public audit binding differs")'));
 for(const [oldName,newName]of namespaceMap){if(py.includes(newName))ok("namespace.no_old_controller."+oldName,!py.includes(oldName));}
 return{schema:"P196_FIRST_SIX_REPAIR02_ASSEMBLED_STATIC_CHECKS_V1",status:checks.every(x=>x.passed)?"PASS":"FAIL",count:checks.length,checks,failed:checks.filter(x=>!x.passed),qualification:"Exact current metadata joins and static source-loop evidence only. No actual preflight, source claim, probe, context installation, compiler, checker, imported audit, ref or native action."};
}
