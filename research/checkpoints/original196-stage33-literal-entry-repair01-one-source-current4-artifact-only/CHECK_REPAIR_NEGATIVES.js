function checkLiteral33RepairNegatives(base,H,check) {
 const out=[],copy=x=>({...x}),j=(x,k,f)=>{const v=JSON.parse(x[k]);f(v);x[k]=JSON.stringify(v);};
 const cases=[
 ["current uploader retains old namespace",x=>{x.controller=x.controller.replace('name = "'+x.namespace.slug+'-" + RUN','name = "original196-stage33-literal-entry-one-source-current4-artifact-only-" + RUN');},"live artifact prefix agrees with current manifest"],
 ["workflow fallback has stale namespace",x=>{x.workflow=x.workflow.replace("name: "+x.namespace.slug+"-","name: wrong-artifact-");},"workflow artifact fallback and ACTIVATE prefix exact"],
 ["fresh original source selector reuses consumed c056",x=>{const old=JSON.parse(x.old_catalog).sources[0].source_identity.git_blob;x.controller=x.controller.replace(/^TARGET_SOURCES = .+$/m,'TARGET_SOURCES = ("'+old+'",)');},"fresh source excluded from consumed and protected sets"],
 ["consumed c056 omitted from manifest exclusion",x=>j(x,"manifest",v=>{v.excluded_prior_source_ids.pop();}),"only consumed c056 appended to exact prior exclusion vector"],
 ["admission predicate rejects its one real-shaped entry",x=>{x.controller=x.controller.replace("if len(ids) > len(TARGET_SOURCES) or","if len(ids) > 0 or");},"actual admission bound remains len(TARGET_SOURCES)"],
 ["await copied count incorrectly set to three",x=>{x.controller=x.controller.replace("if len(INITIAL_PROVIDER_MODULES) != 4:","if len(INITIAL_PROVIDER_MODULES) != 3:");},"current cardinality and copied context predicates literal"],
 ["source audit directive has forbidden metadata LF",x=>j(x,"catalog",v=>{v.sources[0].literal_audit_directives[2]+="\n";v.sources[0].audit_bindings[2].source_directive+="\n";}),"actual grouped source audit directives no trailing LF"],
 ["typed driver silently drops its final LF",x=>{x.driver=x.driver.slice(0,-1);},"exact1153-byte typed driver preserved"],
 ["fresh source review points to consumed source",x=>j(x,"source_peer",v=>{v.fresh_source=JSON.parse(x.old_catalog).sources[0].source_identity;}),"actual Root peer full selected source identity"],
 ["actual consumed receipt falsely has zero invocations",x=>j(x,"failure_receipt",v=>{v.invocations=0;}),"failure one real compile with exit1 and no wall timeout"],
 ["actual old receipt stdout substituted",x=>j(x,"failure_receipt",v=>{v.stages.compile.stdout="";}),"failure stdout exact and measured canonical heartbeat"],
 ["finite process limits altered",x=>j(x,"manifest",v=>{v.limits.unreviewed_limit=1;}),"new source and runtime options retain finite limits"],
 ["source loop changes verification scope",x=>j(x,"catalog",v=>{v.sources[0].verification_scope="WRONG";}),"actual source-loop whole scope and order conjunction"],
 ["selected source adds unavailable project import",x=>j(x,"catalog",v=>{v.sources[0].imports.push("P196.Unavailable");}),"actual source-loop path and copied-import availability"],
 ["source loop hides audit-count mismatch",x=>j(x,"catalog",v=>{v.sources[0].expected_imported_audit_count=2;}),"actual complete audit-loop cardinalities and public bindings"],
 ["fresh source contains forbidden native proof command",x=>j(x,"catalog",v=>{v.sources[0].full_source_utf8+="\nexample : True := by native_decide\n";}),"actual fresh source prohibited-construct and command predicates"],
 ["one-source catalogue invents selected dependency",x=>j(x,"catalog",v=>{v.selected_target_dependencies=[{target:1,dependency:1}];}),"actual catalogue dependency and complete audit-vector conjunction"],
 ["root template silently changes field cardinality",x=>j(x,"templates",v=>{v.outputs.admission_fields=8;}),"typed templates keep31/7 fields and one fresh path"]
 ];
 for(const [name,mutate,required] of cases){const x=copy(base);mutate(x);const r=check(x,H);const rejected=r.failures.includes(required);out.push({name,required_failed_predicate:required,rejected});if(!rejected)throw Error("Targeted mutation not rejected by actual predicate: "+name);}
 return{schema:"LITERAL33_REPAIR01_TARGETED_NEGATIVES_V1",negative_count:out.length,all_rejected:out.every(z=>z.rejected),cases:out,Python_executed:false,native_actions:0};
}