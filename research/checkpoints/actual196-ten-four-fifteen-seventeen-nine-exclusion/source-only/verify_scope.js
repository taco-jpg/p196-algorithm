function verify(I,H){const checks=[],c=(label,pass)=>checks.push({label,pass:!!pass}),pe=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,{source,audit,api,closure,bindings}=I;
c("Full source pin",pe(H(source),api.source));c("Full audit pin",pe(H(audit),api.audit));c("Two public types",api.endpoints.length===2&&(source.match(/^theorem /gm)||[]).length===2);c("Twelve ordered callers",api.endpoints.reduce((n,e)=>n+e.arguments.length,0)===12);
for(const e of api.endpoints){c("Complete type "+e.short_name,source.includes("theorem "+e.short_name+e.raw_type+" := by")&&audit.includes("example"+e.raw_type+" := by"));c("Ordered call "+e.short_name,audit.includes("exact "+e.name+" "+e.arguments.join(" ")));c("Both axiom queries "+e.short_name,source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.name));}
c("Ordinary proof source",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(source));
c("No new wrappers",api.definitions.length===0);c("No pending imports",closure.pending_suppliers.length===0);
const rows=new Map(closure.accepted_providers.map(x=>[x.module,x]));for(const r of closure.accepted_providers)for(const d of r.imports)if(d.startsWith("P196."))c("Accepted dependency "+r.module+" -> "+d,rows.has(d));
for(const b of bindings.whole_used_suppliers)c("Whole original supplier "+b.module,pe(H(b.body),b.source)&&pe(rows.get(b.module)?.source,b.source));
for(const x of bindings.additional_exact_contracts)c("Exact original factory "+x.name,bindings.whole_used_suppliers.find(b=>b.module===x.module).body.includes(x.complete_declaration.trimEnd()));
c("Original Native117 acceptance",rows.get("P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenZeroExclusion").authority.native_number===117);
c("No replacement actual factory",!source.includes("private theorem actual_nongrowing_five_step"));
c("Correct changed first fifth",source.includes("NoOverflow [10,4,15,17,9]")&&source.includes("s=[5,2,7,18,14]"));c("Correct changed second fifth",source.includes("NoOverflow [5,2,7,18,14]")&&source.includes("s=[2,11,3,9,7]"));c("Correct changed third fifth",source.includes("NoOverflow [2,11,3,9,7]")&&source.includes("s=[1,5,11,14,3]"));
c("Generic fifth bound",source.includes("6≤columnSum d W 4")&&source.includes("growing_output_bounds 7 c V"));
c("Same final actual witness",source.includes("(((t-1)-1)-1) C c (by omega) stepC.1 frontC"));
return{schema:"P196_C01_HIGH_THIRD_NINE_AUTHOR_STATIC_V1",status:checks.every(x=>x.pass)?"STATIC_PASS_UNCOMPILED":"STATIC_FAILURE",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:H(source),audit:H(audit),counts:api.counts,graph:closure.counts,distinct_peer:"PENDING",native:"NOT_RUN",actual196_resolved:false};}
