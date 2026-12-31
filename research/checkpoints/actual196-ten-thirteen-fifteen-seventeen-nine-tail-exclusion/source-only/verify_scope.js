function verify(input,H) {
 const {source,audit,api,closure,bindings}=input,checks=[];
 const check=(label,pass)=>checks.push({label,pass:!!pass});
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 check("Whole source API pin",same(H(source),api.source));
 check("Whole audit API pin",same(H(audit),api.audit));
 check("Exactly two public types",api.endpoints.length===2&&(source.match(/^theorem /gm)||[]).length===2);
 check("Thirteen exact ordered callers",api.endpoints.reduce((n,e)=>n+e.arguments.length,0)===13);
 for(const e of api.endpoints){
  check("Complete type "+e.short_name,source.includes("theorem "+e.short_name+e.raw_type+" := by")&&audit.includes("example"+e.raw_type+" := by"));
  check("Complete ordered call "+e.short_name,audit.includes("exact "+e.name+" "+e.arguments.join(" ")));
  check("Compile and imported axiom queries "+e.short_name,source.includes("#print axioms "+e.name)&&audit.includes("#print axioms "+e.name));
 }
 check("No placeholders or custom axioms",!/(?:^|\s)(sorry|admit|native_decide|axiom)\b/m.test(source+"\n"+audit));
 check("No new proposition wrapper",api.definitions.length===0);
 check("No pending supplier",closure.pending_suppliers.length===0);
 check("Accepted-only closure count",closure.accepted_providers.length===140&&closure.counts.vertices===141&&closure.project_edges.length===213&&closure.runtime_edges.length===5);
 const rows=new Map(closure.accepted_providers.map(x=>[x.module,x]));
 for(const row of closure.accepted_providers)for(const dep of row.imports)if(dep.startsWith("P196."))check("Accepted import "+row.module+" -> "+dep,rows.has(dep));
 for(const b of bindings.whole_used_suppliers){
  check("Whole accepted supplier "+b.module,same(H(b.whole_source),b.source)&&same(rows.get(b.module).source,b.source));
  for(const c of b.contracts)check("Exact complete contract "+b.module+"."+c.short_name,b.whole_source.includes(c.complete_declaration.trimEnd()));
 }
 check("Exact actual head reused",source.includes("c01NinthRestriction[actual_ten_thirteen_six_fifteen_source]"));
 check("Same 5617 witness chain reused",source.includes("obtain ⟨r,R,stepR,u,U,stepU⟩ := history"));
 check("Existing 16149 growing history reused",source.includes("actual_one_six_fourteen_nine_growing_history t W d"));
 check("No small-fifth premise in bound",!api.endpoints[0].raw_type.includes("v≤1")&&!api.endpoints[0].raw_type.includes("v<2"));
 check("Width five is excluded by actual reflection",source.includes("have thin : W=5")&&source.includes("have reflected : columnSum d W 1=columnSum d W 3"));
 check("Final bound uses same third canonical predecessor",source.includes("(((t-1)-1)-1) U z (11+5*z) u (by omega) canU fullU"));
 return {schema:"P196_C01_NINTH_TAIL_AUTHOR_STATIC_V1",status:checks.every(x=>x.pass)?"STATIC_PASS_UNCOMPILED":"STATIC_FAILURE",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:H(source),audit:H(audit),counts:api.counts,graph:closure.counts,distinct_peer:"PENDING",native:"NOT_RUN",actual196_resolved:false};
}
