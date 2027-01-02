function reviewLowerTightFinal(I,H){
 const d=I.documents,J=k=>JSON.parse(d[k].raw),checks=[],metadataFindings=[];
 const same=(topic,label,a,b)=>{const r={topic,label,pass:H.equal(a,b)};checks.push(r);if(!r.pass)metadataFindings.push(r);};
 const ok=(topic,label,v)=>same(topic,label,!!v,true);
 for(const k of Object.keys(d).sort())same("immutable-custody","whole "+k,H.textPin(d[k].raw),d[k].pin);
 const src=d.source.raw,drv=d.driver.raw,a=J("API"),decl=J("declarations"),t=J("types"),c=J("contracts"),s=J("sdk"),cl=J("closure");
 same("complete-api","exact subject",a.subject,{module:"P196.OriginalMotifLowerTightCalendar",source:d.source.pin,driver:d.driver.pin});
 same("complete-api","API complete source",a.full_source_utf8,src);
 same("complete-api","API complete original driver",a.complete_public_type_driver.full_driver_utf8,drv);
 same("complete-api","own complete declarations",a.own_declarations,decl.declarations);
 same("complete-api","six full public types",a.public_types,t.types);
 same("complete-api","two audits",a.ordered_axiom_audits,t.ordered_axiom_audits);
 same("complete-api","literal original external subject",J("packet").modules[0].source_text,src);
 same("complete-api","literal original external driver",J("packet").modules[0].driver_text,drv);
 same("complete-api","five qualified and zero pending",cl.counts,{nodes:6,qualified:5,pending:0,own:1,project_edges:5,standard_edges:2});
 same("complete-api","actual233 authority",a.current_authority,cl.current_authority);
 same("complete-api","pending full native scope",a.open_obligations,["Distinct final source/type/API review.","Actual source and imported full-type compilation and the two ordered axiom audits through a later authorized fixed selection."]);
 for(const r of decl.declarations){
  same("complete-types",r.name+" complete declaration slice",src.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  same("complete-types",r.name+" complete header prefix",src.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
  same("complete-types",r.name+" UTF8 extent",[r.source_start_byte,r.source_end_byte],[H.utf8(src.slice(0,r.source_start_utf16)).length,H.utf8(src.slice(0,r.source_end_utf16)).length]);
 }
 for(const r of t.types){
  same("complete-types",r.name+" current source pin",r.source,d.source.pin);
  same("complete-types",r.name+" exact full driver example",drv.slice(r.driver_start_utf16,r.driver_end_utf16),r.complete_imported_example);
  same("complete-types",r.name+" current full source header",decl.declarations.find(x=>x.name===r.name).full_header,r.complete_source_type);
  same("complete-types",r.name+" full type identity",H.textPin(r.complete_imported_type),r.type_identity);
 }
 for(const o of s.whole_sources)same("SDK-contracts",o.module+" full official source",H.textPin(o.full_source_utf8),o.source);
 const owners=new Map(s.whole_sources.map(o=>[o.module,o]));
 for(const r of s.contracts){
  const o=owners.get(r.module);ok("SDK-contracts",(r.qualified_name||r.name)+" whole owner",!!o);
  if(o){same("SDK-contracts",(r.qualified_name||r.name)+" defining source",r.source,o.source);same("SDK-contracts",(r.qualified_name||r.name)+" whole declaration slice",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);}
 }
 for(const r of c.contracts){
  const owner=c.whole_sources.find(o=>o.module===r.module);
  same("project-contracts",r.qualified_name+" whole owner source",r.source,owner.source);
  same("project-contracts",r.qualified_name+" complete declaration slice",owner.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
 }
 const byName=new Map(decl.declarations.map(r=>[r.name,r]));
 const bodyChecks=[
 ["outerGrow","(a+r)/10"],["outerNext","if outerGrow a r=0 then a%10+(a+r)%10 else a%10+1"],
 ["tightTable","∀ a ∈ List.range 19, ∀ r ∈ [0,1], 0<a"],
 ["tightTable","lowerPotential (outerNext a r)+1 ≤ lowerPotential a+4*outerGrow a r"],
 ["tightTable","tightRank a=tightRank (outerNext a r)"],
 ["prefixBudget","ih (fun i hi => ha i (by omega))"],
 ["tightEach","have hpeq"],["tightEach","have hlast"],
 ["lower_tight_closed_outer_calendar","(ht : p=4*total (fun i => outerGrow (a i) (r i)) p)"],
 ["lower_tight_closed_outer_calendar","rw [hc] at h2"],
 ["lower_tight_closed_outer_calendar","have hclock : ∀ i, i≤p"],
 ["lower_tight_closed_outer_calendar","change o=(o+p)%4 at hclose"],
 ["outerProjection","let r := (s.b+(s.c+e)/10)/10"],
 ["lower_tight_actual_calendar","(ha : Admissible L q) (hL : 3≤L)"],
 ["lower_tight_actual_calendar","carry (iterPairs q L i).2 ((iterPairs q L i).1-3)"],
 ["lower_tight_actual_calendar","iterPairs_prefix_evolution q L i ha hL"],
 ["lower_tight_actual_calendar","actual_width_overflow_identity q L p ha"],
 ["lower_tight_actual_calendar","rw [congrFun hg i] at h"]
 ];
 for(const[n,x]of bodyChecks)ok("body-scope",n+" exact reviewed interface "+x,byName.get(n).full_declaration.includes(x));
 const finding=J("source_finding");
 same("source-concern","same exact subject",{module:finding.subject.module,source:finding.subject.source,driver:finding.subject.driver},a.subject);
 same("source-concern","same exact API",finding.subject.API,d.API.pin);
 same("source-concern","two hmon lines",finding.findings[0].source_lines,[134,138]);
 for(const x of finding.findings[0].exact_current_fragments)ok("source-concern","literal concern region",src.includes(x));
 same("source-concern","not a measured compiler failure",finding.findings[0].no_compiler_claim,true);
 const placements=J("author_map").entries.concat(J("author_append").entries);
 same("delivery","55+3 original placements",placements.length,58);
 for(let i=0;i<placements.length;i++)same("delivery",placements[i].path,H.textPin(d["delivery_"+i].raw),placements[i].pin);
 same("execution","author static exact reproduction",I.author_static_reproduction,d.static_checks.raw);
 same("execution","author API exact reproduction",I.author_API_reproduction,d.api_checks.raw);
 same("execution","six source-only declarations",t.types.length,6);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","finite_table_evaluations","graph_enumerations","original_endpoint_requests","ref_mutations"])same("execution",k,a[k],0);
 return{schema:"LOWER_TIGHT_CALENDAR_DISTINCT_FULL_REVIEW_CHECKS_V1",status:metadataFindings.length?"METADATA_FINDINGS":"COMPLETE_STATIC_JOINS_WITH_SEPARATE_SOURCE_CONCERN",subject:a.subject,API:d.API.pin,comparisons:checks.length,metadata_findings:metadataFindings,source_findings:[{document:d.source_finding.pin,kind:"PREENTRY_REFLEXIVITY_CLOSURE",compiler_failure_claim:false}],checks,author_static_comparisons:1761,author_API_comparisons:74,total_comparisons:checks.length+1835,topics:8,execution:{source:0,driver:0,finite_table:0,native:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
