function guard15DataChecks(x,H){
const checks=[];function eq(label,a,b){checks.push({label,ok:H.equal(a,b)});}function yes(label,v){checks.push({label,ok:v===true});}
const {m,s,a,r,q,b,prior,graph,overlay,types,bundle,targets,apis,peers,sourceTexts,driverTexts,qapi,qpeer,qtext}=x;
const bare=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
eq("manifest schema",m.schema,"P196_ORIGINAL_GUARD15_NATIVE_MANIFEST_V1");
eq("selection schema",s.schema,"P196_ORIGINAL_GUARD15_EXACT_SELECTION_V1");
eq("disabled authority",[a.status,a.execution_authorized],["DISABLED_AWAITING_ROOT_FREEZE",false]);
for(const key of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit"])eq("authority:"+key,m[key],a[key]);
for(const key of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit"])eq("selection:"+key,s[key],m[key]);
for(const [k,v] of Object.entries(r.prior_restorations)){eq("old manifest "+k,prior[k],v);eq("new manifest "+k,m[k],v);}
eq("prior runtime",prior.runtime,m.runtime);eq("prior limits",prior.limits,m.limits);
eq("batch identity",[b.run_id,b.head,b.attempt,b.manifest,b.selection],[52989664476,"036ded3ca8fa54f2d9a86531f2096f8174026b45",1,r.original_manifest,r.original_selection]);
eq("nine source outcomes",b.results.map(z=>z.status),["PASS","PASS","PASS","PASS","PASS","IMPORT_TYPE_AUDIT_REJECTED","PASS","PASS","PASS"]);
yes("all originals source PASS",b.results.every(z=>z.original.status==="PASS"));
eq("batch calls",[b.source_compiler_invocations,b.new_guard_source_compiler_invocations,b.dependency_cache_compiler_invocations,b.restored_provider_compiler_invocations,b.prior_fresh_objects_copied,b.imported_type_audit_compiler_invocations,b.prior_passed_type_audit_reexecutions],[9,9,0,0,45,9,0]);
eq("no original uninvoked",b.uninvoked,[]);
for(const k of ["original_manifest","batch","cache","inventory","root_acceptance","root_custody_review"])eq("held/eight same "+k,q[k],r[k]);
eq("held original record",q.original_held_record,r.original_held[0]);eq("held original subject",q.original_subject,prior.build_order[5]);
eq("held original named source",q.source,prior.build_order[5].source);
eq("held gates",[q.currently_usable,q.proof_source_reentry_allowed,q.original_qualification_overwritten],[false,false,false]);
eq("fresh held driver",q.new_driver,m.quarantined_public_type_audit);
eq("authority call bounds",[a.prior_imported_type_audit_reexecutions,a.prior_fresh_objects_copied,a.quarantined_original_objects_copied,a.quarantined_proof_source_recompilations,a.quarantined_imported_type_audit_invocations_max],[0,53,1,0,1]);
eq("selection totals",[targets.length,targets.reduce((n,t)=>n+t.source.bytes,0),targets.reduce((n,t)=>n+t.audits.length,0),targets.reduce((n,t)=>n+t.public_type_count,0)],[4,36742,31,40]);
eq("manifest target identities",targets.map(t=>t.source.git_blob),a.source_ids);
yes("no original14 reentry",targets.every(t=>!b.results.some(z=>z.source.git_blob===t.source.git_blob)));
eq("provider graph counts",graph.counts,{providers:53,quarantined:1,selected:4,modules:58,selected_import_edges:6,missing:0,cycles:0});
eq("provider graph dictionary",graph.providers,x.providers);
eq("provider total object bytes",x.providers.reduce((n,z)=>n+z.object.bytes,0),42191024);
eq("eight provider order",r.rows.map(z=>z.module),[0,1,2,3,4,6,7,8].map(i=>prior.build_order[i].module));
eq("graph selected",graph.selected,targets.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports,role:t.role,partition:t.partition,evidence_kind:t.evidence_kind})));
eq("graph quarantine",graph.quarantined,[{module:q.module,source:q.source,object:q.object,descriptor:m.guard14_quarantine,required_type_audit:q.new_driver,ready:false}]);
eq("overlay actual generation",[overlay.original_guard14_manifest,overlay.original_guard14_batch,overlay.original_guard14_cache,overlay.root_custody_review,overlay.root_accepted_eight,overlay.root_held_return],[r.original_manifest,r.batch,r.cache,r.root_custody_review,r.root_acceptance,q.root_held_custody]);
eq("physical custody",[overlay.physical_evidence_commit,r.physical_evidence_commit,q.physical_evidence_commit],["29a643afa1de6ad9610d197793d84668a12b1a2b","29a643afa1de6ad9610d197793d84668a12b1a2b","29a643afa1de6ad9610d197793d84668a12b1a2b"]);
eq("overlay current parents",overlay.current_qualified_parents,graph.providers.slice(-8));eq("overlay held",overlay.original_held,r.original_held);
eq("overlay selected",overlay.selected_subjects,targets.map(t=>({module:t.module,source:t.source,author_api:t.author_api})));
eq("overlay selected imports",overlay.current_selected_dependencies,graph.selected_import_edges.filter(e=>e.kind==="EARLIER_SELECTED_NEW_SOURCE"));
eq("overlay actions",[overlay.source_changes,overlay.source_execution,overlay.provider_replay],[0,0,0]);
const seen=new Set(x.providers.map(z=>z.module));const bypath=(v,p)=>p.reduce((z,k)=>z[k],v);
for(let i=0;i<targets.length;i++){
 const t=targets[i],api=apis[i],peer=peers[i],src=sourceTexts[i],drv=driverTexts[i];
 eq("target source pin "+i,H.textPin(src),t.source);eq("target driver pin "+i,H.textPin(drv),t.public_type_audit.source);
 eq("target indices "+i,[t.index,t.new_subject_index,t.role,t.partition,t.status],[i,i,"new_guard_source","new_original_target_source","FRESH_NEW_SOURCE_UNCOMPILED"]);
 eq("source source-authority "+i,bypath(api,t.source_authority_binding.api_source_path),t.source);
 eq("source peer-authority "+i,bypath(peer,t.source_authority_binding.peer_source_path),t.source);
 eq("peer status "+i,peer.status,t.source_authority_binding.peer_status);
 eq("driver peer "+i,bypath(peer,t.driver_authority.peer_driver_path),t.public_type_audit.source);
 eq("source reviews "+i,m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:t.source_authority_binding});
 eq("literal source imports "+i,[...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(z=>z[1]),t.imports);
 yes("topological source "+i,t.imports.every(z=>seen.has(z)||["Std","Lean"].includes(z)));seen.add(t.module);
 eq("source options "+i,src.split("\n").filter(z=>z.startsWith("set_option ")),t.options);
 eq("source print labels "+i,src.split("\n").filter(z=>z.startsWith("#print axioms ")),t.literal_ordered_audits);
 eq("driver print labels "+i,drv.split("\n").filter(z=>z.startsWith("#print axioms ")),t.public_type_audit.literal_ordered_audits);
 yes("driver expected names "+i,t.public_type_audit.literal_ordered_audits.every((z,j)=>z==="#print axioms "+t.audits[j]||z==="#print axioms "+t.audits[j].slice(t.module.length+1)));
 eq("driver examples "+i,[...drv.matchAll(/^example\b/gm)].length,t.public_type_count);
 eq("bundle exact text "+i,bundle.rows[i].full_source,src);eq("bundle binding "+i,[bundle.rows[i].source,bundle.rows[i].module,bundle.rows[i].role],[t.source,t.module,t.role]);
 eq("type rows "+i,types.new_modules[i].rows.length,t.public_type_count);eq("type driver "+i,types.drivers[i],t.public_type_audit);
 for(const row of types.new_modules[i].rows)yes("complete example "+i+":"+row.name,drv.includes(row.example));
 yes("no new proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(src+drv));
}
eq("prior14 public counts",types.prior_guard14_passed_modules.map(z=>z.rows.length),[4,8,5,6,6,19,3,12]);
eq("prior14 exact type receipts",m.prior_guard14_public_type_audits.map(z=>z.receipt),[0,1,2,3,4,6,7,8].map(i=>b.imported_type_audit_results[i]));
const d=m.quarantined_public_type_audit,qb=m.source_reviews.quarantined_audit,p=qapi.audit_only_protocol;
eq("held author source",qapi.subjects[0].source,q.source);eq("held peer source",qpeer.source,bare(q.source));eq("held peer driver",qpeer.current_driver,bare(d.source));
eq("held peer object",qpeer.original_object,q.object);eq("held peer status",qpeer.status,qb.peer_status);eq("held peer API",qpeer.author_api,qb.author_api);
eq("held peer actual authority",[qpeer.current_guard14_adoption,qpeer.current_guard14_cache],[r.root_acceptance,r.cache]);
eq("held current authority",[qb.original_source,qb.original_object,qb.original_held_custody,qb.author_api,qb.current_driver],[q.source,q.object,q.root_held_custody,q.repair_api,d.source]);
eq("held API driver",qapi.public_type_drivers[0].source,d.source);eq("held API driver bytes",qapi.public_type_drivers[0].source_text,qtext);
eq("held audit protocol",[p.restore_exact_original_object,p.proof_source,p.fresh_driver,p.required_public_types,p.required_ordered_audits],[q.object,bare(q.source),d.source,10,d.audits]);
eq("held protocol limits",p.limits,m.limits);eq("held protocol statuses",[p.admit_only_after_fresh_type_audit_pass,p.currently_usable,p.original_proof_recompilations,p.accepted_provider_recompilations,p.separate_official_object_checker],[true,false,0,0,false]);
eq("held original ordered audits",d.audits,prior.build_order[5].audits);eq("held print labels",qtext.split("\n").filter(z=>z.startsWith("#print axioms ")),d.audits.map(z=>"#print axioms "+z));
eq("held examples",[...qtext.matchAll(/^example\b/gm)].length,10);eq("held historical custody",types.historical_guard14_held_type_contract.held_custody,q.root_held_custody);
for(let i=0;i<10;i++){const row=types.quarantined_module.rows[i],decl=qapi.public_type_drivers[0].type_renderings[i];eq("held full type "+i,[row.name,row.full_type,row.driver_full_type,row.complete_type_header],[decl.qualified_name,decl.source_full_type,decl.driver_full_type,decl.source_header]);yes("held complete example "+i,qtext.includes(row.example));}
yes("held no bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(qtext));
return{comparisons:checks.length,findings:checks.filter(z=>!z.ok),checks};}