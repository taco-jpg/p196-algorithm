function checkGuard37Static(I,H) {
 const out=[],eq=H.equal;
 const ck=(name,value)=>out.push({name,pass:!!value});
 const m=I.manifest,a=I.authority,s=I.selection,old=I.parent_manifest,b=I.batch,ad=I.adoption,c=I.context,p=I.prior_context,d=I.descriptor,g=I.graph,o=I.owner;
 ck("disabled authority",a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1"&&a.status==="DISABLED_REVIEW_REQUIRED"&&a.execution_authorized===false);
 ck("manifest schema",m.schema==="P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1");
 ck("selection schema",s.schema==="P196_ORIGINAL_GUARD37_EXACT_SELECTION_V1"&&s.status==="FIXED_EIGHTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY");
 const strip=(x,keys)=>Object.fromEntries(Object.entries(x).filter(([k])=>!keys.includes(k)));
 ck("literal selection",eq(strip(s,["schema","status"]),strip(m,["schema","selection"])));
 const shared=I.validate.split('shared=(')[1].split(')\n')[0].match(/"[^"]+"/g).map(x=>JSON.parse(x));
 for(const k of shared)ck("authority/"+k,eq(m[k],a[k]));
 ck("current counts",eq(m.counts,I.counts));
 ck("validator counts literal",eq(JSON.parse(I.validate.match(/expected_counts=(\{[^\n]+\})/)[1]),I.counts));
 ck("current context",c.status==="CURRENT_AFTER_COMPLETE_ORIGINAL36_PARTITION"&&c.count===962&&c.prior_count===960&&eq(c.prior_context,old.current_consumption_context));
 ck("append only",eq(c.excluded_source_ids,p.excluded_source_ids.concat(c.entered_guard36.map(r=>r.source.git_blob)))&&new Set(c.excluded_source_ids).size===962);
 ck("historical35 separate",eq(c.guard35_zero_entry_history,m.guard35_pre_entry_snapshot)&&old.build_order.length===19&&m.build_order.length===18);
 ck("current36 entry/adoption",eq(c.entered_guard36,ad.consumed)&&eq(c.guard36_uninvoked,ad.uninvoked));
 ck("measured source partition",eq(b.results.map(r=>r.index),[0,1])&&eq(b.results.map(r=>r.status),["PASS","REJECTED"])&&eq(b.results.map(r=>r.original.status),["PASS","REJECTED"]));
 ck("one complete admission",eq(ad.source_and_type_admissions.map(r=>r.index),[0])&&b.imported_type_audit_results.length===1&&b.imported_type_audit_results[0].status==="PASS"&&b.imported_type_audit_compiler_invocations===1);
 ck("adoption scope",ad.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"&&ad.original_provider_count===58&&ad.provider_count_after_admission===59&&ad.original_pool_unchanged===true&&ad.separate_affine_providers_unchanged===true&&ad.new_original_object_bytes===278872&&ad.findings.length===0);
 ck("batch/custody",eq(b.manifest,m.historical_original36_manifest)&&eq(ad.custody,m.guard36_consumption_snapshot.custody)&&eq(I.custody.inventory,m.guard36_consumption_snapshot.inventory)&&I.custody.run_id===b.run_id&&I.custody.activation_commit===b.head);
 const members=Object.fromEntries(I.inventory.files.map(r=>[r.path,r.pin]));
 ck("inventory batch/cache",eq(members["control_evidence/BATCH_RECEIPT.json"],m.guard36_consumption_snapshot.batch)&&eq(members["control_evidence/FRESH_CACHE_MANIFEST.json"],m.guard36_consumption_snapshot.cache));
 const succ=Object.fromEntries(old.build_order.slice(1).map((r,i)=>[r.source.git_blob,m.build_order[i].source.git_blob]));
 ck("seven source successors",Object.entries(succ).filter(([x,y])=>x!==y).length===7);
 ck("all17 uninvoked",eq(b.uninvoked.map(r=>r.index),Array.from({length:17},(_,i)=>i+2)));
 for(const r of c.guard36_uninvoked){const f="source_"+r.index,br=b.uninvoked.find(x=>x.index===r.index);
 ck("uninvoked/"+r.index,r.status==="EXPLICIT_UNINVOKED"&&br.status==="EXPLICIT_UNINVOKED"&&br.compiler_invocations===0&&br.blocked_imports.length>0&&eq(members[f+"/UNINVOKED.json"],r.evidence.uninvoked)&&!members[f+"/SOURCE_CONSUMED.json"]&&!members[f+"/PROCESS_STARTED.json"]&&m.build_order.some(t=>t.module===r.module&&t.source.git_blob===succ[r.source.git_blob])&&!c.excluded_source_ids.includes(r.source.git_blob));}
 ck("saved36 all authorities",eq(d.authorities,m.guard36_consumption_snapshot)&&Object.keys(d.authorities).length===8);
 for(const [k,v]of Object.entries(d.parent_saved58.manifest_bindings))ck("old58 manifest/"+k,eq(m[k],v));
 ck("copy0 to58",eq(d.providers.map(r=>r.index),[58])&&eq(d.providers.map(r=>r.original_index),[0]));
 ck("retention exact",eq(m.adopted_guard36_retention,d.providers.map(r=>({path:r.retained_path,pin:r.object}))));
 ck("provider counts",g.providers.length===59&&g.providers.reduce((n,r)=>n+r.object.bytes,0)===38932776);
 ck("previous58 providers literal",eq(g.providers.slice(0,58),I.parent_graph.providers));
 ck("all provider owners",eq(o.current_owners.slice(0,59).map(r=>Object.fromEntries(["module","source","object","imports","kind","transport_kind"].map(k=>[k,r[k]]))),g.providers));
 ck("all selected owners",eq(o.current_owners.slice(59).map(r=>Object.fromEntries(["module","source","imports"].map(k=>[k,r[k]]))),m.build_order.map(r=>Object.fromEntries(["module","source","imports"].map(k=>[k,r[k]])))));
 ck("77 distinct modules",g.module_order.length===77&&new Set(g.module_order).size===77);
 const seen=new Set(["Std","Lean"]);for(const r of [...g.providers,...m.build_order]){ck("dependency/"+r.module,r.imports.every(x=>seen.has(x)));seen.add(r.module);}
 ck("source/driver totals",m.build_order.reduce((n,r)=>n+r.source.bytes,0)===222415&&m.build_order.reduce((n,r)=>n+r.public_type_audit.source.bytes,0)===93577);
 ck("type/audit totals",m.build_order.reduce((n,r)=>n+r.public_type_count,0)===70&&m.build_order.reduce((n,r)=>n+r.audits.length,0)===57);
 ck("uppercase only15",eq(m.build_order.flatMap((t,i)=>t.type_authority.public_predicate==="VISIBILITY_PUBLIC_UPPERCASE"?[i]:[]),[15]));
 for(let i=0;i<18;i++){const t=m.build_order[i],prior=old.build_order[i+1],root=I.root_targets[i],row=I.bundle.rows[i];
 ck("exact target/"+i,t.index===i&&t.module===prior.module&&eq(t.source,root.source)&&eq(t.public_type_audit.source,prior.public_type_audit.source)&&!c.excluded_source_ids.includes(t.source.git_blob));
 ck("whole source/"+i,eq(H.textPin(row.full_source),t.source));
 ck("whole driver/"+i,eq(H.textPin(row.full_driver),t.public_type_audit.source)&&row.full_driver===I.parent_bundle.rows[i+1].full_driver);
 ck("audits/"+i,eq(t.audits,root.ordered_audits)&&t.audits.every(x=>typeof x==="string")&&eq(t.audits,t.public_type_audit.audits));
 ck("source peer binding/"+i,eq(t.independent_peer,root.peer)&&eq(t.source_authority_binding,root.source_authority_binding));}
 for(const r of I.types.rows){const row=I.bundle.rows[r.source_index],prior=I.parent_types.rows.find(x=>x.qualified_name===r.qualified_name);
 ck("full header/"+r.qualified_name,row.full_source.slice(r.source_header_start_utf16,r.source_header_end_utf16)===r.complete_source_header&&eq(H.textPin(r.complete_source_header),r.source_header_identity)&&r.complete_source_header===prior.complete_source_header&&r.complete_source_type===prior.complete_source_type);
 ck("full example/"+r.qualified_name,row.full_driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16)===r.complete_imported_example&&eq(H.textPin(r.complete_imported_example),r.imported_example_identity)&&r.complete_imported_example===prior.complete_imported_example);}
 ck("exact peer-status gate",I.validate.includes('peer["status"]==binding["peer_status"]')&&m.build_order[0].source_authority_binding.peer_status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 ck("source/type gate literal",I.source_type_gate_literal===true);
 ck("saved36 helper literal",I.controller.includes(I.helper));
 ck("current components literal",["validate","main","finalizer"].every(k=>I.controller.includes(I[k])));
 ck("current activation filename",I.controller.includes('"original-guard37-ACTIVATE.json"')&&I.workflow.includes('"original-guard37-ACTIVATE.json"'));
 ck("uppercase staged controller",I.controller.includes('"/CONTROLLER.py"'));
 ck("disabled plan status",I.controller.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'));
 ck("no automatic retry",m.automatic_retry_allowed===false&&a.automatic_retry_allowed===false);
 return {schema:"P196_GUARD37_AUTHOR_STATIC_CHECKS_V1",comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,source_provider_type_controller_helper_observer_execution:false};
}
