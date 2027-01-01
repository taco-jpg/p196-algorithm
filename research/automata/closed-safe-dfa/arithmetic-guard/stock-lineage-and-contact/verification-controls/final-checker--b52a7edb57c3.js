function checkObserver33Final(T,H){
 const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});const ok=(name,a)=>eq(name,!!a,true);
 const P=JSON.parse(T.plan), B=JSON.parse(T.parent_plan), V=JSON.parse(T.plan_inverse), S=JSON.parse(T.schema);
 const A=JSON.parse(T.api), I=JSON.parse(T.index), Q=JSON.parse(T.qualification), C=JSON.parse(T.control_peer), R=JSON.parse(T.results);
 const M=JSON.parse(T.map), E=JSON.parse(T.append), K=JSON.parse(T.author_checks);
 const pin=k=>H.textPin(T[k]);const order=(x,keys)=>Object.fromEntries(keys.map(k=>[k,x[k]]));
 eq("plan inverse before pin",V.before,pin("parent_plan"));eq("plan inverse after pin",V.after,pin("plan"));
 eq("plan change count",V.changes.length,24);
 let f=JSON.parse(T.parent_plan);
 for(const c of V.changes){eq("forward prior "+c.key,{has:Object.hasOwn(f,c.key),value:Object.hasOwn(f,c.key)?f[c.key]:null},{has:c.existed_before,value:c.before});if(c.existed_after)f[c.key]=c.after;else delete f[c.key];}
 eq("complete plan forward bytes",JSON.stringify(order(f,V.after_key_order),null,2)+"\n",T.plan);
 let b=JSON.parse(T.plan);
 for(const c of [...V.changes].reverse()){eq("reverse current "+c.key,{has:Object.hasOwn(b,c.key),value:Object.hasOwn(b,c.key)?b[c.key]:null},{has:c.existed_after,value:c.after});if(c.existed_before)b[c.key]=c.before;else delete b[c.key];}
 eq("complete plan reverse bytes",JSON.stringify(order(b,V.before_key_order),null,2)+"\n",T.parent_plan);
 eq("schema plan",S.expected_plan,pin("plan"));eq("schema entry",S.entry_point,"observeOriginalGuard33(planRaw, input, readMember)");
 eq("schema input",S.input.schema,"P196_GUARD33_ORIGINAL_RESULT_INPUT_V1");eq("schema output",S.output.schema,"P196_GUARD33_RESULT_OBSERVER_REPORT_V1");
 eq("schema old38",S.unchanged_scope.old38_omission_payloads,38);eq("schema exact54",S.unchanged_scope.composite_provider_count,54);
 eq("schema current counts",[S.inherited_saved_scope.total_providers,S.inherited_saved_scope.new_source_targets,S.inherited_saved_scope.full_public_types,S.inherited_saved_scope.ordered_audits],[54,14,63,49]);
 eq("schema indices",S.added_scope.original_source_indices,[0,1,2,15]);eq("schema type positions",S.added_scope.admission_and_type_positions,[0,1,2,3]);
 eq("schema 953",S.added_scope.excluded_source_count,953);eq("schema no new credit",S.added_scope.new_type_or_audit_credit,0);
 eq("schema complete four-object bytes",S.added_scope.fully_emitted_added_object_bytes,2132680);
 eq("schema zero execution",S.execution,{native_controller_or_source_or_type:0,archive_or_original_endpoint_requests:0,ref_or_ledger_writes:0,actual_result_observer_calls_by_author:0});
 for(const [field,key]of [["source","source"],["expected_plan","plan"],["input_schema","schema"]])eq("API subject "+field,A.subject[field],pin(key));
 eq("API source inverse",A.preservation.whole_source_inverse,pin("inverse"));eq("API plan inverse",A.preservation.whole_plan_inverse,pin("plan_inverse"));
 eq("API parent source",A.parent.source,pin("parent_source"));eq("API parent plan",A.parent.expected_plan,pin("parent_plan"));
 eq("API fixed scope",[A.scope.provider_count,A.scope.fresh_source_count,A.scope.full_public_types,A.scope.ordered_source_audits,A.scope.current_excluded_source_identities],[54,14,63,49,953]);
 eq("API raw byte counts",[A.scope.provider_object_bytes,A.scope.provider_carrier_bytes,A.scope.fresh_source_bytes,A.scope.driver_bytes],[37465576,28165953,176833,77365]);
 eq("API source regions",A.preservation.exact_sequential_regions,30);eq("API original50",A.preservation.original50_restoration_readers,"BYTE_LITERAL");
 eq("API reader",A.added_reader.source,pin("added32"));eq("API original indices",A.added_reader.original_indices,[0,1,2,15]);
 eq("API separate type positions",A.added_reader.admission_type_positions,[0,1,2,3]);eq("API copied positions",A.added_reader.copied_provider_indices,[50,51,52,53]);
 eq("API retained credit",[A.added_reader.public_types_preserved,A.added_reader.ordered_audits_preserved,A.added_reader.new_type_or_audit_credit],[29,21,0]);
 eq("API exact input fields",A.added_reader.current_inputs_verified_fields,45);
 eq("API canonical controls",A.current_control.frozen,P.frozen);
 eq("API current peer",A.current_control.whole_current_peer,pin("control_peer"));eq("API qualification",A.current_control.additive_qualification,pin("qualification"));
 eq("qualification source",Q.subject.source,pin("source"));eq("qualification plan",Q.subject.plan,pin("plan"));
 eq("qualification preserved marker",Q.preserved_historical_plan_marker,P.current_control_review);
 eq("qualification canonical API",Q.canonical_author_api,A.current_control.canonical_author_api);
 eq("qualification closed peer",Q.whole_current_control_peer,pin("control_peer"));
 eq("qualification status",Q.whole_current_control_peer_status,C.status);
 for(const k of ["controller","authority","workflow"]){eq("peer frozen "+k,C.subject[k],P.frozen[k]);eq("qualification frozen "+k,Q.exact_current_frozen[k],P.frozen[k]);}
 for(const k of ["manifest","selection","interface"]){eq("peer current "+k,C.subject[k],P[k]);eq("qualification current "+k,Q["exact_"+k],P[k]);}
 eq("canonical API peer join",C.subject.API,Q.canonical_author_api);
 eq("API final recorded checks",A.static.results,pin("author_checks"));eq("author reported totals",[K.comparisons,K.findings.length],[361,0]);
 eq("API recorded case pins",A.focused_synthetic.results,pin("results"));
 eq("recorded subject",R.subject,{source:pin("source"),plan:pin("plan"),schema:pin("schema")});
 const names=["all54_fourteen_pass","missing_index15_type_receipt","added32_omission_forbidden","missing_latest32_batch_snapshot","wrong953_input_count"];
 eq("recorded executed cases",R.cases.map(c=>c.name),names);eq("recorded totals",[R.executed_count,R.passed_count,R.failed_count],[5,5,0]);
 for(const c of R.cases){eq("case passed "+c.name,c.pass,true);eq("case actual evidence "+c.name,c.actual33_evidence_used,false);eq("case original indices "+c.name,c.new_original_indices,[0,1,2,15]);eq("case copy indices "+c.name,c.copied_indices,[50,51,52,53]);eq("case admission gate "+c.name,c.adoptable_count,c.name===names[0]?14:0);ok("case result predicate "+c.name,c.name===names[0]?c.findings===0:c.findings>0);}
 eq("baseline all objects",R.cases[0].four_object_reads,[true,true,true,true]);
 eq("two cases explicitly unrun",R.defined_but_unexecuted,["missing_index15_object","corrupt_index15_object"]);
 eq("API same unrun qualification",A.focused_synthetic.defined_unexecuted_cases,R.defined_but_unexecuted);
 eq("recorded no original executions",[R.actual_guard33_evidence_used,R.original_endpoint_requests,R.source_provider_type_or_controller_executions,R.ref_changes,R.prior_suite_reexecutions],[false,0,0,0,0]);
 eq("API author no actual evidence",A.execution.actual_guard33_evidence_reads,0);
 const fix=JSON.parse(T.delivery["91a7503cea40097acc725ae4c3427dc2a8922d1c"]),hist=JSON.parse(T.delivery["25e4ac41fdfe8e525039e1c748d710b9efe2823b"]);
 eq("checker-only correction subject",fix.subject_source,pin("source"));eq("checker-only correction zero amendment",fix.subject_amendments,0);
 eq("fixture-only correction source unchanged",hist.subject_source_changed,false);eq("fixture-only correction plan unchanged",hist.subject_plan_changed,false);
 eq("fixture-only before observer result",hist.observer_results_before_correction,0);
 eq("index current API",I.API,pin("api"));eq("index map",I.MAP,pin("map"));
 eq("index scope",I.scope,{providers:54,selected_sources:14,full_public_types:63,audits:49,exclusions:953});
 eq("map payload count",M.files.length,25);eq("append count",E.files.length,3);eq("append main map",E.main_map,pin("map"));
 for(const r of [...M.files,...E.files])eq("full readback "+r.path,H.textPin(T.delivery[r.git_blob]),{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256});
 const findings=checks.filter(r=>!r.pass);return {schema:"P196_OBSERVER33_DISTINCT_FINAL_JOIN_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,execution:{actual_observer_runs:0,synthetic_runs:0,source_provider_type_or_controller_runs:0,original_endpoint_requests:0,ref_changes:0}};
}