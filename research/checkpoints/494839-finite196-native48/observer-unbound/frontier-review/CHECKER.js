function reviewUnbound48Final(I,H){
 const D=I.documents, checks=[],findings=[],J=k=>JSON.parse(D[k].raw),eq=(a,b)=>H.equal(a,b);
 const t=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);};
 for(const k of Object.keys(D).sort())t("whole reviewer input "+k,eq(H.textPin(D[k].raw),D[k].pin));
 const p=J("plan"),old=J("prior_plan"),x=J("interface"),m=J("manifest"),cp=J("control_peer"),bp=J("prior_bound_peer"),up=J("prior_unbound_peer"),a=J("adoption"),pool=J("providers").providers,cur=J("current"),pi=J("plan_inverse"),si=J("source_inverse"),src=D.source.raw;
 t("current source exact interface",eq(x.source,D.source.pin));t("current plan exact interface",eq(x.plan,D.plan.pin));
 t("unbound interface exact callable text",x.entry==="await observeFinite196Native48(planRaw,input,readMember)");
 t("sole actual owner and preparation permission",x.actual_entry_owner==="Root"&&x.invocation_permitted_now===false);
 t("preparation plan remains unbound",p.status==="UNBOUND_PENDING_ACTUAL_NATIVE_ORIGIN_AND_ORIGINAL_CUSTODY");
 for(const k of ["id","head","stage","job_id"])t("unknown actual origin "+k,p.expected_run[k]===null);
 for(const k of ["control_peer","release","activation"])t("unknown actual publication "+k,p.frozen[k]===null&&x.frozen_controls[k]===null);
 for(const [k,v] of Object.entries(p.current_original_evidence))t("unknown original evidence "+k,v===null);
 t("actual origin binding absent",p.current_origin_binding===null);
 t("actual stage readback absent",p.root_stage_readback===null);
 for(const [k,v] of Object.entries(x.execution))t("zero reviewer and preparation execution "+k,v===0);
 for(const [k,v] of Object.entries(p.execution))t("zero observer plan execution "+k,v===0);
 t("future input exactly six whole documents",eq(x.input_contract.documents,["run","jobs","result","inventory","activation","custody"])&&eq(x.input_contract.documents,p.input_contract.documents));
 t("custody schema and status exact",x.input_contract.custody_schema==="P196_ROOT_NATIVE48_ORIGINAL_CUSTODY_V1"&&x.input_contract.custody_status==="COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING");
 t("actual parent remains distinct from prepared checkpoint",x.required_actual_binding.publication_parent_rule.includes("actual publisher parent")&&x.required_actual_binding.publication_parent_rule.includes("separately"));
 t("activation byte identities remain distinct",x.required_actual_binding.activation_serialization_rule.includes("distinct byte pins")&&x.required_actual_binding.activation_serialization_rule.includes("logical JSON equality"));
 t("no actual outcome or admission inferred",x.required_actual_binding.no_outcome_assumption===true&&x.required_actual_binding.no_admission_before_actual_observer_and_adopter===true);
 t("closed distinct current control peer",cp.status==="CLOSED_COMPACT_FINITE196_NATIVE48_CONTROL"&&cp.findings.length===0);
 for(const k of ["controller","manifest","workflow"]){t("whole current control tuple "+k,eq(cp.subject[k],p.frozen[k]));t("interface current control tuple "+k,eq(x.frozen_controls[k],p.frozen[k]));}
 t("publisher preserved in preparation",eq(cp.subject.publisher,p.current_publication_history.publisher));
 t("entire manifest selected rows",eq(p.targets,m.build_order));
 t("entire manifest counts",eq(p.counts,m.counts)&&eq(x.fixed_counts,m.counts));
 t("nine complete target identities",p.targets.length===9&&new Set(p.targets.map(r=>r.module)).size===9);
 const expectedTypes=[2,1,1,2,3,2,3,2,2],expectedAudits=[2,1,1,2,3,2,1,2,2];
 const ready=new Set(pool.map(r=>r.module));
 t("233 unique admitted providers",pool.length===233&&ready.size===233);
 for(const [i,r]of p.targets.entries()){
  t("ordered selected index "+i,r.index===i);
  t("full type dimension "+i,r.public_type_audit.public_type_count===expectedTypes[i]);
  t("independent ordered audit dimension "+i,r.audits.length===expectedAudits[i]);
  t("fresh selected module "+i,!pool.some(z=>z.module===r.module));
  t("complete qualified or preceding import availability "+i,r.imports.every(z=>["Std","Lean","Lean.Elab.Tactic.Omega"].includes(z)||ready.has(z)));
  t("whole selected driver identity "+i,eq(r.public_type_audit.source,m.build_order[i].public_type_audit.source));
  t("all audit names fully qualified "+i,r.audits.every(z=>z.startsWith(r.module+".")));
  ready.add(r.module);
 }
 t("18 complete public types",p.targets.reduce((n,r)=>n+r.public_type_audit.public_type_count,0)===18);
 t("16 ordered original audits",p.targets.reduce((n,r)=>n+r.audits.length,0)===16);
 t("two FourColumn support types preserved",p.targets[6].module==="P196.OriginalMotifScalarFourColumn"&&p.targets[6].public_type_audit.public_type_count-p.targets[6].audits.length===2&&x.full_type_and_audit_contract.support_examples.full_types===3&&x.full_type_and_audit_contract.support_examples.ordered_audits===1);
 t("all current source and driver bytes",p.targets.reduce((n,r)=>n+r.source.bytes,0)===51733&&p.targets.reduce((n,r)=>n+r.public_type_audit.source.bytes,0)===11131);
 t("actual current authority totals",cur.count===1189&&p.excluded_source_count===1189&&p.counts.copied_object_bytes===134077296&&a.provider_count_after_admission===233);
 for(const k of ["providers","current","adoption","ratification"])t("literal current233 authority pin "+k,eq(x.prior_authority[k],D[k].pin));
 t("prior bound review exact source",eq(bp.subject.source,D.prior_source.pin));
 t("prior bound review exact plan",eq(bp.subject.plan,D.prior_plan.pin));
 t("prior bound review exact closed adoption join",eq(a.observer_peer,D.prior_bound_peer.pin)&&bp.status==="CLOSED_BOUND_CURRENT_ORIGINAL_EVIDENCE"&&bp.findings.length===0);
 t("retained prior unbound review",up.status==="CLOSED_UNBOUND_OBSERVER_PREPARATION_REVIEW"&&up.findings.length===0&&eq(x.prior_closed_observer.unbound_preparation_peer,D.prior_unbound_peer.pin));
 const neutral=s=>s.replace(/^const EXPECTED_PLAN=.*;$/m,"const EXPECTED_PLAN=REVIEWED_PIN;").replace(/Native4[78](?![0-9])/g,"NativeNN").replace(/NATIVE4[78](?![0-9])/g,"NATIVENN").replace(/native4[78](?![0-9])/g,"nativeNN");
 t("whole executable text retained modulo protocol and plan",neutral(src)===neutral(D.prior_source.raw));
 t("source contains exact unbound plan constant",src.includes("const EXPECTED_PLAN="+JSON.stringify(D.plan.pin)+";"));
 t("eleven exact source regions",si.regions.length===11&&eq(si.before,D.prior_source.pin)&&eq(si.after,D.source.pin));
 const changed=[...new Set([...Object.keys(old),...Object.keys(p)])].filter(k=>Object.hasOwn(old,k)!==Object.hasOwn(p,k)||!eq(old[k],p[k]));
 t("exact forty changed plan fields",changed.length===40&&pi.fields.length===40&&new Set(pi.fields.map(r=>r.field)).size===40&&eq([...changed].sort(),pi.fields.map(r=>r.field).sort()));
 for(const k of Object.keys(old).filter(k=>!changed.includes(k)))t("whole unchanged top-level plan field "+k,eq(old[k],p[k]));
 const guards=[
 ["full member byte hashing",'bytesPin(copy),row.pin'],
 ["entire inventory coverage",'memberBytes.size,inventory.files.length'],
 ["strict standard axiom audit",'!text.includes("sorryAx")'],
 ["source and imported audit equality",'sa,ta'],
 ["original full type count",'public_type_count:t.public_type_audit.public_type_count'],
 ["separate candidate public type count",'n+r.public_type_count'],
 ["separate candidate ordered audit count",'n+r.ordered_audits.length'],
 ["two independent total gates",'"all frozen complete public types"'],
 ["independent total audit gate",'"all frozen original audit scopes"'],
 ["partial output never called complete",'complete=!!batch'],
 ["candidate set cleared on finding",'admitted_candidates:findings.length?[]:candidates'],
 ["rejected object inadmissible",'"rejected source object inadmissible "'],
 ["held source requires complete imported types",'if(typePass&&qualified)'],
 ["exact complete original partition",'"complete actual partition cardinality"'],
 ["zero original provider replay",'prior_provider_compiler_invocations:0'],
 ["no automatic retry",'automatic_retry_allowed:false']
 ];
 for(const [n,s]of guards)t("retained observer gate "+n,src.includes(s));
 t("full type audit protocol does not equate counts",!src.includes("public_type_count===t.audits.length")&&!src.includes("public_type_count: t.audits.length"));
 const hist=J("checker_history"),ci=J("checker_inverse");
 t("reviewed checker correction preserves current checker",hist.full_after_checker_utf8===D.author_checker.raw&&eq(hist.new_checker,D.author_checker.pin));
 t("checker history retains sole Copy229 to Copy233 correction",hist.full_before_checker_utf8.replace("Copy229 exact existing objects and verify frozen fresh Lean sources","Copy233 exact existing objects and verify frozen fresh Lean sources")===hist.full_after_checker_utf8);
 t("whole checker lineage current inverse",ci.whole_after_utf8===D.author_checker.raw&&eq(H.textPin(ci.whole_before_utf8),ci.before)&&eq(H.textPin(ci.whole_after_utf8),ci.after));
 t("current author reproduction exact",D.author_replay.raw===D.author_checks.raw);
 const am=J("author_map"),aa=J("author_append");
 t("author complete map subject",eq(am.source,D.source.pin)&&eq(am.plan,D.plan.pin)&&eq(am.interface,D.interface.pin));
 t("author append exact map",eq(aa.map,D.author_map.pin));
 const rows=[...am.entries,...aa.entries];
 t("all17 unique published author paths",rows.length===17&&new Set(rows.map(r=>r.path)).size===17);
 for(const [i,r]of rows.entries())t("whole author placement "+r.path,eq(D["placement_"+i].pin,r.pin)&&eq(H.textPin(D["placement_"+i].raw),r.pin));
 return {schema:"FRONTIER_NATIVE48_UNBOUND_OBSERVER_FINAL_JOINS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_JOINS",comparisons:checks.length,checks,findings,subject:{source:D.source.pin,plan:D.plan.pin,interface:D.interface.pin},actual_observer_invocations:0,actual_native_invocations:0,actual_adopter_invocations:0,original_endpoint_requests:0,ref_mutations:0};
}
