function routingSourcePredicates(p,H) {
 const rows=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const E=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),C=(label,v)=>rows.push({label,pass:v===true});
 const m=p.m,c=p.c,t=c.sources[0],P=p.P,n=p.controller;
 const lit=name=>JSON.parse(n.match(new RegExp("^"+name+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)","m"))[1]);
 const tuple=name=>[...n.match(new RegExp("^"+name+" = \\(([^\\n]*)\\)","m"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
 const specs=lit("TARGET_SPECS"),spec=specs[0],d=lit("SOURCE_DIAGNOSTICS"),all=[...P.accepted_pairs,...P.compiled_proof_providers],seen=new Map(all.map(x=>[x.module,x]));
 C("one source/spec",c.sources.length===1&&specs.length===1);
 for(const[a,b]of [["module","module"],["source_identity","source"],["exact_ordered_audit_names","audits"],["verification_scope","verification_scope"],["proof_claim","proof_claim"],["predecessor","predecessor"]])C("source-loop literal "+a,E(t[a],spec[b]));
 C("original and topological indices",t.original_catalog_sequence===null&&t.full_topological_sequence===1);
 C("fresh entry",E(tuple("CONTINUED_SOURCES"),[])&&t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.native_entries===0);
 C("valid module path",/^P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(t.module));
 C("no provider shadow",!seen.has(t.module));
 C("source identity",E(H(t.full_source_utf8),t.source_identity));
 C("relative source path",t.relative_source===t.module.replaceAll(".","/")+".lean");
 C("exact source imports",E(t.imports,spec.imports)&&E([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports));
 C("copied direct imports",t.imports.every(x=>!x.startsWith("P196.")||seen.has(x)));
 const directives=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
 C("grouped source audit directives",E(directives,t.literal_audit_directives));
 C("literal directives exclude trailing LF",t.literal_audit_directives.every(x=>!x.endsWith("\n")&&!x.includes("\r")));
 C("four actual audit directives",directives.length===4&&directives.length===spec.audits.length);
 C("inline count",t.expected_audit_count===spec.audits.length);
 C("imported count",t.expected_imported_audit_count===spec.audits.length);
 C("imported names",E(t.exact_ordered_imported_audit_names,spec.audits));
 C("empty canonical API bindings",E(t.imported_api_bindings,[]));
 C("empty imported type checks",E(t.imported_type_check_names,spec.type_checks)&&E(spec.type_checks,[]));
 C("four public bindings",t.audit_bindings.length===spec.audits.length&&t.audit_bindings.every(b=>b.declaration_visibility==="public"));
 const protectedIds=new Set([...m.never_enter_source_ids,...m.legacy_unknown_source_ids,...tuple("EXCLUDED_PRIOR_SOURCES"),...all.map(x=>x.source.git_blob)]);
 C("selected source outside protected IDs",!protectedIds.has(t.source_identity.git_blob));
 for(const[name,text]of Object.entries(p.snapshots)){
  C("snapshot identity "+name,E(H(text),m.current_snapshots[name]));
  const vals=new Set();function walk(v){if(typeof v==="string")vals.add(v);else if(Array.isArray(v))v.forEach(walk);else if(v&&typeof v==="object")Object.values(v).forEach(walk);}walk(JSON.parse(text));
  C("snapshot does not contain source "+name,!vals.has(t.source_identity.git_blob)&&!vals.has(t.source_identity.sha256));
 }
 const lines=["import "+t.module,""];
 for(let i=0;i<t.audit_bindings.length;i++){
  const b=t.audit_bindings[i];
  C("public name syntax "+i,/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(b.user_qualified_name));
  C("public name resolution "+i,b.user_qualified_name===b.qualified_name&&b.qualified_name===spec.audits[i]);
  C("source directive binding "+i,b.source_directive===directives[i]&&!b.source_directive.endsWith("\n"));
  lines.push("#print axioms "+b.user_qualified_name,"");
 }
 const audit=lines.join("\n");
 C("full imported audit builder text",audit===t.imported_audit_source_utf8);
 C("full imported audit builder hash",E(H(audit),t.imported_audit_source_identity));
 C("builder ordered endpoints",E(t.audit_bindings.map(b=>b.qualified_name),t.exact_ordered_imported_audit_names));
 C("436-byte operative versus433-byte author history",H(audit).bytes===436&&t.author_imported_audit_identity.bytes===433&&t.author_imported_audit_identity.git_blob==="fb82f8b694b9f2b5d43cc381db88b5881a397760");
 C("forbidden-source scanner",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8));
 const markers=t.full_source_utf8.split(/\r\n|[\n\r\v\f\u0085\u2028\u2029]/).map((text,i)=>({line:i+1,text})).filter(x=>/^\s*#(?:eval|reduce|check)\b/.test(x.text));
 C("whole diagnostics record",E(t.diagnostics,d));
 C("diagnostic current source identity",E(d.source,t.source_identity));
 C("34 diagnostic lines",d.lines.length===34);
 C("exact diagnostic positions",E(markers,d.positions));
 C("exact diagnostic text ordering",E(markers.map(x=>x.text),d.lines)&&d.lines.every(x=>x.startsWith("#check ")));
 C("target source tuple",E(tuple("TARGET_SOURCES"),[t.source_identity.git_blob]));
 C("zero selected edges",E(c.selected_target_dependencies,[]));
 C("four audit vector",E(c.audit_vector,[4]));
 C("flattened inline names",E(c.ordered_inline_audits,c.sources.flatMap(x=>x.exact_ordered_audit_names)));
 C("flattened imported names",E(c.ordered_imported_audits,c.sources.flatMap(x=>x.exact_ordered_imported_audit_names)));
 C("same-run policy unchanged",m.fresh_dependency_policy==="REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN");
 return rows;
}
function verifyRoutingOne(p,H) {
 const J=JSON.parse,canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,E=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const m=J(p.manifest),om=J(p.base_manifest),c=J(p.catalog),oc=J(p.base_catalog),P=J(p.providers),d=J(p.delta),q=J(p.receipt),r=c.sources[0],b=J(p.budget),gd=J(p.graph);
 const rows=[],C=(label,v)=>rows.push({label,pass:v===true});
 const old=p.base_controller,n=p.controller;
 let out="",last=0;for(const s of d.spans){C("forward span "+s.index,s.start>=last&&old.slice(s.start,s.end)===s.before);out+=old.slice(last,s.start)+s.after;last=s.end;}out+=old.slice(last);C("full forward",out===n);
 let inv=n;for(const s of [...d.spans].reverse()){C("inverse span "+s.index,inv.slice(s.current_start,s.current_end)===s.after);inv=inv.slice(0,s.current_start)+s.before+inv.slice(s.current_end);}C("full inverse",inv===old);C("16 spans",d.spans.length===16);
 const decl=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return a.map((v,i)=>({name:v[1],text:s.slice(v.index,a[i+1]?.index??s.length)}));};
 const ad=decl(old),bd=decl(n),pairs=[
 ["original196-bb74-disjunction-repair-one-source-current20-artifact-only","original196-full-collision-routing-repair-one-source-current20-artifact-only"],
 ["P196_BB74_DISJUNCTION_REPAIR_ONE_SOURCE_CURRENT20_CATALOG_V1","P196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_CATALOG_V1"],
 ["FFBA_ROOT_BB74_DISJUNCTION_REPAIR_ONE_ADMISSIONS_V1","FFBA_ROOT_FULL_COLLISION_ROUTING_REPAIR_ONE_ADMISSIONS_V1"],
 ["ONE_FRESH_DISJUNCTION_REPAIR_BOTH_CONSUMED_SOURCES_EXCLUDED","ONE_FRESH_ROUTING_REPAIR_ALL_CONSUMED_SOURCES_EXCLUDED"],
 ["ORIGINAL_ONE_FRESH_BB74_DISJUNCTION_REPAIR_CHECKS","ORIGINAL_ONE_FRESH_FULL_COLLISION_ROUTING_REPAIR_CHECKS"]];
 C("75 declarations",ad.length===75&&bd.length===75);let literal=0;
 for(let i=0;i<ad.length;i++){C("declaration "+i,ad[i].name===bd[i].name);C("unchanged predicate body "+ad[i].name,pairs.reduce((s,[a,b])=>s.replaceAll(a,b),ad[i].text)===bd[i].text);if(ad[i].text===bd[i].text)literal++;}
 C("71 literal declarations",literal===71);
 for(const a of old.matchAll(/^([A-Z_0-9]+) = json\.loads\(r'''[\s\S]*?'''\)/gm)){if(["TARGET_SPECS","SOURCE_DIAGNOSTICS"].includes(a[1]))continue;const actual=n.match(new RegExp("^"+a[1]+" = json\\.loads\\(r'''[\\s\\S]*?'''\\)","m"));C("literal inherited constant "+a[1],actual&&actual[0]===a[0]);}
 const tuple=(s,k)=>[...s.match(new RegExp("^"+k+" = \\(([^\\n]*)\\)","m"))[1].matchAll(/"([^"]*)"/g)].map(x=>x[1]);
 C("append actualf3a exclusion only",E(tuple(n,"EXCLUDED_PRIOR_SOURCES"),[...tuple(old,"EXCLUDED_PRIOR_SOURCES"),q.source.git_blob])&&E(m.excluded_prior_source_ids,tuple(n,"EXCLUDED_PRIOR_SOURCES")));
 for(const k of ["runtime","checker","limits","allowed_axioms","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","global_continuation_entry_prefix","fresh_dependency_policy","unentered_original_admissions","zero_entry_continuation_policy","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots","preservation","cohort_budget_seconds","job_timeout_seconds","provider_policy","read_only_route","artifact_accounting","execution_budget"])C("literal policy "+k,E(m[k],om[k]));
 for(const[k,key]of [["controller","controller_identity"],["catalog","source_catalog"],["providers","provider_catalog"],["workflow","workflow_identity"],["action","action_identity"],["launcher","launcher_identity"]])C("manifest input identity "+k,E(H(p[k]),m[key]));
 C("literal provider47781",H(p.providers).git_blob==="47781ddb0fbf9c0f42140bb1ab085ad078574ce2");
 C("exact selected11f",r.source_identity.git_blob==="11f662e83c3c16df27b27e6f4b54f593f7ec8532"&&E(H(r.full_source_utf8),r.source_identity));
 C("closed selected source peer",r.source_review.PEER.git_blob==="b157d8bb60bafd15f372e1428d2214794c91c917"&&r.source_review.complete_peer_API.git_blob==="ddf53a11f44290b4741064754b1d09b99d0035c3");
 C("current peer subject exact",E(J(p.source_peer).source,r.source_identity)&&E(H(p.source_peer),r.source_review.PEER));
 C("current diagnostics exact pin",E(H(p.diagnostic),r.diagnostics.manifest)&&E(J(p.diagnostic).positions,r.diagnostics.positions)&&E(J(p.diagnostic).lines,r.diagnostics.lines));
 C("same34 diagnostics",E(r.diagnostics.lines,oc.sources[0].diagnostics.lines));
 C("immediate timeout complete receipt",E(H(p.receipt),r.predecessor.receipt)&&q.source.git_blob==="f3a427d6ce67df47a97ba017262a57f2b4ae0703");
 const s=q.stages.compile;
 for(const[k,v]of Object.entries({source:q.source,status:q.status,invocations:q.invocations,wall_timeout:s.wall_timeout,elapsed_seconds:s.elapsed_seconds,exit_code:s.exit_code,stdout_identity:s.stdout_identity,stderr_identity:s.stderr_identity,original_global_entry_path:q.intended_source_entry_file,consumed_current_entry_path:q.original_entry.binding_path,original_binding_identity:q.original_entry.binding_identity,original_creation_commit:q.original_entry.commit}))C("actual predecessor join "+k,E(r.predecessor[k],v));
 C("prior consumed chain literal",E(r.predecessor.prior_consumed_history,oc.sources[0].predecessor));
 C("one timed-out compile empty output",q.invocations===1&&s.exit_code===-9&&s.wall_timeout===true&&s.stdout===""&&s.stderr===""&&Object.keys(q.stages).length===1&&!q.object);
 C("unlocated original failure",r.predecessor.proof_site_location==="UNLOCATED_EMPTY_ORIGINAL_STREAMS"&&r.predecessor.accepted_object===false&&r.predecessor.unchanged_source_reentry===false);
 const bind=q.original_entry.binding;
 C("original run binding join",r.predecessor.original_run.run_id===bind.run_id&&r.predecessor.original_run.job_id===bind.job_id&&r.predecessor.original_run.head===bind.head&&r.predecessor.original_run.run_attempt===bind.run_attempt);
 C("original binding complete hash",E(H(JSON.stringify(bind,null,2)+"\n"),q.original_entry.binding_identity));
 rows.push(...routingSourcePredicates({m,c,P,controller:n,snapshots:{original_providers528:p.original_providers528,original_retiming628:p.original_retiming628}},H));
 const all=[...P.accepted_pairs,...P.compiled_proof_providers],map=new Map(all.map(x=>[x.module,x])),seen=new Set();
 function visit(k){if(!k.startsWith("P196.")||seen.has(k))return;const x=map.get(k);if(!x)throw Error("Missing "+k);x.imports.forEach(visit);seen.add(k);}r.imports.forEach(visit);
 C("exact20 topology",P.count===20&&P.accepted_pairs.length===12&&P.compiled_proof_providers.length===8&&P.native_inline_providers.length===0&&P.donors.length===0&&seen.size===20);
 C("closure20 no unused",c.actual_selected_required_union===20&&c.retained_unused_providers===0&&c.total_union_after_all_selected_PASS===21&&E([...seen].sort(),c.required_closures[0].copied_prerequisites.slice().sort()));
 C("graph20 copied rows",gd.nodes.length===21&&E(gd.nodes.slice(0,20),J(p.base_graph).nodes.slice(0,20))&&E(gd.nodes[20].source,r.source_identity));
 C("prepared no authority",m.status==="PREPARED_INERT_DISTINCT_ROOT_CONTROL_REQUIRED"&&m.review_evidence.current_distinct_control_review.status==="PENDING_DISTINCT_ROOT_ASSEMBLED_CONTROL"&&m.review_evidence.Root_freeze_review.status==="NOT_FROZEN_NO_EXECUTION_AUTHORITY");
 C("manifest correct namespace",m.prefix==="research/checkpoints/"+pairs[0][1]&&m.claim_marker==="ORIGINAL196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_ARTIFACT_ONLY_HOSTED_RESERVED");
 C("catalog correct schema",c.schema===pairs[1][1]);
 C("literal finite budget",H(p.budget).git_blob==="3691d5bbc8030cc32084bce3d692333341e8400a"&&E(H(p.budget),m.execution_budget.model));
 C("immutable GET52",2+1+7+40+2===b.api.immutable_GETs.total);
 C("conservative GET116",52+4+1+41+3+15===b.api.conservative_GET_bound&&116<750);
 C("normal GET68",52+4+1+3+3+5===b.api.normal_first_poll_all_PASS_GETs);
 C("artifact5+1",1+1+1+1+1===b.artifacts.modeled_controller_max&&b.artifacts.modeled_controller_max+1===b.artifacts.modeled_total_max&&b.artifacts.modeled_total_max===6);
 C("five gate outcomes",E(b.outcomes.map(x=>[x.status,x.selected_native_processes,x.selected_compiler_invocations]),[["UNENTERED",0,0],["COMPILE_OR_INLINE_AUDIT_REJECTED",1,1],["OFFICIAL_CHECKER_REJECTED",2,1],["IMPORTED_AXIOM_AUDIT_REJECTED",3,1],["PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",3,1]]));
 C("deadline bounds",3*1200+2*(600+110)+120+120===b.deadline.target_reserve&&(600+110)+300===b.deadline.final_reserve&&19800-5260-1010===b.deadline.entry_cutoff_offset);
 C("workflow namespace/name only",p.workflow===p.base_workflow.replaceAll(pairs[0][0],pairs[0][1]).replaceAll(om.workflow_job_name,m.workflow_job_name));
 C("action name only",p.action===p.base_action.replaceAll(om.workflow_job_name,m.workflow_job_name));
 C("renderer exact pin",E(H(p.renderer),m.root_binding_details.typed_renderer));
 C("freeze only3",E(m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 return{schema:"ORIGINAL196_ROUTING_ONE_CURRENT_INPUT_CHECKS_V1",qualification:"Pure JavaScript actual source-row and imported-builder predicates plus exact structural comparisons. No Python, Lean, endpoint, native or claims run. Live event/owner/activation/absence/runtime predicates remain Root gates.",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failures:rows.filter(x=>!x.pass),declarations:{total:ad.length,literal,namespace_only:ad.length-literal},source_predicate_count:routingSourcePredicates({m,c,P,controller:n,snapshots:{}},H).length,actions:{native:0,claims:0,refs:0,original_log_reads:0,provider_replays:0}};
}
