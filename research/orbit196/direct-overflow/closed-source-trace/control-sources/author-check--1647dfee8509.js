
const checks=[];
const ok=(name,value)=>{checks.push({name,pass:!!value});};
const eq=(a,b)=>JSON.stringify(normal(a))===JSON.stringify(normal(b));
function normal(x){return x&&typeof x==="object"?(Array.isArray(x)?x.map(normal):Object.fromEntries(Object.keys(x).sort().map(k=>[k,normal(x[k])]))):x;}
const J=k=>JSON.parse(I[k]);
function blocks(s){const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));}
function inverse(current,changes,original){
 let forward=original;const steps=[];
 for(const d of changes){const positions=[];let at=forward.indexOf(d.before);while(at>=0){positions.push(at);at=forward.indexOf(d.before,at+d.before.length);}
  if(positions.length!==d.count)return null;
  const afterPositions=positions.map((p,i)=>p+i*(d.after.length-d.before.length));
  forward=forward.split(d.before).join(d.after);steps.push({...d,positions:afterPositions});
 }
 if(forward!==current)return null;
 let s=current;for(const d of steps.reverse()){for(const p of [...d.positions].reverse()){if(s.slice(p,p+d.after.length)!==d.after)return null;s=s.slice(0,p)+d.before+s.slice(p+d.after.length);}}
 return s;
}
const C=J("newConfig"),G=J("newGuard"),P=J("newPlan"),M=J("newMap"),MP=J("newMathPlan"),T=J("newTarget"),SP=J("newSourcePeer"),D=C.local_verified_provider;
const BC=J("baseConfig"),BG=J("baseGuard"),BP=J("basePlan"),BM=J("baseMap"),OP=J("traceOriginalPlan"),OPeer=J("tracePeer"),L=J("liftReport"),LC=J("liftConfig"),LT=J("liftTarget"),LM=J("liftManifest"),marker=J("liftConsumption"),done=J("liftCompletion"),hi=J("high45Consumption"),hd=J("high45Completion"),delta=J("newDelta");
const target="e44680771ef84e9ac21ff60c273bb7a34bcef429",module="P196.Direct196Overflow.EighthBoundaryTrace",local="P196.Direct196Overflow.EighthBoundaryLift";
for(const[k,p]of Object.entries(REFS)){ok("whole-body-pin:"+k,eq(H.pin(I[k]),p));}
ok("target-unmodified",eq(MP.targets,OP.targets));ok("graph-unmodified",eq(MP.graph,OP.graph));ok("topological-order-unmodified",eq(MP.topological_order,OP.topological_order));
ok("four-provider-zero-pending",MP.provider_count===4&&MP.pending_provider_count===0&&Object.keys(MP.pending_providers).length===0&&Object.keys(MP.providers).length===4);
ok("five-nodes-four-project-edges",MP.node_count===5&&Object.keys(MP.graph).length===5&&Object.values(MP.graph).flat().filter(x=>x!=="Std"&&x!=="Lean").length===4);
const visited=new Set(["Std","Lean"]);for(const k of MP.topological_order){ok("topological:"+k,MP.graph[k].every(x=>visited.has(x)));visited.add(k);}
for(const[k,r]of Object.entries(OP.providers)){ok("literal-original-provider:"+k,eq(r,MP.providers[k]));ok("original24c-dependency-row:"+k,eq(r,J("liftMathPlan").providers[k]));}
const pending=OP.pending_providers[local],selected=MP.providers[local];
for(const[k,v]of Object.entries(pending)){if(!["status","object"].includes(k))ok("literal24c-interface:"+k,eq(v,selected[k]));}
ok("local-provider-accepted-status",selected.status==="LOCAL_FOUR_GATE_VERIFIED"&&D.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"&&D.provider_execution_permitted===false&&D.canonical_registry_promotion===false);
ok("24c-exact-source-object",D.source.git_blob==="24c2d96d2f94ab7010a120ce8f84b99c00ba695d"&&D.object.git_blob==="32745bd79a1ea3aa5ec4c6791ac684232823aa68"&&eq(D.source,selected.source)&&eq(D.object,selected.object));
ok("24c-original-run",eq(D.original_run,{run_id:52990395298,job_id:164071227975,head:"141d9f65b6d203d265f2627d65ea6b8590e5f5b1"}));
ok("24c-publication-identity",LM.target_source===D.source.git_blob&&LM.target_module===local&&LM.original_run===D.original_run.run_id&&LM.original_job===D.original_run.job_id&&LM.original_head===D.original_run.head&&LM.publication_run===D.publication_run.run_id&&eq(D.original_artifact,LM.original_artifact));
ok("24c-report-completion-source-join",eq(done.result,H.pin(I.liftReport))&&eq(done.source_consumption,H.pin(I.liftConsumption))&&eq(L.source_consumption.pin,H.pin(I.liftConsumption))&&done.source===marker.source&&marker.source===D.source.git_blob&&done.module===local&&marker.module===local);
ok("24c-actual-four-gates",done.status===L.status&&L.status==="PASS_LOCAL_ALL_FOUR_GATES"&&done.accepted===true&&done.actual_stages===4&&done.started_stages===4&&done.not_run_stages.length===0&&done.provider_executions===0&&eq(L.accepted_modules,[local])&&L.final_input_integrity_errors.length===0&&L.local_final_integrity_errors.length===0);
ok("24c-complete-original-stage-order",eq(L.stages.map(x=>x.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&L.stages.every(x=>x.status==="PASS"&&x.returncode===0&&x.started===true));
ok("24c-same-object-accepted",L.generated_objects_preserved.length===1&&L.generated_objects_preserved[0].logical_git_blob===D.object.git_blob&&L.generated_objects_preserved[0].bytes===D.object.bytes&&L.generated_objects_preserved[0].sha256===D.object.sha256&&L.generated_objects_preserved[0].component_accepted===true);
ok("24c-original-query-events",eq([L.modules[0].source_query_count,0,L.modules[0].imported_axiom_query_count,L.modules[0].full_audit_query_count],[7,0,14,7])&&eq(D.query_events,[7,0,14,7]));
for(const role of ["report","completion","source_consumption","ready","accepted_object","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"]){const rows=LM.selected.filter(r=>r.role===role);ok("24c-published-original-member:"+role,rows.length===1&&eq(rows[0].original,D.files[role].pin));}
for(const role of ["source","audit","imported_axiom","plan","target"])ok("24c-original-config-file:"+role,eq(LC.inputs[role].pin,D.files[role].pin));
for(const role of ["config","adapter"])ok("24c-original-consumption-file:"+role,eq(marker[role],D.files[role].pin));
ok("24c-original-guard-and-ready",eq(marker.fresh_authority,D.files.guard.pin)&&eq(marker.ready,D.files.ready.pin)&&eq(marker.three_provider_ready,D.files.ready.pin)&&eq(L.three_provider_context.ready,D.files.ready.pin));
ok("24c-historical-target",LT.source_git_sha1===D.source.git_blob&&eq([LT.source_queries.length,LT.imported_axiom_queries.length,LT.audit_queries.length],[7,14,7])&&LT.literal_declarations===7);
for(const[k,v]of Object.entries({report:"report",completion:"completion",source_consumption:"source_consumption"}))ok("promoted-authority:"+k,eq(selected.authority[k],D.files[v].pin));
ok("promotion-no-registry-admission",selected.authority.canonical_registry_admission===false&&selected.authority.provider_recompilation===false);
ok("historical-source-peer-literal",eq(OPeer.selected.source,C.inputs.source.pin)&&eq(OPeer.selected.full,C.inputs.audit.pin)&&eq(OPeer.selected.imported,C.inputs.imported_axiom.pin)&&eq(OPeer.selected.plan,C.source_history.plan.pin)&&OPeer.status==="PASS_SOURCE_API_IDENTITY_REVIEW_ONLY"&&OPeer.failed===0);
ok("source-peer-attachment",SP.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&SP.failures===0&&eq(SP.original_packet,H.pin(I.tracePeer))&&eq(SP.original_report,H.pin(I.tracePeerReport))&&eq(SP.plan,H.pin(I.newMathPlan))&&eq(SP.source,C.inputs.source.pin));
ok("disabled-target-scope",T.enabled===false&&T.module===module&&T.source_git_sha1===target&&eq([T.public_theorem_declarations,T.predicate_declarations,T.literal_declarations],[4,2,6])&&eq(T.ordered_native_events,[6,0,12,6]));
ok("target-plan-and-peer",T.source_plan_git_sha1===H.pin(I.newMathPlan).git_blob&&T.source_review_packet===H.pin(I.newSourcePeer).git_blob);
for(const [kind,key]of Object.entries({source:"traceSource",audit:"traceFull",imported_axiom:"traceImported"})){const body=I[key],pin=H.pin(body),commands=body.split("\n").filter(x=>x.trimStart().startsWith("#"));const ns=module.replace(/^P196\./,"");const queries=commands.map(c=>{const m=c.match(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/);return m?[m[1]==="check"?"check":"axioms",m[2].includes(".")?m[2]:ns+"."+m[2]]:null;});ok("unchanged-target-file:"+kind,eq(pin,C.inputs[kind].pin)&&T[kind+"_git_sha1"]===pin.git_blob&&eq(T[kind+"_pin"],[pin.bytes,pin.sha256]));ok("exact-target-query-order:"+kind,eq(commands,T[kind+"_commands"])&&eq(queries,T[kind+"_queries"]));ok("exact-target-imports:"+kind,eq([...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),T[kind+"_imports"]));}
ok("six-full-declarations",(I.traceFull.match(/^example\b/gm)||[]).length===6);ok("six-twelve-six-queries",eq([T.source_queries.length,T.imported_axiom_queries.length,T.audit_queries.length],[6,12,6]));
ok("exact-config-links",eq(C.adapter_pin,H.pin(I.newAdapter))&&eq(C.fresh_authority.pin,H.pin(I.newGuard))&&eq(C.inputs.plan.pin,H.pin(I.newMathPlan))&&eq(C.inputs.target.pin,H.pin(I.newTarget))&&eq(C.inputs.source_peer.pin,H.pin(I.newSourcePeer)));
ok("all-disabled-flags",C.execution_authorized===false&&G.execution_authorized===false&&P.execution.authorized===false&&/UNSELECTED/.test(C.status)&&/UNSELECTED/.test(G.status)&&/UNSELECTED/.test(P.status)&&/^PLAN_PIN=None$/m.test(I.newController)&&/^\s+CONTROLLER_PIN=None$/m.test(I.newWorkflow));
ok("root-owned-exact-context",C.owner==="Root972"&&G.owner==="Root972"&&C.target==="e44680"&&C.control_root==="/workspace/scratch/5c8c105226cc/trace_firstentry_e44680_v1"&&C.context==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/e44680"&&P.execution.owner==="Root972"&&eq(P.execution.targets,["e44680"]));
ok("unchanged-original-authority-inputs",eq(G.inputs,BG.inputs)&&eq(G.guards,BG.guards)&&eq(G.historical_excluded_source_ids,BG.historical_excluded_source_ids)&&eq(G.reserved_source_ids,BG.reserved_source_ids));
ok("one-actual-consumed-source-extension",eq(G.consumed_source_ids,[...BG.consumed_source_ids,hi.source].sort())&&G.consumed_count===862&&G.reserved_source_ids.length===44&&eq(G.post_basis_entries.slice(0,6),BG.post_basis_entries)&&G.post_basis_entries.length===7);
ok("root-reserved-adds-only-trace",eq(G.root_reserved_sources,[...BG.root_reserved_sources,target])&&!G.consumed_source_ids.includes(target)&&!G.reserved_source_ids.includes(target));
ok("high45-measured-result-join",hi.source==="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e"&&hd.source===hi.source&&hd.module===hi.module&&eq(hd.source_consumption,H.pin(I.high45Consumption))&&hd.status==="PASS_LOCAL_ALL_FOUR_GATES"&&hd.accepted===true&&hd.actual_stages===4&&hd.provider_executions===0);
const addition=C.additional_actual_entries[3];ok("high45-exact-entry-inputs",C.additional_actual_entries.length===4&&eq(C.additional_actual_entries.slice(0,3),BC.additional_actual_entries)&&addition.source===hi.source&&addition.run_id===52998579259&&addition.job_id===164098760170&&eq(addition.consumption.pin,H.pin(I.high45Consumption))&&eq(addition.completion.pin,H.pin(I.high45Completion))&&eq(G.post_basis_entries[6].pin,addition.consumption.pin));
ok("provider-basis-identities",eq(C.provider_basis,G.provider_basis)&&Object.keys(C.provider_basis.providers).length===4&&Object.entries(C.provider_basis.providers).every(([m,p])=>eq(p.source,Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,MP.providers[m].source[k]])))&&eq(p.object,Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,MP.providers[m].object[k]])))));
ok("literal-original-limits",eq(C.limits,BC.limits)&&eq(P.execution.limits,BP.execution.limits)&&C.runner_budget_seconds===750&&P.execution.envelope_run_timeout_seconds===900&&C.finalization_reserve_seconds===30);
ok("literal-finalizer",eq(C.provider_finalizer,BC.provider_finalizer)&&eq(H.pin(I.baseFinalizer),C.provider_finalizer.pin));
ok("literal-original-archive-and-hydration",eq(P.original_artifact,BP.original_artifact)&&eq(P.original,BP.original)&&eq(P.hydration_limits,BP.hydration_limits)&&eq(P.original_envelope,BP.original_envelope)&&eq(P.original_transport_exports,BP.original_transport_exports)&&eq(P.original_envelope_exports,BP.original_envelope_exports));
ok("no-automatic-entry-or-retry",C.automatic_target_iteration===false&&G.automatic_reentry_allowed===false&&P.execution.automatic_retry===false&&P.execution.automatic_target_iteration===false);
ok("no-provider-invocation-or-promotion",G.provider_executions===0&&G.canonical_registry_writes===0&&T.provider_scope.provider_execution_permitted===false&&T.provider_scope.canonical_pool_admission===false);
const originalBlocks=blocks(I.baseAdapter),newBlocks=blocks(I.newAdapter);
ok("exact-adapter-inverse",inverse(I.newAdapter,delta.adapter_replacements,I.baseAdapter)===I.baseAdapter);
for(const name of delta.unchanged_adapter_blocks)ok("literal-operational-block:"+name,originalBlocks[name]===newBlocks[name]);
ok("only-four-adapter-blocks-change",eq(Object.keys(originalBlocks).filter(k=>originalBlocks[k]!==newBlocks[k]).sort(),["authority","configuration","copied_provider_inputs","verified_local_provider_inputs"]));
for(const [key,old,newer]of [["controller","baseController","newController"],["tests","basePreflight","newTests"],["workflow","baseWorkflow","newWorkflow"]])ok("exact-inverse:"+key,inverse(I[newer],delta.envelope_replacements[key],I[old])===I[old]);
ok("validator-cardinality-only-delta",newBlocks.verified_local_provider_inputs===I.baseValidator.replaceAll("==[4,8,4]","==[7,14,7]").replace('target["literal_declarations"]==4','target["literal_declarations"]==7'));
ok("unchanged-run-control-function",newBlocks.LocalRun===originalBlocks.LocalRun&&newBlocks.run===originalBlocks.run&&newBlocks.consume_once===originalBlocks.consume_once);
ok("113-unique-safe-paths",M.files.length===113&&new Set(M.files.map(r=>r.path)).size===113&&M.files.every(r=>!r.path.startsWith("/")&&!r.path.split("/").some(x=>x===".."||x==="."||x==="")&&r.mode===420&&r.operation==="ADD_NEW_CONTROL_ROOT_FILE"));
const byPath=Object.fromEntries(M.files.map(r=>[r.path,r.pin]));
for(const [role,record]of Object.entries({...C.inputs,...Object.fromEntries(Object.entries(C.source_history).map(([k,v])=>["history_"+k,v])),...Object.fromEntries(Object.entries(D.files).map(([k,v])=>["local_"+k,v]))}))ok("map-complete:"+role,eq(byPath[record.path],record.pin));
for(const[r,p]of [["controls/local_copied_provider.py",C.adapter_pin],["CONFIG.local.json",H.pin(I.newConfig)],[C.fresh_authority.path,C.fresh_authority.pin]])ok("map-control:"+r,eq(byPath[r],p));
for(const row of BM.files.filter(r=>!r.path.startsWith("inputs/high_block/")&&!r.path.startsWith("inputs/local_verified/")&&!["controls/local_copied_provider.py","CONFIG.local.json","inputs/authority_rebind/HIGH_BLOCK_AUTHORITY.json"].includes(r.path)))ok("literal-inherited-map-row:"+row.path,eq(M.files.find(x=>x.path===row.path),row));
ok("fresh-map-plan-identical",eq(P.fresh.files,M.files)&&eq(P.fresh.input_map,H.pin(I.newMap))&&eq(P.fresh.adapter,H.pin(I.newAdapter))&&eq(P.fresh.config,H.pin(I.newConfig))&&eq(P.fresh.guard,H.pin(I.newGuard))&&eq(P.fresh.source_peer,H.pin(I.newSourcePeer)));
ok("hosted-pins-events-and-counts",eq(P.preflight.pin,H.pin(I.newTests))&&P.preflight.test_count===8&&P.preflight.original_test_count===14&&eq(P.execution.query_events,[6,0,12,6])&&P.fresh.effective_provider_count===4&&P.fresh.fresh_context_files===11&&P.source_plan_git_blob===H.pin(I.newMathPlan).git_blob);
ok("historical-peer-scope-honest",eq(P.fresh.independent_adapter_peer,H.pin(I.baseControlReview))&&P.fresh.adapter_peer_scope.includes("not a peer of the new Trace")&&P.independent_control_review.required_report_status==="PASS_HOSTEDE44680_COPIED_PROVIDER_ENVELOPE_REVIEW");
ok("current-original24c-spec-literal",eq(P.local_verified_provider,D)&&eq(M.local_verified_copy_only,D));
ok("current-all-extra-outcomes-literal",eq(P.additional_actual_entries,C.additional_actual_entries)&&eq(P.preceding6f47,C.preceding6f47));
ok("preserved-cleanup-boundary",P.cleanup_qualification===BP.cleanup_qualification);
ok("all-eight-preflight-functions",([...I.newTests.matchAll(/^    def test_\d\d_\w+\(/gm)]).length===8);
ok("tests-not-run-claim",P.preflight.python_status.startsWith("NOT_RUN_FOR_THIS_SUCCESSOR"));
return {schema:"p196.trace-control-author-static-result.v1",status:checks.every(x=>x.pass)?"PASS_STATIC_IDENTITY_AND_DELTA_ONLY":"FAIL_STATIC_CHECKS",checks:checks.length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),details:checks,native_actions:0,provider_replays:0,python_test_execution:0,qualification:"JavaScript data/source comparisons only. No Python process, Lean source, checker, archive, artifact, object acquisition or provider execution occurred."};
