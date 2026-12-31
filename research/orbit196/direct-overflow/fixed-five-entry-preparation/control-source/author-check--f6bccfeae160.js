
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
const TC=J("traceConfig"),TG=J("traceGuard"),TP=J("tracePlan"),TM=J("traceMap"),OM=J("originalMathPlan"),FP=J("frontierMathPlan"),FC=J("frontierConfig"),OP=J("originalSourcePeer"),delta=J("newDelta");
const target="0382f5497e8824105c94d5fe58310c170c4cfaa5",module="P196.Direct196Overflow.COneAOneEighthNonzero",local="P196.Direct196Overflow.EighthBoundaryLift";
for(const[k,p]of Object.entries(REFS))ok("whole-body-pin:"+k,eq(H.pin(I[k]),p));
ok("unchanged-target-row",eq(MP.targets,OM.targets));ok("unchanged-graph",eq(MP.graph,OM.graph));ok("unchanged-order",eq(MP.topological_order,OM.topological_order));
ok("84-providers-0-pending",MP.provider_count===84&&Object.keys(MP.providers).length===84&&MP.pending_provider_count===0&&Object.keys(MP.pending_providers).length===0);
ok("85nodes-148edges",MP.node_count===85&&Object.keys(MP.graph).length===85&&Object.values(MP.graph).flat().filter(x=>x.startsWith("P196.")).length===148);
const visited=new Set(["Std","Lean"]);for(const m of MP.topological_order){ok("topological:"+m,MP.graph[m].every(d=>visited.has(d)));visited.add(m);}
const rawPin=p=>Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,p[k]]));
ok("original83-count",Object.keys(OM.providers).length===83&&M.absolute_readonly_reuse.providers.length===83);
for(const[m,r]of Object.entries(OM.providers)){ok("literal-original-row:"+m,eq(r,MP.providers[m])&&eq(r,FP.providers[m]));ok("projected-config-row:"+m,eq(C.provider_basis.providers[m],{source:rawPin(r.source),object:rawPin(r.object)})&&eq(FC.provider_basis.providers[m],C.provider_basis.providers[m]));const q=M.absolute_readonly_reuse.providers.filter(q=>q.module===m);ok("literal-copy-route:"+m,q.length===1&&q[0].source_git_blob===r.source.git_blob&&q[0].object_git_blob===r.object.git_blob&&q[0].sha256===r.object.sha256&&q[0].bytes===r.object.bytes&&q[0].source_identity.sha256===r.source.sha256&&q[0].source_identity.bytes===r.source.bytes&&q[0].provider_compilation_or_replay===false&&q[0].permissions===292&&q[0].source_path===TC.basis_ready.path.replace("/READY.json","/work/source/"+m.replaceAll(".","/")+".lean")&&q[0].object_path===TC.basis_ready.path.replace("/READY.json","/work/objects/"+m.replaceAll(".","/")+".olean"));}
const pending=OM.pending_providers[local],selected=MP.providers[local];for(const[k,v]of Object.entries(pending))if(!["status","object"].includes(k))ok("literal24c-interface:"+k,eq(selected[k],v));
ok("same-accepted24c-spec",eq(D,TC.local_verified_provider)&&eq(D,P.local_verified_provider)&&eq(D,M.local_verified_copy_only));
ok("same-accepted24c-authority",eq(selected.authority,J("traceMathPlan").providers[local].authority)&&eq(selected.object,D.object)&&selected.status==="LOCAL_FOUR_GATE_VERIFIED");
ok("no-registry-or-provider-action",selected.authority.canonical_registry_admission===false&&selected.authority.provider_recompilation===false&&D.provider_execution_permitted===false&&G.provider_executions===0&&G.canonical_registry_writes===0);
ok("source-peer-original-tuple",OP.status==="PASS_SOURCE_API_REVIEW_ONLY"&&OP.failed===0&&OP.checks===157&&eq(OP.selected.source,C.inputs.source.pin)&&eq(OP.selected.full,C.inputs.audit.pin)&&eq(OP.selected.imported,C.inputs.imported_axiom.pin)&&eq(OP.selected.plan,C.source_history.plan.pin));
const report=OP.payloads.find(r=>r.name==="report");ok("source-peer-original-report",eq(rawPin(report),C.source_history.peer_report.pin)&&eq(rawPin(report),H.pin(I.originalSourceReport)));
ok("source-peer-wrapper",SP.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&SP.failures===0&&eq(SP.original_packet,H.pin(I.originalSourcePeer))&&eq(SP.historical_plan,H.pin(I.originalMathPlan))&&eq(SP.plan,H.pin(I.newMathPlan)));
for(const[k,b]of Object.entries({source:I.source,audit:I.full,imported_axiom:I.imported})){const pin=H.pin(b),cmd=b.split("\n").filter(x=>x.trimStart().startsWith("#")),ns=module.replace(/^P196\./,""),queries=cmd.map(c=>{const m=c.match(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/);return m?[m[1]==="check"?"check":"axioms",m[2].includes(".")?m[2]:ns+"."+m[2]]:null;});ok("literal-target-body:"+k,eq(pin,C.inputs[k].pin)&&T[k+"_git_sha1"]===pin.git_blob&&eq(T[k+"_pin"],[pin.bytes,pin.sha256]));ok("literal-target-query-order:"+k,eq(cmd,T[k+"_commands"])&&eq(queries,T[k+"_queries"]));ok("literal-target-imports:"+k,eq([...b.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),T[k+"_imports"]));}
ok("public2-0-2-and-events",eq([T.public_theorem_declarations,T.predicate_declarations,T.literal_declarations],[2,0,2])&&eq([T.source_queries.length,0,T.imported_axiom_queries.length,T.audit_queries.length],[2,0,4,2])&&(I.full.match(/^example\b/gm)||[]).length===2);
ok("selected-source-and-plan",T.source_git_sha1===target&&T.module===module&&T.source_plan_git_sha1===H.pin(I.newMathPlan).git_blob&&T.source_review_packet===H.pin(I.newSourcePeer).git_blob);
ok("exact-config-file-links",eq(C.adapter_pin,H.pin(I.newAdapter))&&eq(C.fresh_authority.pin,H.pin(I.newGuard))&&eq(C.inputs.plan.pin,H.pin(I.newMathPlan))&&eq(C.inputs.target.pin,H.pin(I.newTarget))&&eq(C.inputs.source_peer.pin,H.pin(I.newSourcePeer)));
ok("all-disabled",C.execution_authorized===false&&G.execution_authorized===false&&P.execution.authorized===false&&/UNSELECTED/.test(C.status)&&/UNSELECTED/.test(G.status)&&/UNSELECTED/.test(P.status)&&/^PLAN_PIN=None$/m.test(I.newController)&&/^\s+CONTROLLER_PIN=None$/m.test(I.newWorkflow)&&T.enabled===false);
ok("Root-singleton-context",C.owner==="Root972"&&G.owner==="Root972"&&C.target==="0382f5"&&C.control_root==="/workspace/scratch/5c8c105226cc/rootzero_firstentry_0382f5_v1"&&C.context==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/0382f5"&&eq(P.execution.targets,["0382f5"]));
ok("literal-current-consumption-and-reservations",eq(G.consumed_source_ids,TG.consumed_source_ids)&&eq(G.reserved_source_ids,TG.reserved_source_ids)&&eq(G.post_basis_entries,TG.post_basis_entries)&&G.consumed_count===862&&G.reserved_source_ids.length===44&&eq(G.inputs,TG.inputs)&&eq(G.guards,TG.guards)&&eq(G.historical_excluded_source_ids,TG.historical_excluded_source_ids));
ok("Root-selection-adds-only0382",eq(G.root_reserved_sources,[...TG.root_reserved_sources,target])&&!G.consumed_source_ids.includes(target)&&!G.reserved_source_ids.includes(target));
ok("later-outcomes-explicitly-pending",eq(C.pending_later_outcomes,G.pending_later_outcomes)&&eq(P.pending_later_outcomes,G.pending_later_outcomes)&&G.pending_later_outcomes.source_consumption_inferred===false&&eq(G.pending_later_outcomes.sources,["e44680771ef84e9ac21ff60c273bb7a34bcef429","1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"]));
ok("known-actual-receipts-unchanged",eq(C.additional_actual_entries,TC.additional_actual_entries)&&eq(P.additional_actual_entries,C.additional_actual_entries)&&eq(C.preceding6f47,TC.preceding6f47));
ok("original-limits-runner-runtime-unchanged",eq(C.limits,TC.limits)&&C.runner_budget_seconds===750&&C.finalization_reserve_seconds===30&&eq(C.original_runner,TC.original_runner)&&eq(C.basis_ready,TC.basis_ready)&&P.execution.envelope_run_timeout_seconds===900);
ok("original-hydration-activation-unchanged",eq(P.original,TP.original)&&eq(P.original_artifact,TP.original_artifact)&&eq(P.original_envelope,TP.original_envelope)&&eq(P.hydration_limits,TP.hydration_limits)&&eq(P.original_transport_exports,TP.original_transport_exports)&&eq(P.original_envelope_exports,TP.original_envelope_exports)&&P.cleanup_qualification===TP.cleanup_qualification);

const oldBlocks=blocks(I.traceAdapter),newBlocks=blocks(I.newAdapter),frontierBlocks=blocks(I.frontierAdapter);
ok("exact-adapter-inverse",inverse(I.newAdapter,delta.adapter_replacements,I.traceAdapter)===I.traceAdapter);
for(const k of delta.unchanged_adapter_blocks)ok("literal-operational-block:"+k,newBlocks[k]===oldBlocks[k]);
ok("only-disclosed-eight-blocks-change",eq(Object.keys(oldBlocks).filter(k=>oldBlocks[k]!==newBlocks[k]).sort(),["authority","configuration","copied_provider_inputs","prepare","prepared_context","repair_files","run","verified_local_provider_inputs"]));
ok("LocalRun-whole-class-literal",newBlocks.LocalRun===oldBlocks.LocalRun);
ok("local24c-helper-only-dependency-scope-change",newBlocks.verified_local_provider_inputs===oldBlocks.verified_local_provider_inputs.replaceAll("ORIGINAL_PROVIDER_MODULES","LOCAL_PARENT_PROVIDER_MODULES"));
const parentList=JSON.parse(I.newAdapter.match(/^LOCAL_PARENT_PROVIDER_MODULES = (.+)$/m)[1]);
ok("local24c-has-original3-parent-scope",eq([...parentList].sort(),Object.keys(J("liftMathPlan").providers).sort())&&parentList.length===3);
const imports=JSON.parse(I.newAdapter.match(/^ORIGINAL_PROVIDER_IMPORTS = (.+)$/m)[1]);
ok("explicit83-import-table-literal",eq(imports,Object.fromEntries(Object.entries(OM.providers).map(([m,r])=>[m,r.imports])))&&I.newAdapter.match(/^ORIGINAL_PROVIDER_IMPORTS = .+$/m)[0]===I.frontierAdapter.match(/^ORIGINAL_PROVIDER_IMPORTS = .+$/m)[0]);
function originalLoop(s){const at=s.indexOf("    for module in ORIGINAL_PROVIDER_MODULES:");const ends=[s.indexOf("    local_row=",at),s.indexOf("    for module in LOCAL_PROVIDER_MODULES:",at)].filter(x=>x>=0);return s.slice(at,Math.min(...ends));}
ok("original83-copy-loop-byte-literal",originalLoop(newBlocks.copied_provider_inputs)===originalLoop(frontierBlocks.copied_provider_inputs)&&originalLoop(newBlocks.copied_provider_inputs)===originalLoop(oldBlocks.copied_provider_inputs));
ok("finalizer-only-count-and-header-delta",I.newFinalizer===I.traceFinalizer.replace("provider count changed to four.","provider count changed to84.").replace('len(self.report["restored_accepted_objects"]) == 4)','len(self.report["restored_accepted_objects"]) == 84)')&&eq(C.provider_finalizer.pin,H.pin(I.newFinalizer))&&C.provider_finalizer.effective_provider_count===84);
ok("run-only-count-and-description-delta",newBlocks.run===oldBlocks.run.replace('"effective_provider_count":4','"effective_provider_count":84').replace('Actual exact high-block source consumption; four copied providers','Actual exact RootZero source consumption;84 copied providers'));
ok("prepare84-pairs-171-files",newBlocks.prepare.includes('len(context_files)==171')&&newBlocks.prepare.includes('"provider_count":84')&&newBlocks.prepared_context.includes('R["provider_count"]==len(providers)==84')&&newBlocks.prepared_context.includes('len(R["context_files"])==171'));
for(const[k,old,newer]of [["controller","traceController","newController"],["tests","traceTests","newTests"],["workflow","traceWorkflow","newWorkflow"]])ok("exact-envelope-inverse:"+k,inverse(I[newer],delta.envelope_replacements[k],I[old])===I[old]);
ok("no-auto-entry-or-retry",P.execution.automatic_retry===false&&P.execution.automatic_target_iteration===false&&C.automatic_target_iteration===false&&G.automatic_reentry_allowed===false);
ok("113-unique-safe-control-paths",M.files.length===113&&new Set(M.files.map(r=>r.path)).size===113&&M.files.every(r=>!r.path.startsWith("/")&&!r.path.split("/").some(x=>x===".."||x==="."||x==="")&&r.mode===420&&r.operation==="ADD_NEW_CONTROL_ROOT_FILE"));
const byPath=Object.fromEntries(M.files.map(r=>[r.path,r.pin]));
for(const[role,r]of Object.entries({...C.inputs,...Object.fromEntries(Object.entries(C.source_history).map(([k,v])=>["history_"+k,v])),...Object.fromEntries(Object.entries(D.files).map(([k,v])=>["local_"+k,v]))}))ok("map-selected-file:"+role,eq(byPath[r.path],r.pin));
for(const[path,pin]of [["controls/local_copied_provider.py",C.adapter_pin],["CONFIG.local.json",H.pin(I.newConfig)],[C.fresh_authority.path,C.fresh_authority.pin],[C.provider_finalizer.path,C.provider_finalizer.pin]])ok("map-control:"+path,eq(byPath[path],pin));
for(const row of TM.files.filter(r=>!r.path.startsWith("inputs/eighth_trace/")&&!["controls/local_copied_provider.py","controls/finalize_four.py","CONFIG.local.json","inputs/authority_rebind/TRACE_AUTHORITY.json"].includes(r.path)))ok("literal-inherited-file-row:"+row.path,eq(M.files.find(x=>x.path===row.path),row));
ok("fresh-plan-map-pin-join",eq(P.fresh.files,M.files)&&eq(P.fresh.adapter,H.pin(I.newAdapter))&&eq(P.fresh.config,H.pin(I.newConfig))&&eq(P.fresh.guard,H.pin(I.newGuard))&&eq(P.fresh.input_map,H.pin(I.newMap))&&eq(P.fresh.finalizer,H.pin(I.newFinalizer))&&eq(P.fresh.source_peer,H.pin(I.newSourcePeer)));
ok("84-pairs-171-files-2-0-4-2",P.fresh.effective_provider_count===84&&P.fresh.fresh_context_files===171&&eq(P.execution.query_events,[2,0,4,2])&&eq(P.public_interface.ordered_native_events,[2,0,4,2])&&eq(P.preflight.pin,H.pin(I.newTests)));
ok("RootZero-exact-control-review-required",P.independent_control_review.required_report_status==="PASS_HOSTED0382F5_COPIED_PROVIDER_ENVELOPE_REVIEW"&&I.newController.includes('control_review["status"]=="PASS_HOSTED0382F5_COPIED_PROVIDER_ENVELOPE_REVIEW"')&&I.newController.includes('control_review["adapter"]==F["adapter"]')&&I.newController.includes('control_review["input_map"]==F["input_map"]'));
ok("all14-and8-preflight-retained",P.preflight.original_test_count===14&&P.preflight.test_count===8&&([...I.newTests.matchAll(/^    def test_\d\d_\w+\(/gm)]).length===8&&P.preflight.python_status==="NOT_RUN_FOR_THIS_SUCCESSOR");
ok("config-guard-basis-identical",eq(C.provider_basis,G.provider_basis)&&Object.keys(C.provider_basis.providers).length===84&&C.provider_basis.runtime_records===1497);
return {schema:"p196.rootzero-control-author-static-result.v1",status:checks.every(r=>r.pass)?"PASS_STATIC_IDENTITY_AND_DELTA_ONLY":"FAIL_STATIC_CHECKS",checks:checks.length,failed:checks.filter(r=>!r.pass).length,failures:checks.filter(r=>!r.pass),details:checks,native_actions:0,provider_replays:0,python_test_execution:0,qualification:"Actual JavaScript source/data comparisons only. No original mathematical proof, inverse, orbit, provider, compiler, checker, native process, archive or object acquisition is executed."};
