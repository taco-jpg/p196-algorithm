function checkTrace(I,H){
 const rows=[],stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>stable(a)===stable(b);
 const ok=(name,value)=>rows.push({name,passed:!!value}),B=I.before,N=I.after,J=(D,k)=>JSON.parse(D[k].body);
 for(const [scope,files]of [["before",B],["after",N],["receipts",I.receipts]])for(const[k,f]of Object.entries(files))ok("whole identity "+scope+" "+k,eq(H.pin(f.body),f.pin));
 const G=J(N,"Guard"),g=J(B,"Guard"),C=J(N,"Config"),c=J(B,"Config"),M=J(N,"InputMap"),m=J(B,"InputMap"),P=J(N,"HostedPlan"),p=J(B,"HostedPlan"),A=J(N,"ActivationTemplate"),a=J(B,"ActivationTemplate"),S=J(N,"StageContract"),s=J(B,"StageContract");
 const E=JSON.parse(I.receipts.consumption.body),D=JSON.parse(I.receipts.completion.body),O=JSON.parse(I.receipts.outcome.body),source="e44680771ef84e9ac21ff60c273bb7a34bcef429",module="P196.Direct196Overflow.EighthBoundaryTrace";
 ok("original Trace exact source and module",[E,D,O].every(x=>x.source===source&&x.module===module));
 ok("original durable consumption semantics",E.schema==="p196.root972.local-source-entry.v1"&&E.status==="ENTERED_RESULT_NOT_YET_KNOWN"&&E.automatic_reentry_allowed===false);
 ok("original four-stage completion",D.status==="PASS_LOCAL_ALL_FOUR_GATES"&&D.accepted===true&&D.actual_stages===4&&D.started_stages===4&&D.not_run_stages.length===0&&D.provider_executions===0);
 ok("exact receipt and original result links",eq(D.source_consumption,I.receipts.consumption.pin)&&eq(O.source_consumption,I.receipts.consumption.pin)&&eq(O.completion,I.receipts.completion.pin)&&eq(O.original_report,D.result));
 ok("actual selected original event",O.run===53004154776&&O.job===164117544803&&O.activation.commit==="8ac6a240807667c2a4438c1789383d645fddfad9"&&O.process.exit_code===0&&O.process.processes_started===1&&O.process.reaped===true);
 ok("original Trace event and no provider execution",eq(O.query_events,[6,0,12,6])&&O.accepted_provider_executions===0);
 ok("unique new consumed union",g.consumed_count===862&&G.consumed_count===863&&!g.consumed_source_ids.includes(source)&&eq(G.consumed_source_ids,[...g.consumed_source_ids,source].sort())&&new Set(G.consumed_source_ids).size===863);
 ok("44 old conservative reservations literal",G.reserved_source_ids.length===44&&eq(G.reserved_source_ids,g.reserved_source_ids)&&!G.reserved_source_ids.includes(source));
 ok("Root ownership appended only Trace",eq(G.root_reserved_sources,[...g.root_reserved_sources,source]));
 ok("seven previous consumption rows literal",g.post_basis_entries.length===7&&G.post_basis_entries.length===8&&eq(G.post_basis_entries.slice(0,7),g.post_basis_entries));
 const newEntry=G.post_basis_entries[7],recent=C.additional_actual_entries[4];
 ok("eighth post-basis original marker",newEntry.source===source&&newEntry.module===module&&eq(newEntry.pin,I.receipts.consumption.pin));
 ok("four previous additional outcomes literal",c.additional_actual_entries.length===4&&C.additional_actual_entries.length===5&&eq(C.additional_actual_entries.slice(0,4),c.additional_actual_entries));
 ok("exact Trace outcome extension",recent.source===source&&recent.module===module&&recent.run_id===O.run&&recent.job_id===O.job&&recent.head===O.activation.commit&&recent.accepted===true&&recent.actual_stages===4&&eq(recent.consumption.pin,I.receipts.consumption.pin)&&eq(recent.completion.pin,I.receipts.completion.pin));
 ok("guard outcome is original full Root record",eq(G.trace_original_outcome,I.receipts.outcome.pin));
 const guardChanges=new Set(["consumed_count","consumed_source_ids","root_reserved_sources","post_basis_entries","qualification","trace_original_outcome"]);
 for(const k of Object.keys(g))if(!guardChanges.has(k))ok("unchanged guard "+k,eq(G[k],g[k]));
 ok("guard only permitted key addition",eq(Object.keys(G).sort(),[...Object.keys(g),"trace_original_outcome"].sort()));
 const configChanges=new Set(["adapter_pin","fresh_authority","additional_actual_entries"]);
 for(const k of Object.keys(c))if(!configChanges.has(k))ok("unchanged config "+k,eq(C[k],c[k]));
 ok("config no new keys",eq(Object.keys(C),Object.keys(c)));
 ok("exact adapter and guard pin propagation",eq(C.adapter_pin,N.Adapter.pin)&&eq(C.fresh_authority.pin,N.Guard.pin)&&C.fresh_authority.path===c.fresh_authority.path);
 ok("target remains unentered and absent from consumed set",!G.consumed_source_ids.includes(G.target)&&G.target==="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"&&G.module==="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock");
 ok("all original85 provider identities literal",eq(C.provider_basis,c.provider_basis)&&Object.keys(C.provider_basis.providers).length===85&&eq(C.local_verified_providers,c.local_verified_providers)&&!Object.hasOwn(C.provider_basis.providers,module));
 ok("source and source-history tuple literal",eq(C.inputs,c.inputs)&&eq(C.source_history,c.source_history)&&eq(C.provider_finalizer,c.provider_finalizer));
 const changedPaths={"controls/local_copied_provider.py":N.Adapter.pin,"CONFIG.local.json":N.Config.pin,"inputs/authority_rebind/ACTUAL_HIGH_BLOCK_AUTHORITY.json":N.Guard.pin};
 const expectedRows=m.files.map(x=>Object.hasOwn(changedPaths,x.path)?{...x,pin:changedPaths[x.path]}:x);
 ok("all129 inherited map rows only three pin changes",m.files.length===129&&M.files.length===131&&eq(M.files.slice(0,129),expectedRows));
 ok("two fixed original receipt paths added",eq(M.files.slice(129).map(x=>[x.path,x.pin]),[[recent.consumption.path,I.receipts.consumption.pin],[recent.completion.path,I.receipts.completion.pin]]));
 ok("all131 paths unique safe and mode644",new Set(M.files.map(x=>x.path)).size===131&&M.files.every(x=>x.mode===420&&x.operation==="ADD_NEW_CONTROL_ROOT_FILE"&&!x.path.startsWith("/")&&x.path.split("/").every(t=>t&&![".",".."].includes(t))));
 ok("no new root or absolute original changes",M.control_root===m.control_root&&M.context===m.context&&eq(M.absolute_readonly_reuse,m.absolute_readonly_reuse)&&M.existing646_control_files_modified===m.existing646_control_files_modified);
 ok("fresh tuple exact propagation",eq(P.fresh.adapter,N.Adapter.pin)&&eq(P.fresh.config,N.Config.pin)&&eq(P.fresh.guard,N.Guard.pin)&&eq(P.fresh.input_map,N.InputMap.pin)&&eq(P.fresh.files,M.files)&&eq(P.preflight.pin,N.Preflight.pin));
 ok("original resource and source execution contract literal",eq(P.execution,p.execution)&&eq(P.original,p.original)&&eq(P.original_artifact,p.original_artifact)&&eq(P.hydration_limits,p.hydration_limits)&&eq(P.local_verified_providers,p.local_verified_providers));
 ok("all source dependencies unchanged",P.source_git_blob===p.source_git_blob&&P.source_plan_git_blob===p.source_plan_git_blob&&eq(P.fresh.source_peer,p.fresh.source_peer)&&eq(P.fresh.source_target,p.fresh.source_target)&&eq(P.fresh.finalizer,p.fresh.finalizer));
 ok("Trace external to automatic queue",P.follow_on_queue.automatic_iteration===false&&P.follow_on_queue.items.length===1&&P.follow_on_queue.items[0].source===source&&P.follow_on_queue.items[0].status==="ACTUAL_ALL_FOUR_GATES_PASS_EXTERNAL_TO_THIS_PROVIDER_GRAPH");
 ok("exact five additional outcomes in plan",eq(P.additional_actual_entries,C.additional_actual_entries));
 function funcs(text){const m=[...text.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*$/gm)],r={};for(let i=0;i<m.length;i++){let end=i+1<m.length?m[i+1].index:text.indexOf("\nif __name__",m[i].index);r[m[i][1]]=text.slice(m[i].index,end<0?text.length:end).trimEnd();}return r;}
 const ab=funcs(B.Adapter.body),an=funcs(N.Adapter.body);
 for(const k of Object.keys(ab))if(k!=="authority")ok("entire unchanged adapter function "+k,an[k]===ab[k]);
 ok("adapter function inventory unchanged",eq(Object.keys(an),Object.keys(ab)));
 const cb=funcs(B.Controller.body),cn=funcs(N.Controller.body);
 for(const k of Object.keys(cb))if(!["checked_stage_rows","main"].includes(k))ok("entire unchanged hosted function "+k,cn[k]===cb[k]);
 for(const [name,edits]of Object.entries(I.edits)){
  let f=B[name].body,valid=true;
  for(const e of edits)for(const x of [...e.from_offsets].reverse()){if(f.slice(x,x+e.from.length)!==e.from)valid=false;f=f.slice(0,x)+e.to+f.slice(x+e.from.length);}
  ok("full exact indexed forward "+name,valid&&f===N[name].body);
  let r=N[name].body;valid=true;
  for(const e of [...edits].reverse())for(const x of [...e.to_offsets].reverse()){if(r.slice(x,x+e.to.length)!==e.to)valid=false;r=r.slice(0,x)+e.from+r.slice(x+e.to.length);}
  ok("full exact indexed inverse "+name,valid&&r===B[name].body);
 }
 ok("only seven authority literal edits",I.edits.Adapter.length===7&&I.edits.Preflight.length===2&&I.edits.Controller.length===3&&I.edits.Workflow.length===1);
 ok("all14 plus eight tests remain mandatory",P.preflight.test_count===8&&P.preflight.original_test_count===14&&eq(P.preflight.original_pin,p.preflight.original_pin)&&P.preflight.required_before_artifact_acquisition===true&&[...N.Preflight.body.matchAll(/^\s+def test_\d/gm)].length===8);
 ok("stage138 exact rows and no ACTIVATE",S.stage_files.length===138&&new Set(S.stage_files.map(x=>x.path)).size===138&&S.stage_files.every(x=>x.mode==="100644"&&!x.path.endsWith("/ACTIVATE.json"))&&eq(S.stage_files.slice(7),M.files.map(x=>({path:S.packet_path+"/files/"+x.path,pin:x.pin,mode:"100644"}))));
 ok("stage native target provider scope unchanged",eq(S.target,s.target)&&eq(S.provider_scope,s.provider_scope)&&eq(S.freeze_fields,s.freeze_fields)&&eq(S.activation_rule,s.activation_rule));
 ok("exact four changed static stage pins",eq(S.stage_files.slice(0,7),s.stage_files.slice(0,7).map((x,i)=>({ ...x,pin:({0:N.Controller.pin,1:N.HostedPlan.pin,2:N.Preflight.pin,6:N.Workflow.pin})[i]||x.pin}))));
 ok("disabled exact activation tuple",eq(A.controller,N.Controller.pin)&&eq(A.workflow,N.Workflow.pin)&&eq(A.plan,N.HostedPlan.pin)&&eq(S.activation_template,N.ActivationTemplate.pin)&&A.status==="DISABLED_NOT_ACTIVATED"&&A.independent_control_review===null&&A.stage_commit===null);
 ok("all authorization flags remain false",C.execution_authorized===false&&G.execution_authorized===false&&P.execution.authorized===false);
 const controllerPlan=JSON.parse(N.Controller.body.match(/^PLAN_PIN=(\{.*\})$/m)[1]),workflowController=JSON.parse(N.Workflow.body.match(/CONTROLLER_PIN=(\{[^\n]*\})/)[1]);
 ok("exact plan and workflow bootstrap identities",eq(controllerPlan,N.HostedPlan.pin)&&eq(workflowController,N.Controller.pin));
 ok("author performed no Python/native/provider/endpoint execution",Object.values(I.actions).every(x=>x===0));
 return {schema:"p196.actual1902-trace-receipt-delta-checks.v1",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,rows,actions:I.actions};
}