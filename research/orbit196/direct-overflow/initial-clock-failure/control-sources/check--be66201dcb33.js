return function(F,R,pin){
 const out=[],J=k=>JSON.parse(F[k]),canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)), ck=(n,v)=>out.push({name:n,pass:!!v});
 const blocks=s=>{let h=[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(h.map((m,i)=>[m[1],s.slice(m.index,i+1<h.length?h[i+1].index:s.length)]));};
 for(const[k,p]of Object.entries(R.inputs))ck("exact input "+k,eq(pin(F[k]),p));
 const A=blocks(F.adapter),O=blocks(F.basisAdapter),Q=blocks(F.repairAdapter),D=J("delta");
 ck("22 operational blocks",Object.keys(A).length===22&&Object.keys(O).length===22);
 for(const k of Object.keys(A).filter(k=>k!=="authority"))ck("literal operational block "+k,A[k]===O[k]);
 ck("only authority changed",D.unchanged_blocks.length===21&&eq(D.changed_blocks,["authority"]));
 const headerLines=F.adapter.slice(0,F.adapter.indexOf("class LocalError")).split("\n").filter(x=>!x.startsWith("PRECEDING6F47_SOURCE = ")&&!x.startsWith("FAILED6E_CONSUMPTION_PIN = ")&&!x.startsWith("FAILED6E_COMPLETION_PIN = ")).join("\n");
 ck("exact header delta",headerLines===F.basisAdapter.slice(0,F.basisAdapter.indexOf("class LocalError")));
 const s=A.authority.indexOf('    repaired_prior=C["preceding6f47"]'),e=A.authority.indexOf("    if ENTRY_READY_PIN"),third=A.authority.slice(s,e);
 ck("unique new outcome block",s>=0&&e>s&&A.authority.indexOf('    repaired_prior=C["preceding6f47"]',s+1)===-1);
 for(const t of ['"COMPLETE_ENTRY_RESULT_BOUND"','repaired_prior["source"]==PRECEDING6F47_SOURCE','repaired_prior["module"]==PRECEDING6E41_MODULE','isinstance(repaired_prior["run_id"],int)','isinstance(repaired_prior["job_id"],int)','F["post_basis_entries"][2]["pin"]','repaired_entry["source"]==repaired_done["source"]==PRECEDING6F47_SOURCE','repaired_entry["automatic_reentry_allowed"] is False','repaired_done["source_consumption"]==repaired_prior["consumption"]["pin"]','repaired_done["provider_executions"]==0','PRECEDING6F47_SOURCE in ids','repaired_done["actual_stages"]==repaired_done["started_stages"]==4','repaired_done["not_run_stages"]==[]'])ck("new receipt check "+t,third.includes(t));
 let a=A.authority.slice(0,s)+A.authority.slice(e);
 a=a.replace('                                      "6f47e9ca23a8d82a120f1a34b7ededd04edccbae",\n                                      "156b1b1eca8879964c9964a6e921490b6cd66a2a"]','                                      "6f47e9ca23a8d82a120f1a34b7ededd04edccbae"]')
 .replace('len(F["post_basis_entries"])==3','len(F["post_basis_entries"])==2')
 .replace('F["post_basis_entries"][1]["source"]==PRECEDING6E41_SOURCE and\n         F["post_basis_entries"][2]["source"]==PRECEDING6F47_SOURCE,','F["post_basis_entries"][1]["source"]==PRECEDING6E41_SOURCE,')
 .replace("Missing exact original646, failed6e41 and repaired6f47 consumption extensions","Missing exact original646 and measured6e41 consumption extensions")
 .replace("PINNED_GUARD1_TO9_AND_ROOT972_CLOCK_TWO_ALLOCATION","PINNED_GUARD1_TO9_AND_ROOT972_REPAIRED_SAVED_SEVEN_ALLOCATION");
 ck("whole authority inverse to9009",a===Q.authority);
 const tx=x=>D.hosted_changes.reduce((v,[a,b])=>v.split(a).join(b),x);
 ck("whole controller exact adaptation",F.controller===tx(F.basisController).replace(/^PLAN_PIN=.*$/m,"PLAN_PIN=None").replaceAll("ROOT_SELECTED_GUARD9_CLOCK_TWO_CLOCK_TWO","ROOT_SELECTED_GUARD9_CLOCK_TWO"));
 ck("whole workflow exact adaptation",F.workflow===tx(F.basisWorkflow).replace(/^          CONTROLLER_PIN=.*$/m,"          CONTROLLER_PIN=None").replaceAll("/BSavedSevenPathEighthObstructions.olean","/ActualPrefixFromTwo.olean"));
 let tests=tx(F.basisTests).replaceAll("ROOT_SELECTED_GUARD9_CLOCK_TWO_CLOCK_TWO","ROOT_SELECTED_GUARD9_CLOCK_TWO").replace("range(9)","range(55)").replaceAll("test_05_exact82_","test_05_exact84_").replace('len(MAP["files"]),82','len(MAP["files"]),84').replace("test_06_exact_dynamic_ready_three_pairs_nine_files","test_06_exact_dynamic_ready_twenty_six_pairs_fifty_five_files").replace("[4,8,4]","[2,4,2]").replace("[2,2,4]","[2,0,2]").replace('len(self.report["restored_accepted_objects"]) == 3','len(self.report["restored_accepted_objects"]) == 26');
 ck("whole eight tests exact adaptation",F.tests===tests&&[...tests.matchAll(/^    def test_/gm)].length===8);
 const C=J("config"),G=J("guard"),P=J("hostedPlan"),M=J("map"),SP=J("sourcePlan"),T=J("target"),B=J("ready"),BG=J("baselineGuard"),OC=J("oldConfig"),OM=J("oldMap"),dm=J("draft_map");
 for(const[k,x]of[["config",C],["guard",G],["plan",P],["map",M]])ck("unselected "+k,x.status==="UNSELECTED_CLOCK_TWO_CONTROL_REVIEW_PENDING");
 ck("all flags disabled",C.execution_authorized===false&&G.execution_authorized===false&&P.execution.authorized===false&&P.fresh.independent_adapter_peer===null);
 ck("no code freeze pins",F.controller.includes("PLAN_PIN=None")&&F.workflow.includes("CONTROLLER_PIN=None"));
 for(const[k,v]of[["adapter","adapter"],["config","config"],["guard","guard"],["input_map","map"],["finalizer","finalizer"],["source_peer","sourcePeerBinding"]])ck("fresh pin "+k,eq(P.fresh[k],pin(F[v])));
 ck("config exact pins",eq(C.adapter_pin,pin(F.adapter))&&eq(C.fresh_authority.pin,pin(F.guard)));
 ck("same source interface",eq(C.inputs,OC.inputs)&&T.source_git_sha1==="156b1b1eca8879964c9964a6e921490b6cd66a2a");
 ck("count26 finalizer reused",J("oldPacket").payloads.find(r=>r.role==="finalizer").pin.git_blob===pin(F.finalizer).git_blob&&F.finalizer.includes('len(self.report["restored_accepted_objects"]) == 26')&&F.finalizer.includes("return len(admitted) == 1"));
 ck("source graph26/27/42",SP.provider_count===26&&SP.pending_provider_count===0&&SP.node_count===27&&SP.project_import_edges===42);
 ck("literal import dictionary",eq(JSON.parse(F.adapter.match(/^PROVIDER_IMPORTS = (.*)$/m)[1]),Object.fromEntries(Object.entries(SP.providers).map(([k,v])=>[k,v.imports]))));
 ck("original copied basis unchanged",eq(C.provider_basis,OC.provider_basis)&&eq(C.provider_basis,G.provider_basis));
 const original=new Map(B.restored_accepted_objects.map(r=>[r.module,r]));
 for(const[m,p]of Object.entries(SP.providers)){
  const r=original.get(m);
  ck("literal26 pair "+m,eq(C.provider_basis.providers[m],Object.fromEntries(["source","object"].map(k=>[k,Object.fromEntries(["bytes","sha256","git_blob"].map(f=>[f,p[k][f]]))]))));
  ck("original READY pair "+m,r&&r.source_git_blob===p.source.git_blob&&r.source_identity.bytes===p.source.bytes&&r.source_identity.sha256===p.source.sha256&&r.object_git_blob===p.object.git_blob&&r.bytes===p.object.bytes&&r.sha256===p.object.sha256&&r.provider_compilation_or_replay===false);
  ck("copy routes/modes "+m,r&&r.source_path==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/646137/work/source/"+m.replaceAll(".","/")+".lean"&&r.object_path==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/646137/work/objects/"+m.replaceAll(".","/")+".olean"&&r.permissions===292&&r.source_identity.permissions===292);
 }
 ck("55 files and1497 runtime",Object.keys(SP.providers).length===26&&2*26+3===P.fresh.fresh_context_files&&B.runtime_records.length===1497&&eq(C.provider_basis.ready,pin(F.ready)));
 ck("query2/0/4/2",eq([T.source_queries.length,0,T.imported_axiom_queries.length,T.audit_queries.length],[2,0,4,2])&&eq(P.execution.query_events,[2,0,4,2]));
 for(const[k,v]of[["source","source"],["imported_axiom","imported"],["audit","full"]]){
  ck("target exact file "+k,T[k+"_git_sha1"]===pin(F[v]).git_blob&&eq(T[k+"_pin"],[pin(F[v]).bytes,pin(F[v]).sha256])&&eq(C.inputs[k].pin,pin(F[v])));
  ck("target commands "+k,eq(F[v].split("\n").filter(x=>x.startsWith("#")),T[k+"_commands"]));
 }
 ck("existing math peer only",J("sourcePeerBinding").original_peer.git_blob===R.original_math_peer&&J("sourcePeerBinding").failures===0&&eq(J("sourcePeerBinding").source,pin(F.source))&&eq(J("sourcePeerBinding").plan,pin(F.sourcePlan)));
 const map=new Map(M.files.map(r=>[r.path,r]));
 ck("84 distinct map rows",M.files.length===84&&map.size===84&&eq(M.files,P.fresh.files));
 for(const r of M.files)ck("safe metadata "+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(x=>["",".",".."].includes(x))&&r.mode===420&&r.operation==="ADD_NEW_CONTROL_ROOT_FILE"&&/^[0-9a-f]{40}$/.test(r.pin.git_blob)&&/^[0-9a-f]{64}$/.test(r.pin.sha256)&&Number.isInteger(r.pin.bytes)&&r.pin.bytes>0);
 const changed=["controls/local_clock_two.py","CONFIG.local.json","inputs/authority_rebind/CLOCK_TWO_AUTHORITY.json"];
 for(const r of OM.files)ck("old80 metadata retained "+r.path,changed.includes(r.path)||eq(r,map.get(r.path)));
 ck("four measured receipt additions",eq(M.files.filter(r=>!OM.files.some(o=>o.path===r.path)).map(r=>r.path),["inputs/authority_rebind/PREVIOUS_6E41_SOURCE_CONSUMPTION.json","inputs/authority_rebind/PREVIOUS_6E41_COMPLETION.json","inputs/authority_rebind/PREVIOUS_6F47_SOURCE_CONSUMPTION.json","inputs/authority_rebind/PREVIOUS_6F47_COMPLETION.json"]));
 ck("pending rows closed",eq(G.pending_post_basis_sources,[])&&eq(M.pending_metadata_rows,[])&&eq(P.fresh.pending_files,[]));
 ck("original absolute routes literal",eq(M.absolute_readonly_reuse,OM.absolute_readonly_reuse));
 for(const[k,d]of Object.entries(C.inputs))ck("target descriptor "+k,eq(map.get(d.path)?.pin,d.pin));
 for(const[k,d]of Object.entries(G.inputs))ck("authority descriptor "+k,eq(map.get(d.path)?.pin,d.pin));
 ck("Guard1to9 literal",eq(G.guards,BG.guards)&&G.guards.length===9);
 for(const g of G.guards)for(const d of[g.authority,g.selection,...g.consumed_receipts])ck("guard descriptor "+g.label+":"+d.path,eq(map.get(d.path)?.pin,d.pin));
 ck("bounded858 union",BG.consumed_source_ids.every(x=>G.consumed_source_ids.includes(x))&&G.consumed_count===858&&G.consumed_source_ids.length===858&&new Set(G.consumed_source_ids).size===858&&eq(G.consumed_source_ids.filter(x=>!BG.consumed_source_ids.includes(x)),["6f47e9ca23a8d82a120f1a34b7ededd04edccbae"]));
 ck("44 reservations literal",G.reserved_source_ids.length===44&&eq(G.reserved_source_ids,BG.reserved_source_ids));
 ck("new source absent from guards",!G.consumed_source_ids.includes(T.source_git_sha1)&&!G.reserved_source_ids.includes(T.source_git_sha1));
 ck("ownership extended only clock2",eq(G.root_reserved_sources,[...BG.root_reserved_sources,T.source_git_sha1]));
 ck("bounded external scope",G.external_scope_observation.merged_into_this_guard===false&&G.canonical_registry_writes===0&&G.provider_executions===0&&G.automatic_reentry_allowed===false);
 for(const[tag,sid,accepted,count,i]of[["646","646137d668645465989a23a11863737669216e09",true,4,0],["6e41","6e41de9087d5230af6a14d3e708322ef6a578664",false,1,1],["6f47","6f47e9ca23a8d82a120f1a34b7ededd04edccbae",true,4,2]]){
  const E=J("entry"+tag),X=J("done"+tag),d=G.post_basis_entries[i];
  ck("original consumed "+tag,E.source===sid&&E.status==="ENTERED_RESULT_NOT_YET_KNOWN"&&E.automatic_reentry_allowed===false&&d.source===sid&&eq(d.pin,pin(F["entry"+tag]))&&eq(map.get(d.path)?.pin,d.pin)&&G.consumed_source_ids.includes(sid));
  ck("original completion "+tag,X.source===sid&&X.module===E.module&&X.accepted===accepted&&X.actual_stages===count&&X.started_stages===count&&X.provider_executions===0&&eq(X.source_consumption,pin(F["entry"+tag])));
 }
 for(const[tag,obj]of[["6e41",C.preceding6e41],["6f47",C.preceding6f47]])for(const[k,kind]of[["consumption","entry"],["completion","done"]])ck("outcome map exact "+tag+":"+k,eq(obj[k].pin,pin(F[kind+tag]))&&eq(map.get(obj[k].path)?.pin,obj[k].pin));
 ck("three exact outcome states",G.post_basis_entries.length===3&&J("done6e41").not_run_stages.length===3&&eq(J("done6f47").not_run_stages,[])&&eq(J("done646").not_run_stages,[]));
 ck("6f47 measured run join",C.preceding6f47.run_id===52987152792&&C.preceding6f47.job_id===164060378324&&eq(C.preceding6f47,P.repaired_predecessor6f47)&&eq(C.preceding6f47.consumption.pin,pin(F.entry6f47))&&eq(C.preceding6f47.completion.pin,pin(F.done6f47))&&eq(J("outcome6f47").actual_completion,J("done6f47")));
 ck("sole original archive",P.original_artifact.artifact_id===18327017150&&P.original_artifact.bytes===479588397&&P.original_artifact.sha256==="8fd86d34f97134ba32adb274c89b2f1c8b89a1ed80348148ed243ab7fd906edb"&&P.original_scope.unique_bound_paths===2115&&P.original_scope.unique_bound_bytes===1588361849);
 ck("original export subset",F.controller.includes("exec(compile(ast.Module(body=nodes,type_ignores=[])")&&!F.controller.includes('G["main"]('));
 ck("14+8 before archive",P.preflight.test_count===8&&P.preflight.original_test_count===14&&P.preflight.required_before_artifact_acquisition===true&&F.controller.indexOf('G["one_process"]("pure_original_preflight"')<F.controller.indexOf('G["one_process"]("pure_clock_two_preflight"')&&F.controller.indexOf('G["one_process"]("pure_clock_two_preflight"')<F.controller.indexOf('H["original_artifact"]('));
 ck("copy preparation before one source entry",F.controller.indexOf('G["one_process"]("clock_two_prepare"')<F.controller.indexOf('G["one_process"]("native_entry"')&&A.run.indexOf("consume_once(")<A.run.indexOf("try:obj.execute()")&&A.run.includes("fcntl.LOCK_EX|fcntl.LOCK_NB"));
 ck("final PASS binds new four pins",["adapter","config","guard","input_map"].every(k=>F.controller.includes('control_review["'+k+'"]==F["'+k+'"]')));
 ck("native limits and stages unchanged",eq(P.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(P.execution.limits,C.limits)&&P.execution.runner_budget_seconds===750&&P.execution.envelope_run_timeout_seconds===900&&P.execution.finalization_reserve_seconds===30&&P.execution.limits.wall_seconds===600);
 ck("once workflow and always evidence",F.workflow.includes("if: github.run_attempt == 1")&&F.workflow.includes('assert os.environ["GITHUB_RUN_NUMBER"]=="1"')&&F.workflow.includes("if: always()")&&!F.workflow.includes("workflow_dispatch"));
 ck("qualified direct group cleanup",P.cleanup_qualification.includes("directly launched adapter process group")&&P.cleanup_qualification.includes("Adapter SIGKILL cannot establish descendant termination"));
 const failures=out.filter(x=>!x.pass);
 return{schema:"p196-clock2-control-peer-result-v1",status:failures.length?"CHECK_FAILURE":"PASS_UNSELECTED_CONTROL_API_WITH_MEASURED_RECEIPTS",checks:out.length,failed:failures.length,failures,checks_detail:out,Python_executed:false,native_calls:0,provider_replays:0,artifact_or_log_acquisitions:0,ref_actions:0};
};