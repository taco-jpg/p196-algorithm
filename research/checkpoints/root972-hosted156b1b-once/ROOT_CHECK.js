return function(F,R,pin){
 const out=[],canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ck=(name,ok)=>out.push({name,pass:!!ok}),J=k=>JSON.parse(F[k]);
 function rp(x,a,b){if(!x||typeof x!=="object")return x;if(x.git_blob===a.git_blob&&x.bytes===a.bytes&&x.sha256===a.sha256&&Object.keys(x).length===3)return b;return Array.isArray(x)?x.map(v=>rp(v,a,b)):Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rp(v,a,b)]));}
 for(const[k,p]of Object.entries(R.inputs))ck("input "+k,eq(pin(F[k]),p));
 const oldG=J("old_guard"),oldC=J("old_config"),oldM=J("old_map"),oldP=J("old_plan");
 const G=J("guard"),C=J("config"),M=J("map"),P=J("plan"),peer=J("peer");
 let g=JSON.parse(F.guard);g.status=oldG.status;g.execution_authorized=false;ck("guard only selected status and execution flag",eq(g,oldG));
 let c=rp(J("config"),pin(F.guard),pin(F.old_guard));c.status=oldC.status;c.execution_authorized=false;ck("config only status flag guard pin",eq(c,oldC));
 let m=rp(rp(J("map"),pin(F.guard),pin(F.old_guard)),pin(F.config),pin(F.old_config));m.status=oldM.status;ck("map only status and two pins",eq(m,oldM));
 let p=J("plan");for(const[k,o]of [["guard","old_guard"],["config","old_config"],["map","old_map"]])p=rp(p,pin(F[k]),pin(F[o]));
 p.status=oldP.status;p.fresh.status=oldP.fresh.status;p.execution.authorized=false;ck("plan only statuses execution and dependent pins",eq(p,oldP));
 ck("controller literal except PLAN_PIN",F.controller.replace("PLAN_PIN="+JSON.stringify(pin(F.plan)),"PLAN_PIN=None")===F.old_controller);
 ck("workflow literal except CONTROLLER_PIN",F.workflow.replace("CONTROLLER_PIN="+JSON.stringify(pin(F.controller)),"CONTROLLER_PIN=None")===F.old_workflow);
 ck("peer453 zero failures",peer.checks===453&&peer.failed===0&&peer.status==="PASS_UNSELECTED_CLOCK_TWO_CONTROL_API_REVIEW");
 for(const [k,pn]of [["adapter","adapter"],["old_config","config"],["old_guard","guard"],["old_map","input_map"],["old_controller","controller"],["old_workflow","workflow"],["tests","tests"]])ck("peer exact "+k,eq(pin(F[k]),peer[pn]));
 ck("peer carried into final plan",eq(P.fresh.independent_adapter_peer,pin(F.peer)));
 ck("target exact",P.source_git_blob==="156b1b1eca8879964c9964a6e921490b6cd66a2a"&&P.source_plan_git_blob==="82b5cc13c318849832e5cafa2d52804b9381a965");
 ck("three exact selected statuses",G.status==="ROOT_FROZEN_ONE_NATIVE_ENTRY"&&C.status==="ROOT_FROZEN_CLOCK_TWO_SINGLETON"&&P.status==="ROOT_FROZEN_HOSTED156B1B_CLOCK_TWO");
 ck("execution flags",G.execution_authorized&&C.execution_authorized&&P.execution.authorized&&!P.execution.automatic_retry&&!P.execution.automatic_target_iteration);
 ck("source absent from consumed",G.consumed_count===858&&!G.consumed_source_ids.includes(P.source_git_blob));
 ck("no reentry",G.automatic_reentry_allowed===false&&G.provider_executions===0&&G.canonical_registry_writes===0);
 ck("26 providers55files",P.fresh.effective_provider_count===26&&P.fresh.fresh_context_files===55);
 ck("four stages events",eq(P.execution.query_events,[2,0,4,2])&&eq(P.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 ck("complete preflight required",P.preflight.test_count===8&&P.preflight.original_test_count===14&&P.preflight.required_before_artifact_acquisition===true&&eq(P.preflight.pin,pin(F.tests)));
 ck("metadata84complete",P.fresh.files.length===84&&M.files.length===84&&P.fresh.pending_files.length===0&&M.pending_metadata_rows.length===0);
 ck("84unique paths",new Set(M.files.map(x=>x.path)).size===84);
 for(const row of M.files){const r=P.fresh.files.find(x=>x.path===row.path);ck("bound path "+row.path,eq(r,row)&&row.mode===420&&row.operation==="ADD_NEW_CONTROL_ROOT_FILE"&&!row.path.startsWith("/")&&!row.path.split("/").includes(".."));}
 for(const[k,s]of [["adapter","adapter"],["config","config"],["guard","guard"],["map","input_map"]])ck("fresh identity "+k,eq(P.fresh[s],pin(F[k])));
 ck("current consumed source retained",G.consumed_source_ids.includes("6f47e9ca23a8d82a120f1a34b7ededd04edccbae"));
 return{schema:"P196_ROOT972_CLOCK2_FINAL_FREEZE_CHECK_V1",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out};
};