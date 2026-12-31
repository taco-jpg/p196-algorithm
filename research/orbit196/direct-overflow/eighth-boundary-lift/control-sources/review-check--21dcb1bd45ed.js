return function(input,H){
 const rows=input.sources,B=Object.fromEntries(rows.map(r=>[r.key,r])),txt=k=>B[k].body,J=k=>JSON.parse(txt(k)),p=k=>B[k].pin;
 const out=[],canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ck=(n,b)=>out.push({name:n,pass:!!b});
 const blocks=s=>{const a=[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 for(const r of rows)ck("whole input "+r.key,eq(H.pin(r.body),r.pin));
 const D=J("ExactDelta"),roles={adapter:["donorAdapter","Adapter"],controller:["donorController","Controller"],workflow:["donorWorkflow","Workflow"],tests:["donorPreflight","Preflight"]};
 for(const d of D.code){const [o,n]=roles[d.role];let s=txt(o);for(const e of d.edits){ck(d.role+" forward count "+e.label,s.split(e.old).length-1===e.count);s=s.split(e.old).join(e.replacement);}ck(d.role+" forward exact",s===txt(n));for(const e of d.edits.slice().reverse()){ck(d.role+" inverse count "+e.label,s.split(e.replacement).length-1===e.count);s=s.split(e.replacement).join(e.old);}ck(d.role+" inverse exact",s===txt(o));}
 const A=blocks(txt("Adapter")),O=blocks(txt("donorAdapter"));ck("only3 adapter blocks change",eq(Object.keys(A).filter(k=>A[k]!==O[k]).sort(),["authority","configuration","three_provider_inputs"]));
 for(const k of Object.keys(A).filter(k=>!["authority","configuration","three_provider_inputs"].includes(k)))ck("unchanged full operational block "+k,A[k]===O[k]);
 const G=J("Guard"),C=J("Config"),P=J("HostedPlan"),M=J("InputMap"),S=J("plan"),T=J("TargetSpec"),done=J("actual6f47Completion"),entry=J("actual6f47Consumption"),ready=J("originalReady125");
 ck("only target",P.source_git_blob==="24c2d96d2f94ab7010a120ce8f84b99c00ba695d"&&P.module==="P196.Direct196Overflow.EighthBoundaryLift");
 ck("source not previously consumed",!G.consumed_source_ids.includes(P.source_git_blob)&&G.consumed_source_ids.length===858&&new Set(G.consumed_source_ids).size===858);
 ck("three predecessor consumptions",G.post_basis_entries.length===3&&G.consumed_source_ids.includes(done.source)&&done.source===entry.source&&done.accepted===true&&done.actual_stages===4&&done.started_stages===4&&eq(done.source_consumption,p("actual6f47Consumption")));
 ck("prior source retained separately",entry.source!==P.source_git_blob);
 ck("full source peer",J("sourcePeer").checks===undefined||J("sourcePeer").checks>0);
 ck("unchanged source tuple",eq(p("source"),S.targets[0].source)&&eq(p("full"),S.targets[0].audit)&&eq(p("imported"),S.targets[0].imported_audit));
 ck("minimal graph",S.provider_count===3&&S.pending_provider_count===0&&S.target_count===1&&S.node_count===4&&S.project_import_edges===3);
 for(const [mod,v]of Object.entries(S.providers)){const r=ready.restored_accepted_objects.find(x=>x.module===mod);ck("original provider "+mod,r&&r.source_git_blob===v.source.git_blob&&r.object_git_blob===v.object.git_blob&&r.provider_compilation_or_replay===false);}
 ck("target declaration interface",T.public_theorem_declarations===2&&T.predicate_declarations===5&&T.literal_declarations===7);
 ck("query events",[T.source_queries.length,T.imported_axiom_queries.length,T.audit_queries.length].join(",")==="7,14,7");
 ck("no changed raw public queries",txt("source").split("\n").filter(x=>x.startsWith("#")).length===7&&txt("imported").split("\n").filter(x=>x.startsWith("#")).length===14&&txt("full").split("\n").filter(x=>x.startsWith("#")).length===7);
 ck("full seven examples",(txt("full").match(/^example\b/gm)||[]).length===7);
 ck("all original runtime records",ready.runtime_records.length===1497&&P.fresh.fresh_context_files===9&&P.fresh.effective_provider_count===3);
 ck("86 complete rows",M.files.length===86&&P.fresh.files.length===86&&new Set(M.files.map(x=>x.path)).size===86);
 for(const r of M.files)ck("exact stage row "+r.path,eq(P.fresh.files.find(x=>x.path===r.path),r)&&r.mode===420&&r.operation==="ADD_NEW_CONTROL_ROOT_FILE");
 ck("original limits",eq(P.execution.limits,J("donorSelected_hosted_plan").execution.limits)&&P.execution.runner_budget_seconds===750&&P.execution.finalization_reserve_seconds===30);
 ck("four unchanged gate order",eq(P.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(P.execution.query_events,[7,0,14,7]));
 ck("mandatory actual preflight",P.preflight.required_before_artifact_acquisition===true&&P.preflight.test_count===8&&P.preflight.original_test_count===14&&eq(P.preflight.original_pin,p("originalTests")));
 const main=blocks(txt("Controller")).main;for(const s of ['control_review["adapter"]==F["adapter"]','control_review["config"]==F["config"]','control_review["guard"]==F["guard"]','control_review["input_map"]==F["input_map"]','G["check_activation_identity"]','--ready-sha256'])ck("retained controller binding "+s,main.includes(s));
 ck("original archive exact",eq(P.original_artifact,J("donorSelected_hosted_plan").original_artifact));
 ck("original finalizer and runner",eq(P.fresh.finalizer,p("finalizer"))&&eq(C.original_runner,J("donorSelected_config").original_runner));
 ck("new8 test methods",(txt("Preflight").match(/^    def test_/gm)||[]).length===8);
 ck("source no forbidden proof shortcut",!/^\s*(axiom |sorry\b|admit\b)/m.test(txt("source"))&&!txt("source").includes("native_decide"));
 return{schema:"P196_ROOT972_GENERIC24_DISTINCT_CONTROL_CHECK_V1",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out};
};