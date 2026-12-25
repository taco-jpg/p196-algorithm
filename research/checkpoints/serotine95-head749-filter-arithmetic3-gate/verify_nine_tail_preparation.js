function verifyNineTailPreparation(input,U,G){
 const {cfg,records:r,metadata:m,controls:c,functions:f,localReview}=input;
 const checks=[],ck=(id,ok)=>{checks.push({id,status:ok?"PASS":"FAIL"});if(!ok)throw Error(id);};
 const order=x=>Array.isArray(x)?x.map(order):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,order(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(order(a))===JSON.stringify(order(b));
 const canonical=x=>JSON.stringify(order(x)).replace(/[\u0080-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 const sha=t=>U.sha256(U.utf8encode(t));
 function apply(t,ps,inv){for(const p of inv?[...ps].reverse():ps){const a=inv?p.after:p.before,b=inv?p.before:p.after,bytes=U.utf8encode(t),n=U.utf8encode(a).length;ck(p.id+":"+(inv?"inverse":"forward"),U.utf8decode(bytes.slice(p.offset,p.offset+n))===a);t=U.utf8decode(bytes.slice(0,p.offset))+b+U.utf8decode(bytes.slice(p.offset+n));}return t;}
 for(const kind of ["controller","workflow"]){ck(kind+"_forward",apply(r["baseline_"+kind].content,c[kind+"Patches"],false)===c[kind]);ck(kind+"_inverse",apply(c[kind],c[kind+"Patches"],true)===r["baseline_"+kind].content);}
 ck("23_controller_5_workflow_edits",c.controllerPatches.length===23&&c.workflowPatches.length===5);
 ck("exact_2_5_6_7_scope",eq([m.scope.new_module_count,m.scope.new_endpoint_count,m.scope.new_native_stages,m.scope.old_module_count],[2,5,6,7]));
 ck("unfrozen_null_bindings",m.scope.status==="UNFROZEN"&&m.scope.source_commit===null&&m.scope.activation_base===null&&m.scope.root_control_review===null&&m.scope.independent_control_review===null);
 ck("isolated_branch",m.scope.activation_branch===cfg.activation_branch&&c.controller.includes('BRANCH="'+cfg.activation_branch+'"')&&c.workflow.includes("branches: ["+cfg.activation_branch+"]"));
 ck("descriptor_hash",sha(canonical(m.targets))===m.descriptor&&c.controller.includes('TARGET_DESCRIPTOR_SHA="'+m.descriptor+'"'));
 ck("old_context_unchanged",eq(m.project.old_modules,r.baseline_closure.data.old_modules)&&m.project.old_module_count===7);
 ck("unused_context_explicit",m.project.retained_unused_context_modules.length===6);
 ck("zero_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>m.scope[k]===0)&&m.scope.canonical_verifier_invoked===false);
 const seen=new Set();for(const n of [...m.project.old_modules,...m.project.new_modules]){const deps=n.imports.filter(x=>x.startsWith("P196."));ck("edges:"+n.module,eq(deps,m.project.project_edges[n.module]));ck("topology:"+n.module,deps.every(x=>seen.has(x)));seen.add(n.module);}
 ck("project_order",eq([...seen],m.project.project_order)&&seen.size===9);
 ck("new_imports",eq(m.targets.map(t=>t.imports),[["P196.Foundations.LychrelDigitSums"],["Std"]]));
 ck("changed_callables",eq(f.functions.filter(x=>!x.unchanged).map(x=>x.name),["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 for(const x of f.functions)if(x.unchanged)ck("unchanged:"+x.name,true);
 for(const n of ["native_limits","child_limits","restore_original_imports","prepare","NativeGate.direct_dependencies","NativeGate.stage","NativeGate.require_integrity","provider_module","observed_axioms"])ck("protected:"+n,f.functions.find(x=>x.name===n)?.unchanged===true);
 ck("exact_std_hash",c.controller.includes('item["sha256"]=="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"'));
 ck("strict_flags_caps",c.controller.includes('CAP=8*1024**3\nBUDGET=1200')&&c.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&c.workflow.includes("ulimit -v 8388608")&&c.workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
 ck("accurate_final_receipt",c.controller.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6,')&&c.controller.includes('"endpoint_count":5,"explicit_imported_types":5')&&c.controller.includes('"old_source_object_files_unchanged":14'));
 ck("accurate_collection",c.controller.includes("for index in range(1,3):"));

 const ins=[[r.obstruction_source,r.obstruction_audit,r.obstruction_review],[r.local_source,r.local_audit,localReview]];
 for(let i=0;i<2;i++){const t=m.targets[i],[source,audit,review]=ins[i],d=review.data,pub={},expanded={};
 ck("review_status:"+i,d.schema==="p196-independent-source-api-review-v1"&&d.status==="SOURCE_API_PASS_NATIVE_PENDING"&&d.native_acceptance===false&&d.checks_failed===0&&d.blockers.length===0);
 ck("review_origin:"+i,d.reviewed_commit===t.source_origin_commit&&d.module===t.module&&eq(d.endpoints,t.endpoints));
 for(const[role,body]of[["source",source],["audit",audit]]){const e=d[role],b=U.utf8encode(body.content);ck(role+"_bytes:"+i,b.length===t[role+"_bytes"]&&U.sha256(b)===t[role+"_sha256"]&&G(b,U)===t[role+"_git_blob"]);ck(role+"_review_pin:"+i,e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&e.bytes===t[role+"_bytes"]&&e.sha256===t[role+"_sha256"]&&e.git_blob_sha1===t[role+"_git_blob"]);}
 ck("source_commands:"+i,eq([...source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands));
 ck("audit_commands:"+i,eq([...audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 for(const x of source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=x.index+x[0].length;pub[t.module+"."+x[1]]=source.content.slice(start,source.content.indexOf(":=",start)).trim();}
 const es=[...audit.content.matchAll(/^example\b/gm)];ck("audit_count:"+i,es.length===t.endpoints.length&&t.explicit_imported_types===es.length);
 es.forEach((x,j)=>{const st=x.index+x[0].length;expanded[t.endpoints[j]]=audit.content.slice(st,audit.content.indexOf(":=",st)).trim();});
 ck("actual_full_types:"+i,eq(pub,expanded));ck("review_full_types:"+i,eq(pub,d.full_public_types)&&eq(expanded,d.full_expanded_types)&&d.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const[k,v]of Object.entries(pub))ck("full_inventory:"+k,m.typeInventory.types[k]===v);
 ck("source_imports:"+i,eq([...source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));
 ck("audit_import:"+i,eq([...audit.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
 }
 ck("five_types",Object.keys(m.typeInventory.types).length===5);
 ck("exact_normalization_hash_guard",c.controller.includes('assert target["source_sha256"]=="c8b246af37ed8956f143c5e1c5badb8bb5c6932a29633f80ea0ebee506102d21"'));
 ck("exact_normalization_namespace_guard",c.controller.includes('assert target["module"]=="P196.Actual196NongrowthAdjacency.NineTailFirstHighExtensionObstruction"'));
 const guard=(i,t)=>i===0?t.module===m.targets[0].module&&t.source_sha256===m.targets[0].source_sha256&&eq(t.source_axiom_commands,m.targets[0].source_axiom_commands)&&eq(t.audit_axiom_commands,m.targets[0].endpoints)&&eq(t.source_axiom_commands.map(n=>t.module+"."+n),t.normalized_source_axiom_commands)&&eq(t.normalized_source_axiom_commands,t.endpoints):i===1&&eq(t.source_axiom_commands,t.normalized_source_axiom_commands)&&eq(t.source_axiom_commands,t.audit_axiom_commands)&&eq(t.source_axiom_commands,t.endpoints);
 const fixtures=[{name:"actual_short_commands",expected:true,observed:guard(0,m.targets[0])},{name:"actual_fqn_commands",expected:true,observed:guard(1,m.targets[1])}];
 for(const[name,mutate]of[["wrong_namespace",t=>t.module+="X"],["wrong_source_hash",t=>t.source_sha256="0".repeat(64)],["wrong_short_name",t=>t.source_axiom_commands[0]="unknown"],["fqn_in_short_slot",t=>t.source_axiom_commands=[...t.endpoints]],["missing_command",t=>t.source_axiom_commands.pop()],["extra_command",t=>t.source_axiom_commands.push("unknown")],["wrong_audit",t=>t.audit_axiom_commands[0]+="X"],["wrong_normalized",t=>t.normalized_source_axiom_commands[0]+="X"]]){
 const t=JSON.parse(JSON.stringify(m.targets[0]));mutate(t);fixtures.push({name,expected:false,observed:guard(0,t)});
 }
 for(const x of fixtures){x.status=x.expected===x.observed?"PASS":"FAIL";if(x.status!=="PASS")throw Error(x.name);}
 ck("baseline_regex_accepts_same_line_colon",c.controller.includes('re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)\\b",body)'));
 ck("local_nonclosure_same_line_marker",r.local_source.content.includes("theorem local_nine_tail_nonclosure :\n"));
 ck("complete_leading_colon_type_retained",m.typeInventory.types["P196.Actual196NongrowthAdjacency.NineTailLocalClosureObstruction.local_nine_tail_nonclosure"].startsWith(":\n"));
 ck("shallow_checkout_two_commits",c.workflow.includes("fetch-depth: 2")&&!c.workflow.includes("fetch-depth: 0"));
 ck("missing_supplier_commits_fetched_exactly",c.controller.includes('["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit]'));
 ck("base_ancestry_check_unchanged",c.controller.includes('assert git("merge-base","--is-ancestor",base,"HEAD")==b""'));
 return{schema:"p196-nine-tail-native2-static-preparation-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,command_contract_fixtures:fixtures,fixture_count:fixtures.length,fixture_execution:"JavaScript model of exact fixed-source command assertions; no Python or Lean execution.",protected_function_count:f.functions.filter(x=>x.unchanged).length,original_body_requests:0,original_log_requests:0,original_intake_validator_invocations:0,native_proof_commands:0,python_execution:false,activation:false,root_ref_mutations:0};
}

