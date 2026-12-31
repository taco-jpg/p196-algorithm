function currentFiveAuthor(I,U){
 const checks=[];const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const parsed={};for(const[name,b]of Object.entries(I.boxes)){check("complete input "+name,U.git(b.raw)===b.pin.blob&&U.bytes(b.raw)===b.pin.bytes&&U.sha256(b.raw)===b.pin.sha256);if(b.pin.path?.endsWith(".json"))parsed[name]=JSON.parse(b.raw);}
 const M=parsed.manifest,P=parsed.plan,C=parsed.context,R=parsed.routes,B=parsed.bindings,S=parsed.source_plan,D=parsed.dispatch,Q=parsed.registry,H=parsed.sourceH,O=parsed.original165;
 const oldM=parsed.parentManifest,oldP=parsed.parentPlan,oldC=parsed.parentContext,oldS=parsed.parentSourcePlan;
 const targets=M.targets,order=targets.map(t=>t.module),nodes=new Map(C.nodes.map(n=>[n.module,n]));
 const eq=(a,b)=>U.eq(a,b);
 check("exact fixed five scope",eq(M.scope,{target_modules:5,theorem_endpoints:10,full_explicit_inputs:54,import_only_originals:165}));
 check("all selected orders",eq(order,P.target_order)&&eq(order,S.target_order)&&eq(order,D.selected_order)&&eq(order,C.target_order));
 check("registry complete targets",eq(Q.targets,targets)&&eq(Q.scope,M.scope));
 check("plan complete targets",eq(P.targets,targets));
 check("full170 preservation graph",C.nodes.length===170&&C.project_edges.length===266&&C.standard_import_edges.length===41);
 check("exact165 original order",eq(P.accepted_order,O.selected_original_order)&&eq(P.original_order,O.selected_original_order)&&P.accepted_members.length===165);
 check("literal156 old nodes",eq(C.nodes.slice(0,156),O.historical_original156_nodes)&&eq(C.nodes.slice(0,156),oldC.nodes.slice(0,156)));
 check("original complete old156 route records",eq(O.historical_original156_members,oldP.accepted_members));
 check("new nine actual acceptance records",eq(C.nodes.slice(156,165).map(n=>n.original_record),O.accepted_members)&&O.accepted_members.length===9);
 check("exact literal restoration rows",eq(P.accepted_members,R.rows)&&eq(R.rows.map(x=>x.module),O.selected_original_order));
 check("one actual current archive",eq(R.archives,[O.archive])&&eq(P.original_archives,R.archives)&&eq(B.archive,O.archive));
 check("archive exact original attempt",O.archive.source_commit==="ce13be9ef5f2114fd8b853e047a9864ee7265405"&&O.archive.evidence_commit==="73e82b1e9f3b61c4e9f3009e45eed7a5d97dbd55"&&O.archive.run_id==="52872299905"&&O.archive.attempt==="1");
 check("archive count and SHA",O.archive.parts.length===11&&O.archive.bytes===44911584&&O.archive.sha256==="5e2bb46b0897b1d1bdad23384b011918ffd277300df295802be2573817561384");
 check("original record trace counts",R.historical_trace_null===145&&R.historical_trace_absent===20&&R.source_node_trace_null===36&&R.source_node_trace_absent===129&&R.historical_object_git_absent.length===4);
 check("no accepted source selection",order.every(m=>!O.selected_original_order.includes(m)));
 check("nine current admissions all restore-only",D.completed_acceptances.length===9&&D.completed_acceptances.every(x=>x.restore_only&&!order.includes(x.module)));
 check("two consumed failures and three skips",D.consumed_failures.length===2&&D.retained_unentered.length===3&&D.new_native_sources.length===0);
 check("original current statuses",I.scheduler.accepted_modules.length===9&&I.scheduler.failed_modules.length===2&&I.scheduler.skipped_modules.length===3&&I.scheduler.accepted_endpoint_count===22&&I.scheduler.accepted_full_explicit_inputs===125);
 check("dispatch original identities",eq(D.prior_original_run.scheduler,I.schedulerPin)&&D.prior_original_run.run_id==="52872299905"&&D.prior_original_run.source_commit===O.source_run.source_commit&&D.prior_original_run.evidence_commit===O.source_run.evidence_commit);
 const selected=new Map(targets.map(t=>[t.module,t]));
 for(const t of targets){const n=nodes.get(t.module),s=S.selected_targets.find(x=>x.module===t.module),prev=oldM.targets.find(x=>x.module===t.module),os=oldS.selected_targets.find(x=>x.module===t.module);
   check(t.module+" current source/audit/import owner",n&&s&&["module","source","audit","imports"].every(k=>eq(t[k],n[k])&&eq(t[k],s[k])));
   check(t.module+" complete selected source identity",U.git(n.complete_source_raw)===t.source.blob&&U.bytes(n.complete_source_raw)===t.source.bytes&&U.sha256(n.complete_source_raw)===t.source.sha256);
   check(t.module+" complete audit identity",U.git(n.complete_audit_raw)===t.audit.blob&&U.bytes(n.complete_audit_raw)===t.audit.bytes&&U.sha256(n.complete_audit_raw)===t.audit.sha256&&s.complete_audit_raw===n.complete_audit_raw);
   check(t.module+" no native object",!n.object&&!s.object);
   check(t.module+" literal public endpoints",eq(s.endpoints,os.endpoints)&&eq(t.endpoints,prev.endpoints)&&t.full_explicit_inputs===prev.full_explicit_inputs);
   check(t.module+" audit and direct imports unchanged",eq(t.audit,prev.audit)&&eq(t.imports,prev.imports));
   check(t.module+" exact full arguments",t.full_explicit_inputs===s.endpoints.reduce((a,e)=>a+e.full_inputs,0)&&eq(t.endpoints,s.endpoints.map(e=>e.qualified_name)));
   const queries=[...n.complete_audit_raw.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
   check(t.module+" full ordered unique axiom queries",queries.length===t.endpoints.length&&new Set(queries).size===queries.length&&queries.every((q,i)=>q===t.endpoints[i]||q===t.endpoints[i].split(".").pop()));
   check(t.module+" example/check counts",(n.complete_audit_raw.match(/^example\b/gm)||[]).length===t.audit_examples&&(n.complete_audit_raw.match(/^#check\b/gm)||[]).length===t.audit_check_directives&&t.audit_queries===t.audit_examples+t.audit_check_directives);
   check(t.module+" current pending dependency join",eq(P.pending_dependencies[t.module],t.imports.filter(x=>order.includes(x)))&&eq(s.pending_dependencies,P.pending_dependencies[t.module]));
 }
 check("aggregate full54 and14 type elaborations",targets.reduce((a,t)=>a+t.full_explicit_inputs,0)===54&&targets.reduce((a,t)=>a+t.audit_queries,0)===14&&targets.reduce((a,t)=>a+t.audit_examples,0)===10&&targets.reduce((a,t)=>a+t.audit_check_directives,0)===4);
 for(const x of D.consumed_failures){const t=selected.get(x.module),p=oldM.targets.find(t=>t.module===x.module);check(x.module+" distinct source consumed",eq(x.source,p.source)&&eq(x.selected_source,t.source)&&x.source.blob!==t.source.blob&&eq(x.audit,t.audit));check(x.module+" actual failure state",I.scheduler.failed_modules.includes(x.module)&&eq(x.original_compile_receipt,I.actualPins["compile-"+t.name+".json"])&&eq(x.original_compile_log,I.actualPins["compile-"+t.name+".log"])&&eq(x.original_failure,I.actualPins["failure-"+t.name+".json"]));}
 for(const x of D.retained_unentered){const t=selected.get(x.module),p=oldM.targets.find(t=>t.module===x.module);check(x.module+" literal uninvoked source",eq(x.source,t.source)&&eq(t.source,p.source)&&I.scheduler.skipped_modules.includes(x.module));check(x.module+" original zero-invocation skip pin",eq(x.original_skip,I.actualPins["skip-"+t.name+".json"]));}
 const reach=new Set();function visit(m){if(reach.has(m))return;const n=nodes.get(m);check("closure owner "+m,!!n);reach.add(m);for(const d of n.imports)if(d.startsWith("P196."))visit(d);}order.forEach(visit);
 check("exact154 target graph",reach.size===154&&eq(C.topological_order.filter(m=>reach.has(m)),P.minimal_target_closure.topological_order));
 check("exact149 reached original providers",O.selected_original_order.filter(m=>reach.has(m)).length===149);
 check("exact243 target edges",eq(C.project_edges.filter(e=>reach.has(e[0])),P.minimal_target_closure.edges)&&P.minimal_target_closure.edges.length===243);
 const ci=parsed.controlInverse;for(const [name,before,after]of [["runner",I.boxes.parentRunner.raw,I.boxes.runner.raw],["publisher",I.boxes.parentPublisher.raw,I.boxes.publisher.raw]]){const inv=ci[name];check(name+" inverse complete raw",before===inv.previous_raw&&after===inv.current_raw);let r=before;for(const e of inv.edits){check(name+" forward span "+e.offset,r.slice(e.offset,e.offset+e.old.length)===e.old);r=r.slice(0,e.offset)+e.new+r.slice(e.offset+e.old.length);}check(name+" complete forward",r===after);for(const e of [...inv.edits].reverse()){check(name+" reverse span "+e.offset,r.slice(e.offset,e.offset+e.new.length)===e.new);r=r.slice(0,e.offset)+e.old+r.slice(e.offset+e.new.length);}check(name+" complete inverse",r===before);}
 const wi=parsed.workflowInverse;let wr=I.boxes.parentWorkflow.raw;for(const e of wi.edits){check("workflow forward "+e.offset,wr.slice(e.offset,e.offset+e.old.length)===e.old);wr=wr.slice(0,e.offset)+e.new+wr.slice(e.offset+e.old.length);}check("whole workflow forward",wr===I.boxes.workflow.raw);for(const e of [...wi.edits].reverse()){check("workflow reverse "+e.offset,wr.slice(e.offset,e.offset+e.new.length)===e.new);wr=wr.slice(0,e.offset)+e.old+wr.slice(e.offset+e.new.length);}check("whole workflow inverse",wr===I.boxes.parentWorkflow.raw);
 for(const inv of parsed.metadataInverse.records){const before=I.allRaw[inv.previous.blob],after=I.allRaw[inv.current.blob];check(inv.name+" inverse inputs",typeof before==="string"&&typeof after==="string"&&U.git(before)===inv.previous.blob&&U.git(after)===inv.current.blob);check(inv.name+" complete metadata forward",before.slice(0,inv.offset)+inv.new+before.slice(inv.offset+inv.old.length)===after);check(inv.name+" complete metadata reverse",after.slice(0,inv.offset)+inv.old+after.slice(inv.offset+inv.new.length)===before);}
 const helper=parsed.helperInverse;check("helper whole selected",helper.previous_raw===I.boxes.parentHelper.raw&&helper.current_raw===I.boxes.helper.raw);
 const runner=I.boxes.runner.raw,publisher=I.boxes.publisher.raw,workflow=I.boxes.workflow.raw;
 check("runner exact manifest schema",runner.includes('assert MANIFEST["schema"]=="'+M.schema+'"'));
 check("publisher exact manifest schema",publisher.includes('manifest["schema"]=="'+M.schema+'"'));
 check("publisher exact evidence destination",publisher.includes('PREFIX="'+M.evidence_prefix+'"'));
 check("workflow exact selected manifest digest",workflow.includes("P196_EXPECTED_MANIFEST_SHA256: "+I.boxes.manifest.pin.sha256));
 check("workflow exact helper AST name",workflow.includes('"materialize_original165.py"'));
 check("runner original165 restoration",runner.includes("preflight();restore_original165()"));
 check("no proof entry from helper",!/^def (?:run|verify|official_checker|audit_axioms)\(/m.test(I.boxes.helper.raw));
 check("literal frozen functions/runtime/caps",eq(M.function_reuse,oldM.function_reuse)&&eq(M.runtime,oldM.runtime)&&eq(M.limits,oldM.limits)&&M.base_commit===oldM.base_commit);
 check("same branch workflow",M.finite_branch===oldM.finite_branch&&I.boxes.workflow.pin.path===I.boxes.parentWorkflow.pin.path);
 const wanted=[I.gate+"**",...targets.flatMap(t=>[t.source.path,t.audit.path]),I.boxes.workflow.pin.path];
 const paths=[...workflow.slice(workflow.indexOf("    paths:"),workflow.indexOf("permissions:")).matchAll(/^      - '([^']+)'$/gm)].map(x=>x[1]);
 check("exact five selected trigger paths",eq(paths,wanted));
 check("source peers exact",eq(P.source_peer_authorities,M.source_peers)&&eq(D.current_source_peers,M.source_peers)&&eq(H.source_peers,M.source_peers));
 check("source peer and native authority distinct",M.source_peers.length===8&&P.accepted_source_rebuilds===0&&P.accepted_object_replays===0);
 const fileMap=new Map(M.files.map(p=>[p.path,p]));check("unique79 runtime file paths",fileMap.size===M.files.length&&M.files.length===79);
 for(const name of ["runner","publisher","helper","plan","registry","dispatch","source_plan","context","routes","bindings","sourceH","controlInverse","helperInverse","metadataInverse"]){const p=I.boxes[name].pin;check("manifest binds "+name,eq(fileMap.get(p.path),{path:p.path,blob:p.blob,bytes:p.bytes,sha256:p.sha256}));}
 check("actual prepared diff",I.tree.diff.counts.ADD===25&&I.tree.diff.counts.MOD===1&&I.tree.diff.counts.DEL===0&&I.tree.diff.changes.filter(c=>c.kind==="MOD").every(c=>c.path===I.boxes.workflow.pin.path));
 check("actual82 prepared bindings",I.tree.checks.length===82&&I.tree.checks.every(x=>x.pass));
 return{schema:"R94_C424_CURRENT_FIVE_AUTHOR_CONTROL_CHECK_V1",status:"PASS",checks,count:checks.length,failures:checks.filter(x=>!x.pass),scope:M.scope,source_status:"NOT_RUN",prepared_tree:I.tree.tree,restoration_transport_peer:I.transportPeer,qualification:"Current pure-JavaScript control/metadata checks only. Exact complete original156/9 custody and extraction are covered by the separately held BP6410 transport peer. This is author validation, not independent source proof or native acceptance. Python AST/selftests remain actual CI preflight.",proof_processes:0,opaque_payloads:0,ref_mutations:0,p196:"UNRESOLVED"};
}
