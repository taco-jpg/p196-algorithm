function root222ReviewPart3a() {
 if(!load("root222_root_control_part2_complete"))throw Error("Part2 incomplete");
 const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const F=load("root222_controller_files"),D=load("root222_controller_descriptor"),B=load("root219_controller_files"),checks=load("root222_root_control_checks");
 const canonical=v=>v===undefined?"<undefined>":JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
 const eq=(a,b)=>canonical(a)===canonical(b);
 function check(name,ok,detail){const r={name,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);store("root222_root_control_checks",checks);if(!ok)throw Error(name);}
 function pin(name,body,p){const q=H.fingerprint(body);check(name,["bytes","sha256","git_blob_sha1"].every(k=>q[k]===p[k]),{actual:q,expected:p});}
 const I=JSON.parse(F["INPUT_BINDINGS.json"]),A=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),G=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),M=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),BG=JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]);
 const target=D.target,mod=target.module,sourcePath="source/"+mod+".lean.txt",auditPath="source/"+mod+"Audit.lean.txt";
 check("Root-authored complete source unchanged",F[sourcePath]===load("root222_math_source_raw"));
 check("Independently approved full literal audit unchanged",F[auditPath]===load("root222_math_audit_raw"));
 check("Current genuine source peer unchanged",F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]===load("root222_source_peer_raw"));
 pin("Current source peer pin",F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"],D.current_source_authority);
 pin("Current source peer descriptor",F["reference/source_peer/PEER_COMPLETE.json"],D.current_source_authority.descriptor);
 pin("Current source peer readback",F["reference/source_peer/PEER_READBACK.json"],D.current_source_authority.readback);
 const pinPaths={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",source:sourcePath,full_literal_audit:auditPath,source_handoff:"reference/source_peer/SOURCE_HANDOFF.json",source_readback:"reference/source_peer/PEER_READBACK.json",identity49:"ACCEPTED_OBJECT_IDENTITIES_49.json",closed47:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",standard_library:"STANDARD_LIBRARY_PINS.json",parent207_admission:"accepted207/ROOT_COMPONENT_ADMISSION.json",parent207_transport:"accepted207/OBJECT_TRANSPORT.json",parent207_data_binding:"accepted207/PROVIDER_CARRIER_DATA_BINDING.json",current_source_peer:"reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json",source_peer_descriptor:"reference/source_peer/PEER_COMPLETE.json",source_peer_readback:"reference/source_peer/PEER_READBACK.json"};
 check("Every input pin has a complete bound body",eq(Object.keys(I.pins).sort(),Object.keys(pinPaths).sort()));for(const[k,p]of Object.entries(pinPaths))pin("Current input "+k,F[p],I.pins[k]);
 const r=F["HOSTED_RUNNER.py"],tstart=r.indexOf("TARGETS = ")+10,tend=r.indexOf("\n]\n",tstart)+2,targets=JSON.parse(r.slice(tstart,tend));
 check("One exact current target across runner/input/descriptor",eq(targets,[target])&&eq(I.ordered_targets,[target]));
 check("One exact target across activation/manifest",eq(A.target_order,[mod])&&eq(M.target_order,[mod])&&A.maximum_new_targets===1);
 const imports=s=>[...s.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 const cmds=s=>[...s.matchAll(/^#(?:check|print axioms)\s+[^\n]+/gm)].map(m=>m[0]);
 check("Source imports exact and already accepted",eq(imports(F[sourcePath]),target.source_imports)&&eq(G.direct_imports,target.source_imports)&&eq(target.source_imports,BG.direct_imports));
 check("Audit import selects only the new core",eq(imports(F[auditPath]),[mod])&&eq(target.audit_imports,[mod]));
 check("All actual source command lines bound",eq(cmds(F[sourcePath]),target.source_commands)&&target.source_queries.length===2);
 check("All actual full-audit command lines bound",eq(cmds(F[auditPath]),target.audit_commands)&&target.audit_queries.length===2&&target.literal_declarations===1);
 check("Original18-only interface and full output count",eq(I.source_scope.public_arities,[18])&&eq(I.source_scope.full_literal_arities,[18])&&I.source_scope.ordered_outputs===4&&I.source_scope.wrapper26_selected===false);
 check("Accepted graph unchanged including every dependency",eq(G.accepted_imports,BG.accepted_imports)&&eq(G.topological_order,BG.topological_order));
 const seen=new Set(),visit=n=>{if(seen.has(n))return;const ds=G.accepted_imports[n];if(!ds)throw Error("Unresolved import "+n);for(const q of ds)if(q!=="Std"&&!q.startsWith("Std."))visit(q);seen.add(n);};for(const q of G.direct_imports)visit(q);
 check("Independent reachable closure is exactly47",seen.size===47&&G.topological_order.length===47&&G.topological_order.every(n=>seen.has(n)));
 const order=new Map(G.topological_order.map((x,i)=>[x,i]));for(const [n,ds]of Object.entries(G.accepted_imports))check("Topological imports "+n,ds.every(q=>q==="Std"||q.startsWith("Std.")||order.get(q)<order.get(n)));
 check("Source candidate is not pre-admitted provider",!seen.has(mod)&&!seen.has("OneEightLow111FifteenSixteenFirstReturn"));
 store("root222_root_control_part3a_complete",true);return{current_pass:checks.length,fail:0,closure_size:seen.size};
}
