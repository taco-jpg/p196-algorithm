function checkFixed18(W,I,H,U,D){
 const rows=[],failures=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),rawEq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(label,ok)=>{const q={label,pass:!!ok};rows.push(q);if(!ok)failures.push(q);};
 const c=W.caller,old=I.caller,F=I.foundation,ctx=F.context.data,P=W.config.package;
 ck("scope18-48",c.target_order.length===18&&c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===48);
 ck("counts",Object.keys(c.modules).length===386&&Object.keys(ctx.files).length===952&&Object.keys(c.files).length===970&&c.verified_dependency_count===386);
 ck("source-order-frozen",eq(c.target_order,I.inventory.target_order));
 ck("selected-context-pin",eq(c.accepted_context,F.context.pin));
 ck("actual384-pin",eq(c.base384_context,I.current.pin));
 ck("actual382-pin",eq(c.base382_context,I.baselineHandoff.accepted_context));
 ck("whole384-records",Object.keys(I.current.data.modules).length===384);
 for(const [n,v]of Object.entries(I.current.data.modules))ck("old-module:"+n,rawEq(v,c.modules[n]));
 for(const [n,v]of Object.entries(I.current.data.files))ck("old-file:"+n,rawEq(v,c.files[n]));
 for(const [n,v]of Object.entries(old.public_files))ck("old-public:"+n,rawEq(v,c.public_files[n]));
 for(const [n,v]of Object.entries(c.public_files)){ck("strict-public-shape:"+n,eq(Object.keys(v).sort(),["bytes","sha256"])&&Number.isInteger(v.bytes)&&v.bytes>=0&&/^[a-f0-9]{64}$/.test(v.sha256));}
 for(const f of Object.values(W.files))if(typeof f.text==="string")ck("bound-text:"+f.path,eq(H.pinText(f.text),{blob:f.blob,sha256:f.sha256,bytes:f.bytes}));
 ck("base-groups-retained",c.accepted_after322_groups.length===24&&old.accepted_after322_groups.every((g,i)=>rawEq(g,c.accepted_after322_groups[i])));
 ck("closed-original-group-added",rawEq(c.accepted_after322_groups[23],I.currentGroup));
 ck("selected-group-excluded-from-ordinary-loop",!c.accepted_after322_groups.some(g=>g.label===I.dualGroup.label));
 const ordinary=c.accepted_after322_groups.flatMap(g=>g.modules);
 ck("ordinary-additions60",ordinary.length===60&&new Set(ordinary).size===60);
 const selected=I.dualPlan.module_order;
 ck("selected-records-exact",selected.every(m=>rawEq(c.modules[m],I.dualReference.modules[m])));
 ck("selected386-exact-set",eq(Object.keys(c.modules).sort(),[...Object.keys(I.current.data.modules),...selected].sort()));
 const expectedFiles=U.clone(ctx.files);for(const n of c.target_order){const r=c.targets[n];ck("target-not-accepted:"+n,!(n in I.current.data.modules)&&!(n in ctx.modules));ck("new-source-file-absent:"+n,!(r.source in ctx.files));expectedFiles[r.source]={sha256:r.source_sha256,bytes:r.source_bytes};}
 ck("staged-files-exact",rawEq(expectedFiles,c.files));
 const local=["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"];
 ck("qualified-local-binding-exact",rawEq(c.local_original_scalar_copy,old.local_original_scalar_copy)&&rawEq(c.local_original_entries,old.local_original_entries));
 for(const n of local)ck("qualified-local-record:"+n,rawEq(c.modules[n],old.modules[n]));
 let dictionaries=0;
 const publicPin=(label,p)=>{dictionaries++;ck("executable-public:"+label,!!p&&typeof p.path==="string"&&rawEq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));};
 for(const [key,p]of Object.entries(c))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined&&(/context$/.test(key)||["restoration_helper","publication_helper","base322_plan","base322_restoration_helper","local_original_entries"].includes(key)))publicPin(key,p);
 for(const [i,g]of c.accepted_after322_groups.entries()){
  for(const [n,p]of Object.entries(g.records))publicPin("ordinary"+i+":record:"+n,p);
  for(const [j,p]of (g.evidence||[]).entries())publicPin("ordinary"+i+":evidence:"+j,p);
  for(const n of g.modules)for(const k of ["source","encoded_object"])publicPin("ordinary"+i+":pair:"+n+":"+k,g.pairs[n][k]);
 }
 publicPin("local-helper",c.local_original_scalar_copy.helper);publicPin("local-plan",c.local_original_scalar_copy.plan);
 publicPin("selected-helper",c.selected_hosted_dual_copy.helper);publicPin("selected-plan",c.selected_hosted_dual_copy.plan);
 for(const [k,v]of Object.entries(I.boundDualPlan))if(v&&typeof v==="object"&&v.path&&v.sha256&&v.bytes!==undefined)publicPin("selected-plan:"+k,v);
 for(const [n,p]of Object.entries(I.dualGroup.records))publicPin("selected-record:"+n,p);
 for(const [i,p]of I.dualGroup.evidence.entries())publicPin("selected-evidence:"+i,p);
 for(const n of selected)for(const k of ["source","encoded_object"])publicPin("selected-pair:"+n+":"+k,I.dualGroup.pairs[n][k]);

 const ready=new Set(Object.keys(ctx.modules)),project=n=>n.startsWith("P196.")||local.includes(n);
 for(const [i,n]of c.target_order.entries()){
  const t=c.targets[n],f=I.inventory.targets[i],source=W.files[t.public_source_path].text;
  ck("source-pin:"+n,eq(H.pinText(source),{blob:f.source.blob,sha256:f.source.sha256,bytes:f.source.bytes}));
  ck("source-imports:"+n,eq([...source.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),t.imports)&&eq(t.imports,f.imports));
  ck("source-endpoints:"+n,eq(t.endpoints,f.endpoints));
  ck("inline-audits:"+n,eq([...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith(t.audit_namespace+".")?x[1]:t.audit_namespace+"."+x[1]),t.endpoints));
  ck("paired-audits:"+n,eq(W.files[t.audit.path].text.trim().split("\n").map(x=>x.replace(/^#print axioms /,"")),t.endpoints));
  ck("topological-target:"+n,t.imports.filter(project).every(m=>ready.has(m))&&!ready.has(n));ready.add(n);
  publicPin("target-source:"+n,{path:t.public_source_path,sha256:t.source_sha256,bytes:t.source_bytes});publicPin("target-audit:"+n,t.audit);
 }
 const reached=new Set(),visiting=new Set();
 function visit(n){if(visiting.has(n))throw Error("dependency-cycle");if(reached.has(n))return;visiting.add(n);const t=c.targets[n]||c.modules[n];ck("graph-known:"+n,!!t);for(const im of t.imports.filter(project))visit(im);visiting.delete(n);if(!c.targets[n])reached.add(n);}
 for(const n of c.target_order)visit(n);
 ck("accepted-imports202",reached.size===202&&eq([...reached].sort(),c.target_reachable_project_dependencies)&&c.target_reachable_project_dependency_count===202);
 for(const [n,r]of Object.entries(c.modules)){ck("accepted-imports-known:"+n,r.imports.filter(project).every(x=>!!c.modules[x]));for(const k of ["source","object"])ck("accepted-file-hash:"+n+":"+k,c.files[r[k]].sha256===r[k+"_sha256"]);}
 const deltas={wrapper:JSON.parse(W.files[W.deltas.wrapper.path].text),...JSON.parse(W.files[W.deltas.controllers.path].text).controls,workflow:JSON.parse(W.files[W.deltas.workflow.path].text)};
 for(const [name,d]of Object.entries(deltas)){
  const before=I.texts[name],after=W.files[W.controls[name].path].text;
  ck("control-before:"+name,eq(H.pinText(before),d.before));ck("control-after:"+name,eq(H.pinText(after),d.after));
  const got=U.editText(before,d.edits.map(e=>[e.label,e.before,e.after,e.occurrences]),"independent-"+name);
  ck("control-whole-forward-inverse:"+name,got.text===after&&got.delta.whole_forward_inverse_exact);
 }
 const cd=JSON.parse(W.files[W.deltas.caller.path].text),callerText=W.files[W.controls.caller.path].text;
 ck("caller-before-pin",eq(H.pinText(I.callerText),cd.before));ck("caller-after-pin",eq(H.pinText(callerText),cd.after));
 ck("caller-forward-exact",U.json(D.reorder(D.apply(old,cd.operations,false),cd.serialization.forward_key_orders))===callerText);
 ck("caller-inverse-exact",U.json(D.reorder(D.apply(c,cd.operations,true),cd.serialization.inverse_key_orders))===I.callerText);
 function block(s,name){const p=s.indexOf("def "+name+"(");let q=s.indexOf("\ndef ",p+1);if(q<0)q=s.length;return s.slice(p,q);}
 const routines=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
 const gate=W.files[W.controls.gate.path].text,wrapper=W.files[W.controls.wrapper.path].text,workflow=W.files[W.controls.workflow.path].text;
 for(const n of routines)ck("unchanged-proof-routine:"+n,block(gate,n)===block(I.texts.gate,n));
 ck("validate-plan-only-count",block(gate,"validate_plan")===block(I.texts.gate,"validate_plan").replace("c['verified_dependency_count'] == 382","c['verified_dependency_count'] == 386"));
 const validator=U.pyBlock(wrapper,"    for group in c['accepted_after322_groups']:\n","    assert set(recovered) == ADDED");
 ck("cloud-validator8534-exact",validator===I.validator&&H.pinText(validator).bytes===8534&&H.pinText(validator).sha256==="17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681");
 ck("selected-helper-exact",eq(c.selected_hosted_dual_copy.helper,I.dualPlan.helper));
 ck("selected-bound-plan",I.boundDualPlan.status==="BOUND_FOR_FRESH_COPY_ONLY_NATIVE"&&eq(I.boundDualPlan.current_basis_context,I.current.pin)&&eq(I.boundDualPlan.final_selected_context,F.context.pin)&&eq(c.accepted_context,F.context.pin));
 ck("selected-source-peer",I.boundDualPlan.independent_controls_peer.blob==="86f9324f0f74a8351956d00df8f4066054b708d9");
 ck("no-whole-reference-union",["P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge","P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction","P196.UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence"].every(n=>!c.modules[n]));
 ck("workflow-exact-branch",workflow.includes("branches: ["+W.config.branch+"]")&&workflow.includes("EXPECTED_BRANCH: "+W.config.branch)&&!workflow.includes("workflow_dispatch")&&!workflow.includes("pull_request"));
 ck("workflow-current-pins",workflow.includes(W.controls.caller.sha256)&&workflow.includes(W.controls.report.sha256)&&workflow.includes(W.controls.publisher.sha256)&&workflow.includes(W.deltas.controllers.sha256));
 ck("workflow-old-output-absent",!workflow.includes("d13-query22-c0-remaining2-later-tail-source02"));
 for(const n of ["gate","report","publisher"])ck("runtime-directory:"+n,W.files[W.controls[n].path].text.includes("('"+W.config.output_prefix+"-' + lane)"));
 for(const n of ["report","publisher"])ck("canonical-report:"+n,W.files[W.controls[n].path].text.includes(W.config.report_prefix)&&W.config.report_prefix.startsWith("reports/research/d13-"));
 ck("copy-guard-report-preserved",["selected-hosted-dual2-copy-entered.json","selected-hosted-dual2-copy-result.json","selected-hosted-dual2-copy-failure.json"].every(n=>W.files[W.controls.report.path].text.includes(n)));
 ck("native-guard-unconsumed",W.plan.guard_created===false&&W.plan.operations.ref===0&&W.plan.operations.compiler===0);
 return{schema:"p196.fixed-future18-static-checks.v1",status:failures.length?"FAIL":"PASS_STATIC_NO_NATIVE_ACTION",checks:rows.length,executable_public_dictionaries:dictionaries,rows,failures,counts:W.counts,syntax_qualification:"Executor offline; no fresh Python AST or YAML parser claimed. Exact baseline-derived text/JSON inverses and data-only expansion were checked.",operations:{original:0,decoder:0,helper:0,compiler:0,replay:0,audit:0,ref:0}};
}