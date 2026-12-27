function checkFixed18Source02(load,H,U,D) {
 const W=load("f18r:stage1"), old=load("f18r:old_caller"), c=W.caller;
 const rows=[],failures=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),raw=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(label,pass)=>{const r={label,pass:!!pass};rows.push(r);if(!pass)failures.push(r);};
 const text=p=>W.files[p.path].text,parse=p=>JSON.parse(text(p)), pin=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});
 const source0=c.target_order[0],source=load("f18r:source02_text"),prior=load("f18r:old_source0_text"),repair=load("f18r:source_delta");
 ck("source-exact-forward",prior.split(repair.removed).length===2&&prior.replace(repair.removed,repair.inserted)===source);
 ck("source-exact-inverse",source.split(repair.inserted).length===2&&source.replace(repair.inserted,repair.removed)===prior);
 ck("source-peer-current",eq(load("f18r:source_peer").source,pin(W.source))&&load("f18r:source_peer").status==="PASS_SOURCE_API_DIFFERENTIAL_NATIVE_PENDING");
 ck("source-audit-unchanged",raw(c.targets[source0].audit,old.targets[source0].audit));
 ck("source-imports-unchanged",raw(c.targets[source0].imports,old.targets[source0].imports));
 ck("source-endpoints-unchanged",raw(c.targets[source0].endpoints,old.targets[source0].endpoints));
 ck("source-imports-actual",eq([...source.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),c.targets[source0].imports));
 ck("source-inline-audits",eq([...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith(c.targets[source0].audit_namespace+".")?x[1]:c.targets[source0].audit_namespace+"."+x[1]),c.targets[source0].endpoints));
 ck("source-paired-audits",eq(load("f18r:audit0_text").trim().split("\n").map(x=>x.replace(/^#print axioms /,"")),c.targets[source0].endpoints));
 ck("target-order-exact",raw(c.target_order,old.target_order)&&c.target_order.length===18);
 ck("audits48",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===48);
 const oldRecords=load("f18r:old_source_records");
 for(let i=1;i<18;i++){const n=c.target_order[i];ck("unchanged-suffix-target:"+n,raw(c.targets[n],old.targets[n]));ck("unchanged-suffix-full-source-record:"+n,raw(W.sourceRecordsData.targets[i],oldRecords.targets[i]));}
 ck("historical-source-record0",raw(W.sourceRecordsData.targets[0].original_frozen_record,oldRecords.targets[0].original_frozen_record));
 ck("accepted-input386",Object.keys(c.modules).length===386&&c.verified_dependency_count===386);
 for(const [n,r] of Object.entries(old.modules))ck("accepted-complete-record:"+n,raw(c.modules[n],r));
 ck("accepted-module-set",raw(Object.keys(c.modules),Object.keys(old.modules)));
 ck("accepted-context-byte-identity",raw(c.accepted_context,old.accepted_context)&&raw(W.context,load("f18r:baseline_runtime").context));
 ck("actual384-context-byte-identity",raw(c.base384_context,old.base384_context)&&raw(W.actual384_context,load("f18r:baseline_runtime").actual384_context));
 ck("accepted-groups-whole-preserved",raw(c.accepted_after322_groups,old.accepted_after322_groups)&&c.accepted_after322_groups.length===24);
 ck("qualified-local-records-exact",raw(c.local_original_scalar_copy,old.local_original_scalar_copy)&&raw(c.local_original_entries,old.local_original_entries));
 const expected=U.clone(old.files);expected[c.targets[source0].source]={sha256:c.targets[source0].source_sha256,bytes:c.targets[source0].source_bytes};
 ck("staged970-one-source-change",Object.keys(c.files).length===970&&raw(expected,c.files));
 for(const [n,r]of Object.entries(old.files))if(n!==c.targets[source0].source)ck("unchanged-staged-file:"+n,raw(c.files[n],r));
 ck("target0-only-current-source-path",c.targets[source0].public_source_path.startsWith(W.config.package+"/")&&old.targets[source0].public_source_path!==c.targets[source0].public_source_path);
 ck("old-public-count7981",Object.keys(old.public_files).length===7981);
 for(const [p,r]of Object.entries(old.public_files))ck("old-public-retained:"+p,raw(c.public_files[p],r));
 for(const [p,r]of Object.entries(c.public_files))ck("strict-public-shape:"+p,eq(Object.keys(r).sort(),["bytes","sha256"])&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[a-f0-9]{64}$/.test(r.sha256));
 ck("current-public8061",Object.keys(c.public_files).length===8061);
 let dictionaries=0;
 const pub=(label,p)=>{dictionaries++;ck("executable-public:"+label,!!p&&typeof p.path==="string"&&raw(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));};
 for(const [key,p]of Object.entries(c))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined&&(/context$/.test(key)||["restoration_helper","publication_helper","base322_plan","base322_restoration_helper","local_original_entries"].includes(key)))pub(key,p);
 for(const [i,g]of c.accepted_after322_groups.entries()){
  for(const [n,p]of Object.entries(g.records))pub("ordinary"+i+":record:"+n,p);
  for(const [j,p]of(g.evidence||[]).entries())pub("ordinary"+i+":evidence:"+j,p);
  for(const n of g.modules)for(const k of ["source","encoded_object"])pub("ordinary"+i+":pair:"+n+":"+k,g.pairs[n][k]);
 }
 pub("local-helper",c.local_original_scalar_copy.helper);pub("local-plan",c.local_original_scalar_copy.plan);
 pub("selected-helper",c.selected_hosted_dual_copy.helper);pub("selected-plan",c.selected_hosted_dual_copy.plan);
 const selected=parse(W.selected.plan),group=load("f18r:selected_group");
 for(const [k,p]of Object.entries(selected))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined)pub("selected-plan:"+k,p);
 for(const [n,p]of Object.entries(group.records))pub("selected-record:"+n,p);
 for(const [j,p]of group.evidence.entries())pub("selected-evidence:"+j,p);
 for(const n of selected.module_order)for(const k of["source","encoded_object"])pub("selected-pair:"+n+":"+k,group.pairs[n][k]);
 for(const n of c.target_order){const t=c.targets[n];pub("target-source:"+n,{path:t.public_source_path,sha256:t.source_sha256,bytes:t.source_bytes});pub("target-audit:"+n,t.audit);}
 const local=["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"],project=n=>n.startsWith("P196.")||local.includes(n),ready=new Set(Object.keys(c.modules));
 for(const n of c.target_order){ck("target-unaccepted:"+n,!c.modules[n]);ck("topological-target:"+n,c.targets[n].imports.filter(project).every(m=>ready.has(m)));ready.add(n);}
 const reached=new Set(),visiting=new Set();
 function visit(n){if(visiting.has(n))throw Error("dependency-cycle");if(reached.has(n))return;visiting.add(n);const t=c.targets[n]||c.modules[n];ck("graph-known:"+n,!!t);for(const m of t.imports.filter(project))visit(m);visiting.delete(n);if(!c.targets[n])reached.add(n);}
 for(const n of c.target_order)visit(n);
 ck("accepted-imports202",reached.size===202&&eq([...reached].sort(),c.target_reachable_project_dependencies)&&c.target_reachable_project_dependency_count===202);
 for(const[n,r]of Object.entries(c.modules)){ck("accepted-imports-known:"+n,r.imports.filter(project).every(x=>!!c.modules[x]));for(const k of["source","object"])ck("accepted-file-hash:"+n+":"+k,c.files[r[k]].sha256===r[k+"_sha256"]);}
 ck("closure-reused-exact",raw(W.closure,W.baseline.closure));
 const controls={...parse(W.deltas.controllers).deltas,workflow:parse(W.deltas.workflow)};
 for(const[name,d]of Object.entries(controls)){
  const before=load("f18r:old_"+name+"_text"),after=text(W.controls[name]);
  ck("text-delta-before:"+name,eq(H.pinText(before),d.before));
  ck("text-delta-after:"+name,eq(H.pinText(after),d.after));
  const got=U.editText(before,d.edits.map(e=>[e.label,e.before,e.after,e.occurrences]),"source02-"+name);
  ck("text-delta-exact-forward-inverse:"+name,got.text===after&&got.delta.whole_forward_inverse_exact);
 }
 const specs=[["caller","f18r:old_caller_text",W.controls.caller],["selected_plan","f18r:old_selected_plan_text",W.selected.plan],["copy_plan","f18r:old_copy_plan_text",W.copyPlan],["plan","f18r:old_plan_text",W.planPin]];
 for(const[name,key,afterPin]of specs){
  const d=parse(W.deltas[name]),beforeText=load(key),afterText=text(afterPin),before=JSON.parse(beforeText),after=JSON.parse(afterText);
  ck("json-before-pin:"+name,eq(H.pinText(beforeText),d.before));ck("json-after-pin:"+name,eq(H.pinText(afterText),d.after));
  ck("json-forward-exact:"+name,U.json(D.reorder(D.apply(before,d.operations,false),d.serialization.forward_key_orders))===afterText);
  ck("json-inverse-exact:"+name,U.json(D.reorder(D.apply(after,d.operations,true),d.serialization.inverse_key_orders))===beforeText);
 }
 ck("caller100-operations",parse(W.deltas.caller).operations.length===100);
 ck("copy-plan-only-eight-binding-edits",parse(W.deltas.copy_plan).operations.length===8&&parse(W.deltas.copy_plan).operations.every(x=>x.path[0]==="selected_hosted_dual_copy"));
 ck("selected-plan-only-two-guards",eq(parse(W.deltas.selected_plan).operations.map(x=>x.path),[["copy_operation_id"],["native_guard"]]));
 function block(s,name){const p=s.indexOf("def "+name+"(");if(p<0)throw Error("missing-function:"+name);let q=s.indexOf("\ndef ",p+1);if(q<0)q=s.length;return s.slice(p,q);}
 const gate=text(W.controls.gate),wrapper=load("f18r:old_wrapper_text"),workflow=text(W.controls.workflow);
 for(const n of["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets","validate_plan"])ck("whole-function-unchanged:"+n,block(gate,n)===block(load("f18r:old_gate_text"),n));
 ck("whole-wrapper-unchanged",raw(W.controls.wrapper,W.baseline.controls.wrapper)&&eq(H.pinText(wrapper),pin(W.controls.wrapper)));
 const validator=U.pyBlock(wrapper,"    for group in c['accepted_after322_groups']:\n","    assert set(recovered) == ADDED");
 ck("full8534-validator-unchanged",eq(H.pinText(validator),parse(W.deltas.controllers).full_original_validator_unchanged));
 ck("local-helper-exact",raw(W.controls.local_helper,W.baseline.controls.local_helper));
 ck("selected-helper-exact",raw(W.controls.selected_hosted_helper,W.baseline.controls.selected_hosted_helper));
 ck("historical-preparation-exact",raw(c.query22_c0_fixed_future18_preparation,old.query22_c0_fixed_future18_preparation));
 ck("no-whole-reference-union",["P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge","P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction","P196.UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence"].every(n=>!c.modules[n]));
 ck("workflow-single-exact-branch",workflow.includes("branches: ["+W.config.branch+"]")&&workflow.includes("EXPECTED_BRANCH: "+W.config.branch)&&!workflow.includes("workflow_dispatch")&&!workflow.includes("pull_request"));
 ck("workflow-all-current-hashes",["caller","report","publisher"].every(n=>workflow.includes(W.controls[n].sha256))&&workflow.includes(W.deltas.controllers.sha256));
 ck("workflow-old-current-prefix-absent",!workflow.split(W.config.output_prefix).join("@current@").includes("d13-query22-c0-fixed-future18"));
 for(const n of["gate","report","publisher"])ck("runtime-directory-agreement:"+n,text(W.controls[n]).includes("('"+W.config.output_prefix+"-' + lane)"));
 for(const n of["report","publisher"])ck("canonical-report:"+n,text(W.controls[n]).includes(W.config.report_prefix)&&W.config.report_prefix.startsWith("reports/research/d13-"));
 ck("caller-current-gate",c.controller_sha256===W.controls.gate.sha256&&c.branch===W.config.branch);
 ck("parent-failed-receipt",c.parent_commit===W.config.parent&&W.config.parent==="840c1fb683689974abae34b3dc37e7ce924807cb");
 ck("closed-original-zero-accepted",W.closed_original.counts.closed===true&&W.closed_original.counts.log===1&&W.closed_original.counts.carrier===0&&W.closed_original.counts.decode===0&&W.closed_original.accepted_targets.length===0&&W.closed_original.blocked_targets.length===17);
 ck("no-empty-group-admitted",!c.accepted_after322_groups.some(g=>g.modules.length===0));
 ck("limits-preserved",raw(W.plan.limits,load("f18r:old_plan").limits));
 ck("guard-and-actions-unentered",W.plan.guard_created===false&&W.plan.ref_created===false&&Object.values(W.plan.operations).every(x=>x===0));
 for(const f of Object.values(W.files))if(typeof f.text==="string")ck("bound-new-or-reused-text:"+f.path,eq(H.pinText(f.text),pin(f)));
 return{schema:"p196.fixed18-source02-static-checks.v1",status:failures.length?"FAIL":"PASS_STATIC_DIFFERENTIAL_NATIVE_PENDING",checks:rows.length,executable_public_dictionaries:dictionaries,rows,failures,counts:W.counts,text_edit_groups:{gate:3,report:2,publisher:1,workflow:6},json_operations:{caller:100,selected_plan:2,copy_plan:8,plan:134},baseline_review:W.baseline.controls_peer,syntax_qualification:"Executor offline. No fresh Python AST or YAML parse claimed. Exact inherited text and JSON transformations, literal unchanged routines and data-only wrapper dictionaries were checked.",operations:{original:0,carrier:0,decoder:0,helper:0,compiler:0,replay:0,audit:0,ref:0}};
}