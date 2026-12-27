function checkFixed18Control02(load,H,U,D) {
 const N=load("f18c:stage1"),W=load("f18r:stage2"),c=N.caller,old=W.caller,rows=[],failures=[];
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),raw=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(label,pass)=>{const r={label,pass:!!pass};rows.push(r);if(!pass)failures.push(r);};
 const identity=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),text=p=>N.files[p.path]?.text||W.files[p.path]?.text,parse=p=>JSON.parse(text(p));
 ck("fixed18-order",raw(c.target_order,old.target_order)&&c.target_order.length===18);
 ck("fixed48-audits",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===48);
 for(const m of c.target_order){ck("target-complete-record-unchanged:"+m,raw(c.targets[m],old.targets[m]));ck("target-not-already-accepted:"+m,!c.modules[m]);}
 ck("whole-source-records-exact",raw(N.sourceRecords,W.sourceRecords)&&raw(N.sourceRecordsData,W.sourceRecordsData));
 for(const name of["inventory","targetSpec","source_repair","closure","context","actual384_context","source"])ck("unchanged-bound-material:"+name,raw(N[name],W[name]));
 ck("accepted386-record-count",Object.keys(c.modules).length===386&&c.verified_dependency_count===386);
 ck("staged970-files-count",Object.keys(c.files).length===970);
 for(const[n,r]of Object.entries(old.modules))ck("accepted-complete-record:"+n,raw(c.modules[n],r));
 for(const[n,r]of Object.entries(old.files))ck("staged-file:"+n,raw(c.files[n],r));
 ck("module-and-file-orders-exact",raw(Object.keys(c.modules),Object.keys(old.modules))&&raw(Object.keys(c.files),Object.keys(old.files)));
 ck("actual384-and-selected386-contexts-exact",raw(c.accepted_context,old.accepted_context)&&raw(c.base384_context,old.base384_context));
 ck("hosted-groups-exact",raw(c.accepted_after322_groups,old.accepted_after322_groups)&&c.accepted_after322_groups.length===24);
 ck("local-qualified-records-exact",raw(c.local_original_scalar_copy,old.local_original_scalar_copy)&&raw(c.local_original_entries,old.local_original_entries));
 ck("all8061-old-public-pins",Object.keys(old.public_files).length===8061);
 for(const[p,r]of Object.entries(old.public_files))ck("old-public-retained:"+p,raw(c.public_files[p],r));
 for(const[p,r]of Object.entries(c.public_files))ck("strict-public-shape:"+p,eq(Object.keys(r).sort(),["bytes","sha256"])&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[a-f0-9]{64}$/.test(r.sha256));
 ck("current-public-count",Object.keys(c.public_files).length===N.counts.current_public_pins);
 const allowedCaller=["branch","parent_commit","original_source_commit","public_files","restoration_helper","scope","controller_sha256","selected_hosted_dual_copy","query22_c0_fixed_future18_source02_control02_preparation"];
 for(const[k,v]of Object.entries(old))if(!allowedCaller.includes(k))ck("old-caller-top-field-exact:"+k,raw(c[k],v));
 const changes=parse(N.deltas.caller);
 ck("caller-delta-scope",changes.operations.every(x=>allowedCaller.includes(x.path[0])));
 let dictionaries=0;
 const pub=(label,p)=>{dictionaries++;ck("executable-public:"+label,!!p&&typeof p.path==="string"&&raw(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));};
 for(const[k,p]of Object.entries(c))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined&&(/context$/.test(k)||["restoration_helper","publication_helper","base322_plan","base322_restoration_helper","local_original_entries"].includes(k)))pub(k,p);
 for(const[i,g]of c.accepted_after322_groups.entries()){
  for(const[n,p]of Object.entries(g.records))pub("ordinary"+i+":record:"+n,p);
  for(const[j,p]of(g.evidence||[]).entries())pub("ordinary"+i+":evidence:"+j,p);
  for(const m of g.modules)for(const k of["source","encoded_object"])pub("ordinary"+i+":pair:"+m+":"+k,g.pairs[m][k]);
 }
 pub("local-helper",c.local_original_scalar_copy.helper);pub("local-plan",c.local_original_scalar_copy.plan);
 pub("selected-helper",c.selected_hosted_dual_copy.helper);pub("selected-plan",c.selected_hosted_dual_copy.plan);
 const selected=parse(N.selected.plan),oldSelected=JSON.parse(W.files[W.selected.plan.path].text),group=load("f18r:selected_group");
 for(const[k,p]of Object.entries(selected))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined)pub("selected-plan:"+k,p);
 for(const[n,p]of Object.entries(group.records))pub("selected-record:"+n,p);
 for(const[j,p]of group.evidence.entries())pub("selected-evidence:"+j,p);
 for(const m of selected.module_order)for(const k of["source","encoded_object"])pub("selected-pair:"+m+":"+k,group.pairs[m][k]);
 for(const m of c.target_order){const t=c.targets[m];pub("target-source:"+m,{path:t.public_source_path,sha256:t.source_sha256,bytes:t.source_bytes});pub("target-audit:"+m,t.audit);}
 const local=["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"],project=m=>m.startsWith("P196.")||local.includes(m),ready=new Set(Object.keys(c.modules));
 for(const m of c.target_order){ck("topological-target:"+m,c.targets[m].imports.filter(project).every(n=>ready.has(n)));ready.add(m);}
 const reached=new Set(),visited=new Set(),visiting=new Set();
 function visit(m){if(visiting.has(m))throw Error("dependency-cycle:"+m);if(visited.has(m))return;visiting.add(m);const t=c.targets[m]||c.modules[m];ck("graph-known:"+m,!!t);for(const n of t.imports.filter(project))visit(n);visiting.delete(m);visited.add(m);if(!c.targets[m])reached.add(m);}
 for(const m of c.target_order)visit(m);
 ck("accepted-imports202",reached.size===202&&eq([...reached].sort(),c.target_reachable_project_dependencies)&&c.target_reachable_project_dependency_count===202);
 for(const[m,r]of Object.entries(c.modules)){ck("accepted-imports-known:"+m,r.imports.filter(project).every(n=>!!c.modules[n]));for(const k of["source","object"])ck("accepted-file-identity:"+m+":"+k,c.files[r[k]].sha256===r[k+"_sha256"]);}
 const ctl=parse(N.deltas.controllers);
 const textSpecs=[["gate",ctl.deltas.gate,W.controls.gate,N.controls.gate],["report",ctl.deltas.report,W.controls.report,N.controls.report],["publisher",ctl.deltas.publisher,W.controls.publisher,N.controls.publisher],["workflow",parse(N.deltas.workflow),W.controls.workflow,N.controls.workflow],["helper",parse(N.deltas.helper),W.controls.selected_hosted_helper,N.controls.selected_hosted_helper],["wrapper",parse(N.deltas.wrapper),W.controls.wrapper,N.controls.wrapper]];
 for(const[name,d,bp,ap]of textSpecs){
  const before=name==="helper"?load("f18c:old_helper_text"):name==="wrapper"?load("f18c:old_wrapper_text"):W.files[bp.path].text,after=text(ap);
  ck("text-before-pin:"+name,eq(H.pinText(before),d.before));ck("text-after-pin:"+name,eq(H.pinText(after),d.after));
  const got=U.editText(before,d.edits.map(e=>[e.label,e.before,e.after,e.occurrences]),"CONTROL02-"+name);
  ck("text-full-forward-inverse:"+name,got.text===after&&got.delta.whole_forward_inverse_exact);
 }
 const jsonSpecs=[["caller",W.controls.caller,N.controls.caller],["selected_plan",W.selected.plan,N.selected.plan],["copy_plan",W.copyPlan,N.copyPlan],["plan",W.planPin,N.planPin]];
 for(const[name,bp,ap]of jsonSpecs){
  const d=parse(N.deltas[name]),before=W.files[bp.path].text,after=text(ap);
  ck("json-before-pin:"+name,eq(H.pinText(before),d.before));ck("json-after-pin:"+name,eq(H.pinText(after),d.after));
  ck("json-entire-forward:"+name,U.json(D.reorder(D.apply(JSON.parse(before),d.operations,false),d.serialization.forward_key_orders))===after);
  ck("json-entire-inverse:"+name,U.json(D.reorder(D.apply(JSON.parse(after),d.operations,true),d.serialization.inverse_key_orders))===before);
 }
 ck("selected-plan-exact-allowed-fields",parse(N.deltas.selected_plan).operations.every(x=>["copy_operation_id","native_guard","helper","independent_controls_peer"].includes(x.path[0])));
 ck("copy-plan-only-selected-descriptor",parse(N.deltas.copy_plan).operations.every(x=>x.path[0]==="selected_hosted_dual_copy"));
 for(const[k,v]of Object.entries(oldSelected))if(!["copy_operation_id","native_guard","helper","independent_controls_peer"].includes(k))ck("selected-plan-old-selector-exact:"+k,raw(selected[k],v));
 const helper=text(N.controls.selected_hosted_helper),wrapper=text(N.controls.wrapper),gate=text(N.controls.gate),workflow=text(N.controls.workflow),repair=load("f18c:root_delta"),peer=load("f18c:repair_peer"),contract=load("f18c:selector_contract");
 const op=helper.match(/assert plan\['copy_operation_id'\] == '([^']+)'/g)||[],sha=wrapper.match(/^DUAL_HELPER_SHA = '([a-f0-9]{64})'$/m);
 ck("helper-single-operation-assertion",op.length===1);
 ck("measured-selector-join",op[0]==="assert plan['copy_operation_id'] == '"+selected.copy_operation_id+"'"&&selected.copy_operation_id===contract.expected_copy_operation_id&&selected.copy_operation_id===repair.future_plan.copy_operation_id);
 ck("native-guard-concrete-exact",selected.native_guard===N.config.guard_label_only&&selected.native_guard===contract.expected_native_guard&&selected.native_guard===repair.future_plan.native_guard);
 ck("wrapper-hash-helper-join",!!sha&&sha[1]===N.controls.selected_hosted_helper.sha256&&sha[1]===H.pinText(helper).sha256);
 ck("plan-helper-caller-actual-join",raw(selected.helper,N.controls.selected_hosted_helper)&&raw(c.selected_hosted_dual_copy.helper,N.controls.selected_hosted_helper)&&raw(N.selected.helper,N.controls.selected_hosted_helper));
 ck("caller-restoration-wrapper-join",raw(c.restoration_helper,N.controls.wrapper));
 ck("plan-caller-plan-join",raw(c.selected_hosted_dual_copy.plan,N.selected.plan)&&raw(N.plan.selected_hosted_dual_copy,N.selected));
 ck("copy-plan-selected-join",raw(parse(N.copyPlan).selected_hosted_dual_copy,N.selected));
 ck("current-review-pin-join",raw(selected.independent_controls_peer,N.repair_peer)&&eq(peer.helper,identity(N.controls.selected_hosted_helper))&&eq(peer.wrapper,identity(N.controls.wrapper))&&peer.checks===47);
 ck("source-peer-is-not-native-acceptance",peer.status==="PASS_EXACT_SOURCE_REPAIR_CONCRETE_CONTROL02_BINDING_PENDING");
 for(const r of contract.direct_plan_selectors)if(Object.hasOwn(r,"required_new_value"))ck("complete-direct-plan-selector:"+r.key,eq(selected[r.key],r.required_new_value));
 for(const r of contract.fixed_pin_loop)ck("complete-fixed-original-pin:"+r.key,eq(identity(selected[r.key]),r.value));
 ck("all182-helper-assertions-retained",helper.split("\n").filter(x=>/^\s*assert /.test(x)).length===182&&helper.replace(repair.helper.new,repair.helper.old)===load("f18c:old_helper_text"));
 ck("wrapper-one-constant-only",wrapper.replace(repair.wrapper.new,repair.wrapper.old)===load("f18c:old_wrapper_text"));
 function block(s,name){const p=s.indexOf("def "+name+"(");if(p<0)throw Error("missing-function:"+name);const q=s.indexOf("\ndef ",p+1);return s.slice(p,q<0?s.length:q);}
 for(const name of["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets","validate_plan"])ck("whole-proof-control-function-exact:"+name,block(gate,name)===block(W.files[W.controls.gate.path].text,name));
 const validator=U.pyBlock(wrapper,"    for group in c['accepted_after322_groups']:\n","    assert set(recovered) == ADDED"),helperValidator=U.pyBlock(helper,"    for group in c['accepted_after322_groups']:\n","    assert set(recovered) == ADDED");
 ck("wrapper-full8534-validator-exact",eq(H.pinText(validator),W.runtime.data.unchanged.full_cloud_validator));
 ck("helper-full8534-validator-exact",eq(H.pinText(helperValidator),W.runtime.data.unchanged.full_cloud_validator));
 ck("local-helper-exact",raw(N.controls.local_helper,W.controls.local_helper));
 ck("limits-completely-preserved",raw(N.plan.limits,W.plan.limits));
 ck("workflow-unique-push-selector",workflow.includes("branches: ["+N.config.branch+"]")&&workflow.includes("EXPECTED_BRANCH: "+N.config.branch)&&!workflow.includes("workflow_dispatch")&&!workflow.includes("pull_request")&&!workflow.includes("\n  schedule:"));
 ck("workflow-complete-new-hashes",["caller","report","publisher"].every(k=>workflow.includes(N.controls[k].sha256))&&workflow.includes(N.deltas.controllers.sha256));
 ck("old-current-output-prefix-absent",!workflow.split(N.config.output_prefix).join("@current@").includes(W.config.output_prefix));
 for(const k of["gate","report","publisher"])ck("runtime-output-agreement:"+k,text(N.controls[k]).includes("('"+N.config.output_prefix+"-' + lane)"));
 for(const k of["report","publisher"])ck("canonical-report-agreement:"+k,text(N.controls[k]).includes(N.config.report_prefix)&&N.config.report_prefix.startsWith("reports/research/d13-"));
 ck("caller-gate-config-join",c.controller_sha256===N.controls.gate.sha256&&c.branch===N.config.branch&&c.parent_commit===N.config.parent);
 ck("actual-closed-parent",N.config.parent==="76f89f3f81ebecc0640ca35237e23a7efd6fd681"&&N.closed_original.receipt===N.config.parent&&N.config.parent_tree===N.closed_original.receipt_tree);
 ck("zero-target-failure-not-source-failure",N.closed_original.accepted_targets.length===0&&N.closed_original.attempted_targets.length===0&&N.closed_original.unstarted_targets.length===18);
 ck("old-original-budgets-closed",raw(N.closed_original.counts,{log:1,carrier:0,decode:0,closed:true}));
 ck("no-empty-failure-group-admitted",!c.accepted_after322_groups.some(g=>g.modules.length===0));
 ck("no-three-finite-bridge-union",["P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge","P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteRestriction","P196.UniformSixRelaxationProbe.Query22DepthElevenLinearEquivalence"].every(m=>!c.modules[m]));
 ck("all-new-actions-unentered",N.plan.guard_created===false&&N.plan.ref_created===false&&Object.values(N.plan.operations).every(x=>x===0));
 for(const f of Object.values(N.files))if(typeof f.text==="string")ck("complete-text-identity:"+f.path,eq(H.pinText(f.text),identity(f)));
 return{schema:"p196.fixed18-control02-static-checks.v1",status:failures.length?"FAIL":"PASS_STATIC_EXACT_CONTROL_REPAIR_NATIVE_PENDING",checks:rows.length,executable_public_dictionaries:dictionaries,rows,failures,counts:N.counts,text_edit_groups:Object.fromEntries(textSpecs.map(([name,d])=>[name,d.edits.length])),json_operations:Object.fromEntries(jsonSpecs.map(([name])=>[name,parse(N.deltas[name]).operations.length])),baseline_review:N.baseline.controls_peer,repair_peer:N.repair_peer,selector_contract:N.selector_contract,syntax_qualification:"Executor offline. No new Python AST/YAML parse or executable control body was invoked. Exact text/JSON inverses, unchanged proof functions, original validators and data-only concrete selector/public dictionaries were checked.",operations:{original:0,carrier:0,decoder:0,helper:0,compiler:0,replay:0,audit:0,ref:0}};
}
