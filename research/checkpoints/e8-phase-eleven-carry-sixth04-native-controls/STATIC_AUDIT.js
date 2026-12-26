// Pure static source/control audit routines. These routines only inspect complete saved UTF-8 bodies, JSON metadata, and tree entries.
// The host provides load/store and the exact RootRecoveryUtilitiesSource and RootRecoveryGitUtilitiesSource helpers.
// No native helper, compiler, checker, original endpoint, archive, or ref is invoked.
// Inputs are the complete files listed in SOURCE_PACKET.json and the retained original622 map 15acb7d1388025ec7c8ab92f17d066e2d38bf37c.
const sourceAndInterfaceAudit = (function(k){
const G=eval(load("RootRecoveryGitUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource"));
const dep=load(k+"baseline_obj_input/COMPLETE_ORIGINAL102.json"),map=load("second06_native_control_peer01_original622_map"),desc=load(k+"current_descriptor"),sp=load(k+"source_plan");
const checks=[];const ck=(id,pass,details={})=>{checks.push({id,status:pass?"PASS":"FAIL",...details});if(!pass){store(k+"core_checks",checks);throw Error(id);}};
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
ck("accepted-map-full-622",Object.keys(map).length===622);ck("complete-records-102",Object.keys(dep.records).length===102);
for(const [name,r]of Object.entries(dep.records))ck("original-record:"+name,eq(r,map[name]),{module:name});
const targetMap=Object.fromEntries(desc.targets.map(t=>[t.module,t])),closure={};
for(let i=0;i<desc.target_order.length;i++){const name=desc.target_order[i],accepted=new Set(),pending=new Set(),seen=new Set();
 function walk(n){if(seen.has(n))return;seen.add(n);const tr=targetMap[n];
  if(tr){if(n!==name){ck("earlier-pending:"+name+":"+n,desc.target_order.indexOf(n)<i);pending.add(n);}for(const x of tr.imports)walk(x);return;}
  if(!n.startsWith("P196."))return;ck("closure-supplier:"+name+":"+n,!!dep.records[n]);accepted.add(n);for(const x of dep.records[n].imports)walk(x);
 }walk(name);closure[name]={accepted:[...accepted].sort(),pending_internal:[...pending].sort()};
 ck("closure-102:"+name,accepted.size===102);ck("descriptor-closure:"+name,eq([...accepted].sort(),desc.targets[i].required_project_dependency_names.slice().sort()));
 ck("plan-target-identity:"+name,eq(sp.modules[name],Object.fromEntries(Object.entries(desc.targets[i]).filter(([key])=>Object.hasOwn(sp.modules[name],key)))));
}
const currentSources={[desc.target_order[0]]:load(k+"current_phase11_source_raw"),[desc.target_order[1]]:load(k+"carry_source_raw"),[desc.target_order[2]]:load(k+"sixth_source_raw")},publicTypes=[];
for(const old of load(k+"baseline_obj_SOURCE_API.json").public_type_excerpts){const target=desc.targets.find(t=>t.endpoints.includes(old.endpoint));ck("endpoint-target:"+old.endpoint,!!target);const raw=currentSources[target.module],start=raw.indexOf(old.text);
 ck("public-type-byte-exact:"+old.endpoint,start>=0&&raw.indexOf(old.text,start+1)<0);const pin=G.textPin(old.text);ck("public-type-pin:"+old.endpoint,eq(pin,old.pin));
 publicTypes.push({...old,source:{git_blob:target.git_blob,sha256:target.sha256,bytes:target.bytes},start_utf16:start,end_utf16:start+old.text.length,text:old.text,pin});
}
for(const t of desc.targets){const raw=currentSources[t.module],actual=G.textPin(raw);ck("current-source:"+t.module,actual.git_blob===t.git_blob&&actual.sha256===t.sha256&&actual.bytes===t.bytes);
 const imports=[...raw.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));ck("imports:"+t.module,eq(imports,t.imports));
 const ns=t.module.replace(/^P196\./,"");ck("namespace:"+t.module,raw.includes("namespace "+ns));
 const prints=[...raw.matchAll(/^#print\s+axioms\s+([^\s]+)/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);ck("prints:"+t.module,eq(prints,t.endpoints));
 ck("source-limits:"+t.module,t.options.every(o=>raw.includes(o)));
}
for(const f of load(k+"baseline_obj_FUNCTION_BINDINGS.json").functions){const pin=load(k+"baseline_packet").controls.unchanged_helpers[f.helper],raw=load("fa_text_"+pin.git_blob);
 ck("helper-whole:"+f.helper,!!raw&&G.textPin(raw).git_blob===pin.git_blob);const span=raw.slice(f.start_utf16,f.end_utf16),actual=G.textPin(span);
 ck("function:"+f.helper+"."+f.name,actual.git_blob===f.git_blob&&actual.sha256===f.sha256&&actual.bytes===f.bytes);
}
store(k+"core_checks",checks);store(k+"derived_closure",closure);store(k+"public_types",publicTypes);store(k+"current_sources",currentSources);
return{checks:checks.length,all_pass:true,complete_original_records:Object.keys(dep.records).length,source_headers:publicTypes.length,functions:65,closure_summary:Object.fromEntries(Object.entries(closure).map(([n,v])=>[n,{accepted:v.accepted.length,pending_internal:v.pending_internal.length}]))};
});

const finalControlAudit = (function(k){
const G=eval(load("RootRecoveryGitUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource")),p=load(k+"plan"),old=load(k+"baseline_obj_source/wrapper_plan.json"),root=load(k+"final_source_custody"),r=load(k+"root_source_custody"),cfg=load(k+"controls_config");
const checks=[...load(k+"core_checks"),...load(k+"draft_control_checks").filter(c=>c.id!=="static-stage-pending-root-only")],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function ck(id,pass,details={}){checks.push({id,status:pass?"PASS":"FAIL",...details});if(!pass){store(k+"final_checks_rows",checks);throw Error(id);}}
ck("final-source-approval-root",eq(p.scope.source_custody_publication,{commit:root.publication,tree:root.tree,root:root.report}));
ck("final-source-approval-status",p.scope.source_custody_review.status===r.status&&r.status==="PASS_ACTUAL_SOURCE_CUSTODY_NATIVE_PROOF_PENDING");
ck("final-source-approval-counts",p.scope.source_custody_review.root_bindings===28&&p.scope.source_custody_review.independent_source_checks===960);
ck("binding-frozen-ready",p.binding_status==="FROZEN_READY"&&p.pending_bindings.length===0);
ck("candidate-parent-exact",load(k+"parent_commit").sha===root.publication&&load(k+"parent_commit").tree.sha===root.tree);
ck("root-source-plan-bound",eq(r.observed_source.source_plan,{...load(k+"source_plan_pin"),path:p.proof.plan_path}));
ck("root-source-commit-tree-bound",r.observed_source.source_commit===p.proof.source_commit&&r.observed_source.source_tree===p.proof.source_tree);
ck("root-bundle-bound",r.observed_source.bundle.sha256===p.proof.source_bundle.sha256&&r.observed_source.bundle.bytes===p.proof.source_bundle.bytes&&r.observed_source.bundle.path===p.proof.source_bundle.path);
ck("root-native-scope",eq(r.native_scope.target_order,p.proof.target_order)&&eq(r.native_scope.endpoint_counts,[3,6,1])&&r.native_scope.modules===3&&r.native_scope.endpoints===10);
ck("root-original-input",eq(r.accepted_input,p.accepted_input));
ck("root-original102-descriptor",eq(r.complete_original_dependency_records,p.scope.complete_original102));
ck("root-producer-binding",p.scope.original_preparation.head===r.observed_source.preparation_head&&p.scope.original_preparation.run===r.observed_source.preparation_run&&p.scope.original_preparation.job===r.observed_source.preparation_job);
ck("root-collector-binding",p.scope.original_artifact_publication.publisher_head===r.observed_source.collector_head&&p.scope.original_artifact_publication.publisher_run_id===r.observed_source.collector_run&&p.scope.original_artifact_publication.publisher_job_id===r.observed_source.collector_job);
ck("root-original-collector-receipt",eq(p.scope.original_artifact_publication.original_publication_receipt,r.observed_source.original_receipt));
ck("root-original-freeze-receipt",p.scope.original_freeze_receipt.git_blob===r.observed_source.freeze_receipt.git_blob);
ck("root-source-peer-binding",r.genuine_independent_peer.git_blob===load(k+"actual_source_independent_review_pin").git_blob);
ck("only29-JSON-groups",load(k+"INVERSES").wrapper_plan.groups.length===29);
ck("only5-workflow-groups",load(k+"INVERSES").workflow.groups.length===5);
ck("whole-control-inverses",load(k+"INVERSES").wrapper_plan.forward_whole_exact&&load(k+"INVERSES").wrapper_plan.reverse_whole_exact&&load(k+"INVERSES").workflow.forward_whole_exact&&load(k+"INVERSES").workflow.reverse_whole_exact);
ck("whole-limits-still-identical",eq(p.limits,old.limits));
ck("whole-transport-still-identical",eq(p.intake_transport,old.intake_transport));
ck("workflow-current-plan-sha",load(k+"workflow_raw").includes("WRAPPER_PLAN_SHA256: '"+load(k+"plan_pin").sha256+"'"));
ck("workflow-current-branch",load(k+"workflow_raw").includes("refs/heads/"+cfg.branch));
ck("workflow-no-prior-native-identity",!load(k+"workflow_raw").includes("phase-eleven-carry-sixth03")&&!load(k+"workflow_raw").includes("phase_eleven_carry_sixth03"));
ck("API-exact-target-order",eq(load(k+"API").target_order,p.proof.target_order));
ck("API-exact-source-files",eq(load(k+"API").source_files,p.scope.mathematical_sources));
ck("API-root-custody",load(k+"API").actual_source_custody.report.git_blob===root.report.git_blob);
ck("all-native-result-fields-null-final",Object.values(p.scope.actual_native_result).every(v=>v===null));
ck("current-Phase11-only-source-change",eq(p.scope.mathematical_sources.slice(1),old.scope.mathematical_sources.slice(1))&&p.scope.mathematical_sources[0].git_blob==="b4bb49b858f86cdf50cf86d999e74868ae1408d7");
for(const b of load(k+"SPARSE_BINDINGS").paths)ck("sparse-metadata:"+b.path,!!b.expected.git_blob&&b.expected.mode==="100644"&&b.expected.type==="blob");
for(const n of load(k+"DEPLOYED_TREE_BINDINGS").complete_nodes)ck("complete-tree-hash:"+n.sha,G.treeHash(n.tree)===n.sha&&!n.truncated);
const audit={schema:"e8-phase-eleven-carry-sixth04-native-static-checks-v1",status:"ALL_SOURCE_CONTROL_SCOPE_AND_INPUT_CHECKS_PASS_NOT_INVOKED",check_count:checks.length,passed:checks.filter(c=>c.status==="PASS").length,failed:checks.filter(c=>c.status!=="PASS").length,source_plan:load(k+"source_plan_pin"),wrapper_plan:load(k+"plan_pin"),workflow:load(k+"workflow_pin"),source_root:root.report,baseline:cfg.executed_baseline,checks,actions:{helper_execution:0,compiler:0,checker:0,original_API:0,opaque_body_reads:0,ref_mutations:0,native_activation:0},new_mathematical_acceptance:0};
store(k+"STATIC_CHECKS",audit);store(k+"STATIC_CHECKS_raw",JSON.stringify(H.canon(audit),null,2)+"\n");store(k+"STATIC_CHECKS_pin",G.textPin(load(k+"STATIC_CHECKS_raw")));
return{check_count:audit.check_count,passed:audit.passed,failed:audit.failed,checks:load(k+"STATIC_CHECKS_pin")};
});

const exactJSONDifference = (function(oldObj,newObj){
 const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),groups=[];
 const atomic=new Set(["scope.source_staging","scope.mathematical_sources","scope.source_custody_publication","scope.original_preparation","scope.original_source_control_review","scope.original_artifact_publication","scope.original_freeze_receipt","scope.prepared_source_plan","scope.source_custody_review","scope.prior_executed_native03","scope.mathematical_source_reviews.phase11_cellwise_arithmetic","proof.source_bundle"]);
 function walk(a,b,path){if(same(a,b))return;const both=a!==null&&b!==null&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b);
  if(both&&!atomic.has(path.join("."))){for(const key of [...new Set([...Object.keys(a),...Object.keys(b)])]){const ae=Object.hasOwn(a,key),be=Object.hasOwn(b,key);if(!ae||!be){groups.push({path:[...path,key],old_exists:ae,new_exists:be,old:ae?copy(a[key]):null,new:be?copy(b[key]):null});}else walk(a[key],b[key],[...path,key]);}}
  else groups.push({path,old_exists:true,new_exists:true,old:copy(a),new:copy(b)});
 }walk(oldObj,newObj,[]);return groups;
});
