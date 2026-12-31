return async function(H,evidenceRaw,resolve,mode){
"use strict";
const E=JSON.parse(evidenceRaw),checks=[],receipts=[];
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
function need(v,label){checks.push({label,pass:!!v});if(!v)throw Error("AGGREGATE_REVIEW:"+label);}
function authenticate(raw,p,label){need(typeof raw==="string"&&pinEq(H.pin(raw),p),"whole:"+label);receipts.push({role:label,identity:p});return raw;}
async function body(p,role){return authenticate(await resolve(p,role),p,role);}
async function input(role){need(Object.hasOwn(E.inputs,role),"input-role:"+role);return body(E.inputs[role],role);}
const expectedRoles=["physical","native","controls","English-tools","English-0","English-10","English-20","English-25","moves-0","moves-21","moves-42","moves-63"];
need(E.schema==="p196.db30.independent-overlay-complete-review-evidence.v1","exact-evidence-schema");
need(eq(E.components.map(x=>x.role),expectedRoles),"exact-twelve-component-domain");
need(E.selected.commit==="db30c70e24ee37d7d373272199fc3a30a187146a"&&E.selected.tree==="ba26844a8f4accf6c8e9c3dbc26e75fbb4110d18","exact-db30-tree");
need(eq(E.selected.parents,["204a72c10ad0113409cc6101313368a4db71d7f7","2887edc6d45503a3f21b3405fc1b796bd5f34a7e","012e41c729fff648f3c922a527fa4a77b5ccb566"]),"exact-ordered-parents");
need(E.selected.files===107261&&eq(E.selected.delta,{R:84,M:106,A:2,D:0}),"exact-selected-counts");
need(E.authorship.reviewer==="/root/union_lean_inputs"&&E.authorship.overlay_author==="/root"&&E.authorship.disclosed_reviewer_authorship.length===3,"authorship-and-distinct-scope-disclosed");
need(eq(E.bootstrap.map(x=>x.role),["hash-factory","git-tree"]),"bootstrap-domain");
for(const b of E.bootstrap)authenticate(b.complete_utf8,b.identity,"bootstrap/"+b.role);
const T=new Function(E.bootstrap[1].complete_utf8)();
const runMode=mode||"check";
if(runMode!=="check"){
 const wanted=runMode.startsWith("replay-content:")?runMode.slice("replay-content:".length):runMode==="replay-physical"?"physical":runMode==="replay-native"?"native":null;
 const component=E.components.find(x=>x.role===wanted);
 need(!!component,"replay-component-selected");
 const checkerRaw=await body(component.checker,"checker/"+wanted);
 let result;
 if(wanted==="physical"){
  const R={};for(const k of ["source","actual","providers","native_source","native_actual","semantic","English","controls"])R[k]=await input(k);
  result=JSON.stringify(new Function(checkerRaw)()(H,T,R),null,2)+"\n";
 }else if(wanted==="native"){
  const R={};for(const k of ["source53","source11","selected","native","root"])R[k]=await input("native_input_"+k);
  result=JSON.stringify(new Function(checkerRaw)()(H,R),null,2)+"\n";
 }else{
  const R={};for(const k of ["controls","English","semantic","builder","catalog","coverage"])R[k]=await input(k);
  result=await new Function(checkerRaw)()(H,R,(p,r)=>body(p,"component/"+r),component.domain.phase,{start:component.domain.start,count:component.domain.count},null);
 }
 need(pinEq(H.pin(result),component.result),"exact-full-component-replay");
 return result;
}
const results={};let total=0,contentTotal=0,wholeBytes=0;
for(const component of E.components){
 const raw=await body(component.result,"result/"+component.role),o=JSON.parse(raw);
 const n=o.conditions===undefined?o.counts.conditions:o.conditions;
 need(Number.isSafeInteger(n)&&n===component.conditions&&o.checks.length===n&&o.checks.every(x=>x.pass===true),"complete-true-checks:"+component.role);
 total+=n;results[component.role]=o;
 if(component.domain){
  need(eq(o.domain,component.domain)&&eq(o.counts,component.counts),"exact-domain-counts:"+component.role);
  need(o.status==="PASS_SOURCE_ONLY"&&o.counts.records===o.records.length,"source-record-domain:"+component.role);
  need(o.scope.Python_execution===false&&o.scope.native_execution===false&&o.scope.formal_acceptance===false&&o.scope.ref_update===false&&o.scope.original_endpoint_requests===0,"source-only-no-runtime-credit:"+component.role);
  for(const k of ["controls","English","semantic","builder","catalog","coverage"])need(pinEq(o.inputs[k],E.inputs[k]),"same-input:"+component.role+":"+k);
  contentTotal+=n;wholeBytes+=o.counts.whole_received_bytes;
 }
}
need(total===10237&&contentTotal===2129&&wholeBytes===34058767,"exact-overlapping-component-totals");
need(E.completed_independent_scopes.total_overlapping_conditions===total&&E.completed_independent_scopes.content_conditions===contentTotal,"evidence-total-join");
const P=results.physical,N=results.native;
need(P.status==="PASS_EXACT_PHYSICAL_DELTA_ONLY"&&P.conditions===6449&&eq(P.counts,{files:107261,A:2,M:106,R:84,D:0}),"physical-result-scope");
need(P.fresh_actual_directories===156&&P.reused_native_provider_bodies===94&&P.unmodified_frontier_subtrees===669,"actual-provider-reuse-boundary");
need(P.current_native_acceptance===false&&P.full_suite_acceptance===false&&P.refs_updated===false,"physical-result-no-runtime-claims");
need(N.status==="PASS_SOURCE_CORRESPONDENCE_ONLY"&&N.conditions===1659&&N.pairs.length===64&&new Set(N.pairs.map(x=>x.path)).size===64,"native-64-exact-pair-domain");
need(Object.values(N.edit_counts).reduce((a,b)=>a+b,0)===208&&N.public_signature_records===101,"native-edit-signature-counts");
need(N.pairs.every(x=>x.whole_inverse===true&&x.imports_literal===true)&&N.compiler_invoked===false&&N.kernel_invoked===false&&N.axiom_audit_invoked===false&&N.formal_type_equivalence_execution===false&&N.no_inherited_native_credit===true,"native-source-only-inverse-and-freshness");
need(pinEq(N.Root_review_reused.identity,E.inputs.native_input_root),"exact-Root-native-review-reuse");
const S=JSON.parse(await input("source")),C=JSON.parse(await input("controls")),EN=JSON.parse(await input("English")),SM=JSON.parse(await input("semantic"));
need(S.plan.root_after===E.selected.tree&&eq(S.final_counts,P.counts),"selected-whole-source-root-counts");
need(S.plan.subtrees.length===1&&S.plan.subtrees[0].after===E.selected.active_Lean_tree,"selected-literal-native-subtree");
const CR=results.controls.records;
need(CR.length===9&&C.rows.length===9&&CR.reduce((n,x)=>n+x.spans,0)===28,"nine-control-pairs-28-spans");
for(let i=0;i<9;i++)need(CR[i].role===C.rows[i].role&&pinEq(CR[i].before,C.rows[i].before)&&pinEq(CR[i].after,C.rows[i].after)&&CR[i].whole_forward_inverse===true,"control-pair:"+i);
const BT=CR.find(x=>x.role==="binding-tests-after");
need(BT&&BT.test_methods.before.length===62&&BT.test_methods.after.length===74&&BT.test_methods.changed.length===0,"old62-literal-current74-domain");
const ET=results["English-tools"].records;
need(ET.length===2&&ET.reduce((n,x)=>n+x.spans,0)===2,"two-English-tool-pairs-spans");
for(let i=0;i<2;i++)need(ET[i].path===EN.tool_changes[i].path&&pinEq(ET[i].before,EN.tool_changes[i].before)&&pinEq(ET[i].after,EN.tool_changes[i].after)&&ET[i].whole_forward_inverse===true,"English-tool-pair:"+i);
need(ET.find(x=>x.path==="tools/test_catalog_documentation_language.py").new_methods.length===4,"four-meaningful-catalog-regressions");
function collect(prefix,expectedTotal){
 const rows=E.components.filter(x=>x.domain&&x.domain.phase===prefix),out=[];let at=0;
 for(const row of rows){need(row.domain.start===at&&row.domain.total===expectedTotal&&row.domain.count===results[row.role].records.length,"complete-contiguous-range:"+row.role);at+=row.domain.count;out.push(...results[row.role].records);}
 need(at===expectedTotal,"complete-range-domain:"+prefix);return out;
}
const english=collect("English",34);
need(EN.rows.length===34&&english.filter(x=>x.before.git_blob!==x.after.git_blob).length===33&&english.reduce((n,x)=>n+x.spans,0)===40,"34-pairs-33-changes-40-spans");
for(let i=0;i<34;i++){
 const a=english[i],b=EN.rows[i];
 need(a.index===b.index&&a.path===b.path&&a.source_path===b.source_path&&pinEq(a.source,b.source)&&pinEq(a.before,b.before)&&pinEq(a.after,b.after),"exact-English-source-pair:"+i);
 need(a.whole_forward_inverse===true&&a.source_lines===a.display_lines&&a.source_lines===a.body_lines&&a.all_body_lines_located===true&&a.qualified_JS_model===true&&a.Python_execution===false,"English-body-coordinate-and-qualified-model:"+i);
}
need(english.some(x=>x.index===191&&x.before.git_blob===x.after.git_blob&&x.source_lines===94),"row191-literal-final-empty-line");
need(EN.scripts.length===2&&EN.scripts.every(x=>x.mode==="100644"&&pinEq(H.pin(x.complete_utf8),x.identity)),"two-whole-literal-extracted-scripts");
const moved=collect("moves",84),semanticMoves=SM.rows.filter(x=>x.operation==="R");
need(SM.rows.length===120&&semanticMoves.length===84&&moved.reduce((n,x)=>n+x.identity.bytes,0)===8044208,"84-whole-moved-bodies-and36-keeps");
for(let i=0;i<84;i++){
 const a=moved[i],b=semanticMoves[i];
 need(a.old_path===b.old_path&&a.new_path===b.new_path&&a.mode===b.mode&&a.type===b.type&&pinEq(a.identity,b.identity),"exact-moved-body-route:"+i);
 need(a.whole_body_read===true&&a.body_unchanged===true&&a.status_transfer===false&&a.compiled_credit===false&&!a.new_path.startsWith("lean/"),"move-preserves-byte-status-boundary:"+i);
}
const summaryRaw=await input("runtime_summary"),summary=JSON.parse(summaryRaw),custody=JSON.parse(await input("runtime_custody")),log=await input("runtime_log");
need(summary.run===53026695068&&summary.job===164192841721&&summary.status==="PASS"&&summary.target.commit==="a3658ef9a67605a6f5bcee4fc5951a244b28eae6","exact-later-unfiltered-unittest-provider");
const markerLines=log.split("\n").filter(x=>x.includes("P196_PUBLIC_MAINTENANCE_RESULT "));
need(markerLines.length===1,"one-complete-runtime-marker");
const marker=JSON.parse(markerLines[0].slice(markerLines[0].indexOf("P196_PUBLIC_MAINTENANCE_RESULT ")+"P196_PUBLIC_MAINTENANCE_RESULT ".length));
need(eq(marker,summary.observed_result)&&marker.status==="PASS_SELECTED_PUBLIC_COMMANDS"&&marker.commands===10&&eq(marker.changed_paths,[])&&eq(marker.failures,[]),"whole-runtime-marker-exact-summary");
need(marker.checked_tree==="2c58a3ed27145f6168bcfec20443aed220bc838e"&&marker.native_acceptance===null&&marker.remote_writes===0&&marker.main_publication===false,"runtime-target-and-limited-scope");
const phaseLines=[];for(const line of log.split("\n")){const at=line.indexOf("{");if(at<0)continue;try{const o=JSON.parse(line.slice(at));if(typeof o.phase==="string"&&Object.hasOwn(o,"cleanup_complete"))phaseLines.push(o);}catch{}}
need(phaseLines.length===10&&eq(phaseLines,summary.all_ten_phase_summaries),"all-ten-complete-phase-lines");
need(phaseLines.every(x=>x.status==="PASS"&&x.exit_code===0&&x.cleanup_complete===true&&x.stream_complete===true),"all-ten-exit-cleanup-stream-success");
need(phaseLines.find(x=>x.phase==="005-repository-unittest-discovery").seconds===43.244&&summary.whole_runtime_report_downloaded===false,"actual-unittest-duration-artifact-limit");
need(custody.run===summary.run&&custody.job===summary.job&&custody.LOG_requests===1&&custody.ZIP_requests===0&&pinEq(custody.LOG,E.inputs.runtime_log)&&pinEq(custody.summary,H.pin(summaryRaw))&&eq(custody.source_changed_paths,[]),"exact-owner-log-custody-no-reacquisition");
const failure=await input("maintenance_log");
need(failure.includes("KeyError: '6851b005884934ffde01ee5fe33cd9c1d48c751e'")&&failure.includes("read_prior_addition")&&failure.includes("006-derive"),"actual-maintenance-failure-remains-explicit");
need(E.runtime_history.original_db30.status==="FAILED"&&E.runtime_history.original_db30.errors===20&&E.runtime_history.successor_maintenance.status==="FAILED_PHASE_006_DERIVE","both-original-failures-retained");
need(E.runtime_history.prior_addition_repair.actual_78_outcomes===null&&E.runtime_history.prior_addition_repair.reviewer_authored===true,"separate-authored78-repair-no-runtime-credit");
need(E.limits.new_original_endpoint_requests===0&&E.limits.ref_mutations===0&&E.limits.compiler_invoked===false&&E.limits.kernel_invoked===false&&E.limits.axiom_audit_invoked===false&&E.limits.Python_invoked_by_reviewer===false&&E.limits.complete_public_maintenance_acceptance===false&&E.limits.native_acceptance===false&&E.limits.production_authority===false&&E.limits.raw_preservation_map_overwritten===false,"complete-review-limitations");
return JSON.stringify({schema:"p196.db30.independent-overlay-aggregate-check.v1",status:"PASS_SOURCE_AND_ACTUAL_SCOPE",evidence:H.pin(evidenceRaw),conditions:checks.length,checks,whole_receipts:receipts,completed_component_conditions:{physical:6449,native_source:1659,content:2129,total_overlapping:10237},domains:{physical_files:107261,literal_moves:84,English_pairs:34,English_changes:33,control_pairs:9,native_pairs:64,native_edits:208,public_signature_records:101},runtime:{original_db30:"FAILED_20_FIXTURE_SETUP_ERRORS",successor_a365_unfiltered_tests:"PASS_EXACT_LOG_SCOPE",successor_maintenance:"FAILED_PHASE006",new78:"PENDING"},scope:{aggregate_authentication_of_completed_reviews:true,all_original_component_predicates_rerun_in_this_mode:false,full_component_replay_modes_available:true,new_original_endpoint_requests:0,native_acceptance:false,complete_maintenance_acceptance:false,production_authority:false,ref_updates:false}},null,2)+"\n";
};