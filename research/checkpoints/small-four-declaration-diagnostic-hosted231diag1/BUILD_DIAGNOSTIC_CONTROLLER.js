function buildDiagnosticControllers(base, wb, target, policy, markerRecords, capture, leaf, finalizer, helper, H) {
const py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):Array.isArray(v)?"["+v.map(py).join(", ")+"]":typeof v==="object"?"{"+Object.entries(v).map(([k,z])=>JSON.stringify(k)+": "+py(z)).join(", ")+"}":JSON.stringify(v);
let s=base,w=wb;const rp=[],wp=[];
function change(which,id,before,after,count=1){
 let body=which==="runner"?s:w;
 if(body.split(before).length-1!==count)throw Error(id+" expected "+count+" got "+(body.split(before).length-1));
 body=body.split(before).join(after);
 (which==="runner"?rp:wp).push({id,occurrences:count,before,after});
 if(which==="runner")s=body;else w=body;
}
const oldTarget=base.match(/^TARGETS = .+$/m)[0];
change("runner","diagnostic_purpose_docstring",base.split("\n")[1],'"""Disabled231diag1: one strict marked-source compile; no replay, literal audit or component admission."""');
change("runner","fresh_packet_scope",'PACKET = "research/checkpoints/small-four-finite-high-exit-core-hosted231"','PACKET = "research/checkpoints/small-four-declaration-diagnostic-hosted231diag1"');
change("runner","instrumented_source_and_policy",oldTarget,"TARGETS = "+py([target])+"\nDIAGNOSTIC_POLICY = "+py(policy)+"\nDIAGNOSTIC_MARKER_RECORDS = "+py(markerRecords));
change("runner","diagnostic_report_identity",'"schema": "p196-small-four-finite-high-exit-native231-result-v1", "status": "RUNNING",','"schema": "p196-small-four-declaration-diagnostic231diag1-result-v1", "status": "RUNNING",\n            "diagnostic_policy": DIAGNOSTIC_POLICY,\n            "diagnostic_compile_completed": False,\n            "diagnostic_marker": {"status": "NOT_ATTEMPTED", "capture_attempted": False,\n                                  "hotspot_or_cause_inferred": False},');
change("runner","new_bounded_marker_capture_method","    def execute(self):\n",capture+"    def execute(self):\n");
const leafStart=base.indexOf("        verified_paths = []",base.indexOf("    def execute(")),leafEnd=base.indexOf("    def finalize(");
change("runner","one_compile_only_no_replay_audit_or_prefix",base.slice(leafStart,leafEnd),leaf);
change("runner","zero_admission_finalization",base.slice(base.indexOf("    def finalize("),base.indexOf("def validate_activation(")),finalizer);
change("runner","fresh_diagnostic_activation_status",'"ROOT_APPROVED_SMALL_FOUR_FINITE_HIGH_EXIT_CORE_ACCEPTED_OBJECTS_ONLY", "Activation is disabled")','"ROOT_APPROVED_SMALL_FOUR_DECLARATION_DIAGNOSTIC_ONLY_ZERO_ADMISSION", "Activation is disabled")\n    require(activation.get("diagnostic_policy") == DIAGNOSTIC_POLICY,\n            "Diagnostic compile-only/zero-admission policy changed")');
const oldHelper=base.slice(base.indexOf("def emit_public_admitted_evidence("),base.indexOf("def main("));
if(H.fingerprint(oldHelper).bytes!==16807)throw Error("old helper span");
change("runner","approved_zero_admitted_full_receipt_helper",oldHelper,helper);
change("runner","final_diagnostic_error_wording",'"Final input binding rejected complete component admission"','"Diagnostic completion or final input binding failed; component admission remains forbidden"');
change("workflow","workflow_title","P196 sole small four finite high exit with admitted228 reuse","P196 bounded231 declaration diagnostic only zero admission");
change("workflow","fresh_scope_paths","research/checkpoints/small-four-finite-high-exit-core-hosted231","research/checkpoints/small-four-declaration-diagnostic-hosted231diag1",2);
change("workflow","fresh_concurrency","p196-small-four-finite-high-exit-core-single-root-custody","p196-small-four-declaration-diagnostic231diag1-single-root-custody");
change("workflow","diagnostic_step_title","Verify the exact activated runner and the sole small four finite high exit core","Run one exact activated source diagnostic with zero admission");
change("workflow","fresh_work_directory","p196-small-four-finite-high-exit-core-hosted","p196-small-four-declaration-diagnostic231diag1-hosted",2);
change("workflow","runner_exact_hash",H.fingerprint(base).sha256,H.fingerprint(s).sha256,2);
change("workflow","new_workflow_identity",".github/workflows/p196-small-four-finite-high-exit-core.yml",".github/workflows/p196-small-four-declaration-diagnostic231diag1.yml");
const artifactLine=wb.split("\n").find(x=>x.startsWith("          name: p196-small-four-finite-high-exit-core-native-"));
change("workflow","diagnostic_artifact_name",artifactLine,artifactLine.replace("p196-small-four-finite-high-exit-core-native-","p196-small-four-declaration-diagnostic231diag1-"));
const delta={schema:"p196-231diag1-exact-controller-delta-v1",baseline_runner:H.fingerprint(base),current_runner:H.fingerprint(s),baseline_workflow:H.fingerprint(wb),current_workflow:H.fingerprint(w),runner_groups:rp,workflow_groups:wp,qualified_changes:"Compile-only diagnostic selection, bounded marker custody, forced zero admission, exact previously approved zero-admitted receipt helper, fresh scope and current disabled authority. Resource/stage/cleanup/provider/parser/bootstrap functions unchanged.",native_execution:false};
for(const [body,groups,expected] of [[s,rp,base],[w,wp,wb]]){let z=body;for(const p of [...groups].reverse()){if(z.split(p.after).length-1!==p.occurrences)throw Error("inverse "+p.id);z=z.split(p.after).join(p.before);}if(z!==expected)throw Error("inverse mismatch");}
return {runner:s,workflow:w,delta};
}
