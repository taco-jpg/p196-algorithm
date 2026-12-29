function reviewCurrent233(F,X,H) {
  const rows=[];
  const canon=v=>JSON.stringify(v===undefined?null:Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])):v);
  const eq=(a,b)=>canon(a)===canon(b);
  const ck=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const pin=(t,p)=>typeof t==="string"&&["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(t)[k]===p[k]);
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const J=p=>JSON.parse(F[p]);
  const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"];
  const B=X.baseline;
  ck("current172_members",Object.keys(F).length===172&&X.index.members.length===172&&new Set(X.index.members.map(r=>r.path)).size===172);
  for(const row of X.index.members) ck("member:"+row.path,pin(F[row.path],row),{origin:row.origin.kind,bytes:row.bytes,git:row.git_blob_sha1});
  ck("member_origins_distinguished",X.index.members.filter(r=>r.origin.kind==="standalone_blob").length===30&&X.index.members.filter(r=>r.origin.kind==="carrier_member").length===142);
  ck("readback172_exact",X.readback.body_count===172&&X.readback.members.length===172&&X.readback.members.every(r=>pin(F[r.path],r)&&r.whole_text_recovered===true));
  const BM=J("BASELINE233_BODY_MAP.json");
  ck("baseline103_map",BM.body_count===103&&Object.keys(BM.map).length===103&&Object.keys(B.files).length===103);
  for(const [p,q] of Object.entries(BM.map)) ck("retained_baseline:"+p,F[q]===B.files[p]);
  for(const [label,p] of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]])
    ck("actual_head_"+label,X.actual[label].whole===true&&X.actual[label].text===B.files[p]&&pin(X.actual[label].text,X.actual[label].pin));
  ck("actual_head_activation",X.actual.activation.whole===true&&X.actual.activation.text===F["reference/actual233/ACTIVATION.json"]&&pin(X.actual.activation.text,X.actual.activation.pin));
  ck("actual_head_identity",Object.values(X.actual).every(r=>r.commit==="cd31ba0129f19ae26045630b5d9ba45247ee63a5"));
  const D=J("EXACT_CONTROLLER_DELTA.json");
  ck("six_eight_controller_groups",D.runner_groups.length===6&&D.workflow_groups.length===8);
  function inverse(label,before,after,groups) {
    let f=before,r=after;
    for(const g of groups){const n=f.split(g.before).length-1;ck(label+"_forward_group:"+g.id,n===g.occurrences,{count:n,expected:g.occurrences});f=f.split(g.before).join(g.after);}
    for(const g of [...groups].reverse()){const n=r.split(g.after).length-1;ck(label+"_inverse_group:"+g.id,n===g.occurrences,{count:n,expected:g.occurrences});r=r.split(g.after).join(g.before);}
    ck(label+"_whole_forward",f===after);ck(label+"_whole_inverse",r===before);
  }
  inverse("runner",B.files["HOSTED_RUNNER.py"],R,D.runner_groups);
  inverse("workflow",B.files["HOSTED_WORKFLOW.yml.txt"],W,D.workflow_groups);
  ck("controller_declared_pins",pin(R,D.current_runner)&&pin(W,D.current_workflow)&&pin(B.files["HOSTED_RUNNER.py"],D.baseline_runner)&&pin(B.files["HOSTED_WORKFLOW.yml.txt"],D.baseline_workflow));
  const MD=J("EXACT_METADATA_DELTA.json");
  ck("eight_docs_322_ops",MD.documents.length===8&&MD.documents.reduce((s,d)=>s+d.operations.length,0)===322);
  const clone=v=>JSON.parse(JSON.stringify(v));
  function slot(o,path){let p=o;for(const k of path.slice(0,-1)){if(!p||typeof p!=="object"||!own(p,k))throw Error("Missing parent "+path.join("/"));p=p[k];}return [p,path[path.length-1]];}
  function operation(o,op,reverse) {
    const [p,k]=slot(o,op.path),expectPresent=reverse?op.new_present:op.old_present,expect=reverse?op.after:op.before;
    const good=own(p,k)===expectPresent&&(!expectPresent||eq(p[k],expect));
    const set=reverse?op.old_present:op.new_present,val=reverse?op.before:op.after;
    if(set)p[k]=clone(val);else delete p[k];
    return good;
  }
  for(const d of MD.documents){
    ck("metadata_preimage:"+d.path,d.exact_text_before===B.files[d.path]&&pin(d.exact_text_before,d.baseline));
    ck("metadata_postimage:"+d.path,d.exact_text_after===F[d.path]&&pin(d.exact_text_after,d.current));
    let f=JSON.parse(d.exact_text_before),r=JSON.parse(d.exact_text_after);
    const fgood=d.operations.map(op=>operation(f,op,false));
    const rgood=[...d.operations].reverse().map(op=>operation(r,op,true)).reverse();
    d.operations.forEach((op,i)=>ck("metadata_op:"+d.path+":"+i,fgood[i]&&rgood[i],{path:op.path,old_present:op.old_present,new_present:op.new_present}));
    ck("metadata_forward:"+d.path,eq(f,JSON.parse(d.exact_text_after)));
    ck("metadata_inverse:"+d.path,eq(r,JSON.parse(d.exact_text_before)));
  }
  const I=J("INPUT_BINDINGS.json"),A=J("ACTIVATION.TEMPLATE.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),M=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),Q=J("QUERY_INVENTORY.json"),SA=J("CURRENT_SOURCE_AUTHORITY.json");
  ck("47_input_bindings",Object.keys(I.pins).length===47&&eq(Object.keys(I.pins).sort(),Object.keys(I.pin_paths).sort()));
  for(const [k,p] of Object.entries(I.pin_paths))ck("input:"+k,pin(F[p],I.pins[k]),{path:p});
  const ts=R.match(/^TARGETS = (.*)$/m),sp=R.match(/^SELECTED_PROVIDERS = (.*)$/m);
  const T=JSON.parse(ts[1]),P=JSON.parse(sp[1]);
  ck("sole_target",T.length===1&&T[0].module==="OneEightLow111SmallThreeTripleNineExit"&&eq(A.target_order,T.map(t=>t.module))&&A.maximum_new_targets===1&&eq(M.target_order,A.target_order));
  const t=T[0],oldT=JSON.parse(B.files["HOSTED_RUNNER.py"].match(/^TARGETS = (.*)$/m)[1])[0];
  const source=F[I.pin_paths.source],audit=F[I.pin_paths.full_literal_audit];
  ck("current_source_pin",pin(source,SA.source)&&eq(t.source_pin,[SA.source.bytes,SA.source.sha256])&&t.source_git_sha1===SA.source.git_blob_sha1&&SA.source.git_blob_sha1==="7bde3dce4ce6006b026645127ea9054314bd48c3");
  ck("whole_unchanged_audit",audit===B.files[I.pin_paths.full_literal_audit]&&pin(audit,SA.full_literal_audit)&&eq(t.audit_pin,[SA.full_literal_audit.bytes,SA.full_literal_audit.sha256])&&t.audit_git_sha1==="a26828e8ae2eed004c2ffd0274a83239d8b84eca");
  ck("old_source_preserved",pin(F["reference/repair_source_peer/reference/ORIGINAL_SOURCE.lean"],J("ORIGINAL233_FAILURE_CUSTODY.json").original_source)&&oldT.source_git_sha1==="0994566716530685da18544a5446570ba1fc4d30");
  const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\b/.test(l)).map(l=>l.trim());
  const imports=s=>s.split("\n").filter(l=>/^import /.test(l)).map(l=>l.slice(7).trim());
  for(const kind of ["source","audit"]){
    const s=kind==="source"?source:audit;
    ck(kind+"_commands_exact",eq(commands(s),t[kind+"_commands"])&&eq(t[kind+"_commands"],Q[kind+"_commands"])&&eq(t[kind+"_commands"],oldT[kind+"_commands"])&&commands(s).length===6);
    ck(kind+"_imports_exact",eq(imports(s),t[kind+"_imports"])&&eq(t[kind+"_imports"],Q[kind+"_imports"])&&eq(t[kind+"_imports"],oldT[kind+"_imports"]));
    ck(kind+"_ordered_queries_exact",eq(t[kind+"_queries"],Q[kind+"_queries"])&&eq(t[kind+"_queries"],oldT[kind+"_queries"])&&t[kind+"_queries"].length===6&&t[kind+"_queries"].every((r,i)=>r[0]===(i%2?"axioms":"check")));
  }
  ck("three_full_literals_retained",t.literal_declarations===3&&Q.literal_declarations===3&&(audit.match(/^theorem literal_/gm)||[]).length===3&&eq(Q.full_literal_arities,[17,17,17])&&eq(SA.public_arities,[17,17,17])&&eq(SA.full_literal_arities,[17,17,17]));
  ck("sole_228_import",eq(imports(source),["OneEightLow111SmallSurvivorSuccessor"])&&eq(G.direct_imports,imports(source))&&eq(t.source_imports,imports(source)));
  ck("source_peer_full_binding",pin(F[I.pin_paths.source_peer],SA.genuine_current_peer)&&t.source_review_blob===SA.genuine_current_peer.git_blob_sha1&&X.source_peer_publication.text===F[I.pin_paths.source_peer]&&X.source_peer_publication.commit==="40cbfec95c7d2e5dc58f6d40497c80c73cf9d072");
  ck("source_peer_status_reused",SA.current_comparisons===80&&SA.current_assessments===9&&SA.source_suite_rerun===false&&SA.native_authority===false);
  ck("original_author_disclosed",SA.original_mathematical_author==="/root/audit_existing"&&SA.repair_author==="/root"&&SA.current_control_author==="/root/cap_continuation");
  ck("unchanged52_identity_body",F["ACCEPTED_OBJECT_IDENTITIES_52.json"]===B.files["ACCEPTED_OBJECT_IDENTITIES_52.json"]&&ID.objects.length===52&&new Set(ID.objects.map(r=>r.module)).size===52);
  ck("unchanged36_manifest_body",F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===B.files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]&&M.complete===true&&eq(M.unresolved,[])&&M.activation_enabled===false);
  ck("selected36_exact",P.length===36&&new Set(P).size===36&&eq(P,G.topological_order)&&eq(P,I.provider_selection.selected36)&&M.objects.length===36);
  ck("accepted_graph_exact",eq(M.accepted_imports,G.accepted_imports)&&eq(Object.keys(M.accepted_imports).sort(),[...P].sort())&&eq(M.accepted_imports,JSON.parse(B.files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).accepted_imports));
  const ids=Object.fromEntries(ID.objects.map(r=>[r.module,r]));
  for(const row of M.objects){
    const z=ids[row.module];const parts=row.parts;
    ck("provider:"+row.module,P.includes(row.module)&&z&&z.binding_match===true&&z.symlink===false&&z.permissions===420&&z.bytes>0&&row.admission&&["gzip","base64","base64-gzip"].includes(row.encoding)&&parts.length>0&&parts.length<=128&&parts.every(p=>/^[a-f0-9]{40}$/.test(p.commit)&&/^[A-Za-z0-9_.\/-]+$/.test(p.path)&&!p.path.startsWith("/")&&!p.path.split("/").includes("..")&&Number.isInteger(p.bytes)&&p.bytes>0&&/^[a-f0-9]{64}$/.test(p.sha256)&&/^[a-f0-9]{40}$/.test(p.git_blob_sha1)),{bytes:z?.bytes,parts:parts.length,git:z?.git_blob_sha1});
  }
  const seen=new Set(),active=new Set();let acyclic=true;
  function visit(n){if(n==="Std")return;if(active.has(n)){acyclic=false;return;}if(seen.has(n))return;active.add(n);for(const d of M.accepted_imports[n]||[])visit(d);active.delete(n);seen.add(n);}
  for(const n of t.source_imports)visit(n);
  ck("minimal36_reachable",acyclic&&eq([...seen].sort(),[...P].sort())&&!P.includes(t.module));
  ck("topological_provider_order",P.every((n,i)=>M.accepted_imports[n].every(d=>d==="Std"||P.indexOf(d)<i)));
  ck("72_parts_81937768_bytes",M.objects.reduce((s,r)=>s+r.parts.length,0)===72&&P.reduce((s,n)=>s+ids[n].bytes,0)===81937768&&G.encoded_parts===72&&G.total_object_bytes===81937768);
  ck("no_fresh_physical_claim",I.provider_selection.current_physical_presence_claimed===false&&I.provider_selection.provider_compile_replay_allowed===false);
  const joins=[
   ["historical52","len(recorded) == 52 and len({row[\"module\"] for row in recorded}) == 52"],
   ["selected36","len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36"],
   ["carriers36","len(carriers) == 36 and len({row[\"module\"] for row in carriers}) == 36"],
   ["restored36","require(len(self.provider_paths) == 36,"],
   ["finalized36","len(self.report[\"restored_accepted_objects\"]) == 36)"],
   ["authority36","\"mode\": \"EXACT_ACCEPTED_OBJECT_BYTES_ONLY\", \"accepted_modules\": 36"]
  ];
  for(const [k,s]of joins)ck("live_count:"+k,R.includes(s));
  ck("all_metadata_count_joins",eq(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36})&&A.provider_restoration.accepted_modules===36);
  ck("228_pin_and_10_parts",ids.OneEightLow111SmallSurvivorSuccessor.bytes===3894032&&ids.OneEightLow111SmallSurvivorSuccessor.sha256==="bf4f9da537c4e65de60d566fb8633a70af530448c15d05ff05215aa74d7d2039"&&ids.OneEightLow111SmallSurvivorSuccessor.git_blob_sha1==="8d76c4f4321ac00e691d55cea1852d700a9c970e"&&M.objects.find(r=>r.module==="OneEightLow111SmallSurvivorSuccessor").parts.length===10);
  ck("228_whole_receipt_opaque_exact",F["accepted228/LEAN_VERIFICATION.redacted.json"]===B.files["accepted228/LEAN_VERIFICATION.redacted.json"]&&H.fingerprint(F["accepted228/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="e39a14a25507cbeff6f99b6db519852d1269f02d");
  ck("228_admission_and_transport",H.fingerprint(F["accepted228/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5"&&H.fingerprint(F["accepted228/OBJECT_TRANSPORT.json"]).git_blob_sha1==="e7dc5f55a84a9241aa5698bb3278b60227ee8093");
  const span=(s,a,b)=>{const start=s.indexOf(a),end=s.indexOf(b,start);if(start<0||end<0)throw Error("Missing protected span");return s.slice(start,end);};
  for(const [label,a,b]of [
   ["parser","def parse_queries(","class Run:"],
   ["provider_decoder","    def restore_providers(","    def execute("],
   ["stage_engine","    def stage(","    def fetch_source("],
   ["native_execution","    def execute(","    def finalize("],
   ["failure_hook","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],
   ["public_helper","def emit_public_admitted_evidence(","def main():"],
   ["main","def main():",'if __name__ == "__main__":']])
   ck("protected_body:"+label,span(R,a,b)===span(B.files["HOSTED_RUNNER.py"],a,b));
  ck("finalize_only_label",span(R,"    def finalize(","def validate_activation(").replace("PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE","PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE")===span(B.files["HOSTED_RUNNER.py"],"    def finalize(","def validate_activation("));
  ck("activation_only_label",span(R,"def validate_activation(","def emit_leaf_failure_excerpt(").replace("ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE_ACCEPTED_OBJECTS_ONLY")===span(B.files["HOSTED_RUNNER.py"],"def validate_activation(","def emit_leaf_failure_excerpt("));
  ck("strict_three_gates_order",R.indexOf('self.stage(base + "_compile"')<R.indexOf('self.stage(base + "_default_same_object_replay"')&&R.indexOf('self.stage(base + "_default_same_object_replay"')<R.indexOf('self.stage(base + "_full_literal_audit"')&&R.includes('"-DwarningAsError=true", "-DautoImplicit=false"')&&R.includes('require(fingerprint(target) == pin, "New object changed after full literal audit")'));
  ck("allowed_axioms_exact",R.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}'));
  ck("one_component_finalization",R.includes('return len(admitted) == 1')&&R.includes('"PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE" if len(admitted) == 1'));
  const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
  ck("unchanged_resource_metadata",eq(I.resources,limits)&&eq(A.limits,limits)&&I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
  ck("runtime_pins_and_rows",J("STANDARD_LIBRARY_PINS.json").files.length===1471&&F["STANDARD_LIBRARY_PINS.json"]===B.files["STANDARD_LIBRARY_PINS.json"]&&I.runtime.native_runtime_records===5);
  ck("approved_helper_and_hook",H.fingerprint(F["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&H.fingerprint(F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
  ck("hook_before_finalize_helper_after",R.indexOf("emit_leaf_failure_excerpt(run.report, evidence)")<R.indexOf("complete = run.finalize()")&&R.indexOf("complete = run.finalize()")<R.indexOf("emit_public_admitted_evidence(\n                    evidence"));
  ck("fresh_packet_and_workflow",I.proposed_root.endsWith("-repair01")&&W.includes(I.proposed_root+"/ACTIVATION.json")&&W.includes(I.proposed_workflow)&&W.includes("cancel-in-progress: false")&&W.includes("permissions: {}")&&W.includes("if: always()")&&W.includes("if-no-files-found: error"));
  ck("fresh_root_agent797_only",R.includes('task["agentNumber"] == 797')&&!R.includes('task["agentNumber"] == 516')&&R.includes('task["owner"] == "bowen"')&&R.includes('task["taskId"] == activation["approved_task_id"]')&&R.includes('task["fence"] >= 1')&&R.includes('int(time.time() * 1000) < task["expiresAt"]'));
  ck("template_is_disabled_null",A.enabled===false&&A.activation_id===null&&A.approved_preparation_commit===null&&A.current_control_review_pin===null&&A.approved_task_id===null&&A.task===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&Object.values(I.authority).every(v=>v===null));
  ck("no_live_activation_in_candidate",!own(F,"ACTIVATION.json")&&own(F,"reference/actual233/ACTIVATION.json"));
  ck("runner_workflow_template_pins",A.approved_runner_sha256===H.fingerprint(R).sha256&&A.approved_workflow_sha256===H.fingerprint(W).sha256&&W.split(H.fingerprint(R).sha256).length-1===2&&A.physical_custody_sha256===H.fingerprint(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256);
  const FC=J("ORIGINAL233_FAILURE_CUSTODY.json"),AC=J("CURRENT_PREPARATION_ACCOUNTING.json"),REQ=J("ROOT_REVIEW_AND_ACTIVATION_REQUIREMENTS.json");
  ck("actual233_failed_identity",FC.run_id===52545538974&&FC.job_id===162574153765&&FC.head==="cd31ba0129f19ae26045630b5d9ba45247ee63a5"&&FC.artifact_id===18154497639&&FC.artifact_bytes===1470172&&FC.artifact_sha256==="36cf361ae7a05d8fa409b93c34547687759e5ee4d432e4cbc932983349a281cd");
  ck("failed_stages_not_accepted",FC.compile_returncode===1&&FC.replay==="UNRUN"&&FC.full_literal_audit==="UNRUN"&&FC.admitted===0);
  ck("unresolved233_whole_cost_not_zero",FC.leaf_seconds==="8.845073793"&&FC.leaf_added_to_accounting===false&&FC.leaf_is_not_whole_wrapper===true&&FC.whole_wrapper_seconds===null&&FC.complete_raw_receipt===null&&FC.whole_cost_unknown_not_zero===true);
  ck("raw6075_not_reconstructed",FC.source_log_bytes_read_by_hook===6075&&FC.rendered_excerpt_bytes===6074&&FC.raw_log===null&&FC.raw_log_reconstructed===false&&pin(F["reference/repair_source_peer/failure/ORIGINAL_COMPILE_HOOK.json"],FC.exact_hook));
  ck("accounting_frozen_honest",AC.known_lower_bound_seconds==="6108.5190491919926"&&AC.exact_total_seconds===null&&AC.old70705==="INTERRUPTED_UNKNOWN"&&AC.unknown_remainder==="UNQUANTIFIED"&&AC.fresh_activation_ledger===null&&AC.original233_leaf_added===false);
  ck("failure_custody_explicit_prerequisite",A.original233_recovery_dependency.disabled_while_unresolved===true&&A.original233_recovery_dependency.complete_receipt_pin===null&&A.original233_recovery_dependency.actual_whole_wrapper_seconds===null&&REQ.required_original233_custody.raw_full_receipt===null&&REQ.required_original233_custody.whole_wrapper_seconds===null&&REQ.native_or_controller_executed===false);
  ck("old_control_authority_reused_not_rerun",H.fingerprint(F["reference/original233_control_peer/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]).git_blob_sha1==="c011bdfba37f9163117648d57c587482db9fffbb");
  ck("author298_preserved_no_execution",J("RECOVERY_CUSTODY.json").comparisons.saved_current_author===298&&J("RECOVERY_CUSTODY.json").comparisons.current_suite_reexecution===0&&J("RECOVERY_CUSTODY.json").comparisons.native_controller_provider_helper_execution===0);
  return {schema:"p196-233repair01-independent-current-data-comparisons-v1",scope:"Current controls and complete custody only; no source proof or old suite execution",count:rows.length,pass:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,records:rows,failed_records:rows.filter(r=>!r.pass)};
}
