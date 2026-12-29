function reviewExactDeltas(files,H,record){
 const delta=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]);
 const cases=[["runner","history/original231_inputs/HOSTED_RUNNER.py","HOSTED_RUNNER.py",6],["workflow","history/original231_inputs/HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt",8]];
 const samePin=(raw,p)=>{const q=H.fingerprint(raw);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===p.git_blob_sha1;};
 for(const [kind,oldPath,newPath,count] of cases){
  const old=files[oldPath],cur=files[newPath],d=delta[kind];
  record(kind+":delta-shape",d.groups.length===count&&samePin(old,d.before)&&samePin(cur,d.after));
  let out=old;
  for(let k=0;k<d.groups.length;k++){const g=d.groups[k],n=out.split(g.before).length-1;record(kind+":forward-group:"+k,n===g.occurrences&&g.before!==g.after);out=out.split(g.before).join(g.after);}
  record(kind+":whole-forward",out===cur);
  let back=cur;
  for(let k=d.groups.length-1;k>=0;k--){const g=d.groups[k],n=back.split(g.after).length-1;record(kind+":inverse-group:"+k,n===g.occurrences);back=back.split(g.after).join(g.before);}
  record(kind+":whole-inverse",back===old);
 }
 const md=JSON.parse(files["EXACT_METADATA_DELTA.json"]);
 record("metadata:declared-counts",md.documents.length===9&&md.operation_count===433&&md.order_group_count===24&&md.documents.reduce((s,d)=>s+d.operations.length,0)===433&&md.documents.reduce((s,d)=>s+d.key_order_groups.length,0)===24);
 function apply(raw,doc,direction){
  let value=JSON.parse(raw);const from=direction==="forward"?"before":"after",to=direction==="forward"?"after":"before",ops=direction==="forward"?doc.operations:[...doc.operations].reverse();
  for(const op of ops){
   let parent=value;for(const k of op.path.slice(0,-1)){if(parent===null||typeof parent!=="object"||!Object.hasOwn(parent,k))throw Error("Missing path");parent=parent[k];}
   if(op.path.length===0){if(!op[from+"_present"]||H.canon(value)!==H.canon(op[from]))throw Error("Root preimage");value=op[to];continue;}
   const k=op.path.at(-1),present=Object.hasOwn(parent,k);
   if(present!==op[from+"_present"]||(present&&H.canon(parent[k])!==H.canon(op[from])))throw Error("Value preimage "+op.path.join("."));
   if(op[to+"_present"])parent[k]=JSON.parse(JSON.stringify(op[to]));else delete parent[k];
  }
  for(const o of [...doc.key_order_groups].sort((a,b)=>b.path.length-a.path.length)){
   let v=value;for(const k of o.path)v=v[k];const keys=o[to+"_keys"];
   if(H.canon(Object.keys(v).sort())!==H.canon([...keys].sort()))throw Error("Key set");
   const next=Object.fromEntries(keys.map(k=>[k,v[k]]));
   if(o.path.length===0)value=next;else{let p=value;for(const k of o.path.slice(0,-1))p=p[k];p[o.path.at(-1)]=next;}
  }
  return JSON.stringify(value,null,2)+"\n";
 }
 for(const d of md.documents){
  record("metadata:preimage-pin:"+d.path,samePin(files[d.before_path],d.before));
  record("metadata:current-pin:"+d.path,samePin(files[d.path],d.after));
  let fw=false,bw=false,error=null;try{fw=apply(files[d.before_path],d,"forward")===files[d.path];bw=apply(files[d.path],d,"inverse")===files[d.before_path];}catch(e){error=String(e);}
  record("metadata:whole-forward:"+d.path,fw,error);
  record("metadata:whole-inverse:"+d.path,bw,error);
 }
 return delta;
}

function reviewBindings(files,H,record){
 const input=JSON.parse(files["INPUT_BINDINGS.json"]),oldInput=JSON.parse(files["reference/original231/INPUT_BINDINGS.json"]);
 const reuse=JSON.parse(files["BASELINE_INPUT_REUSE_MAP.json"]),run=files["HOSTED_RUNNER.py"],old=files["history/original231_inputs/HOSTED_RUNNER.py"];
 const pinEqual=(raw,p)=>{const q=H.fingerprint(raw);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===p.git_blob_sha1;};
 record("inputs:67-path-and-pin-keys",Object.keys(input.pins).length===67&&H.canon(Object.keys(input.pins).sort())===H.canon(Object.keys(input.pin_paths).sort()));
 for(const [name,pin] of Object.entries(input.pins)){const path=input.pin_paths[name];record("input-pin:"+name,typeof files[path]==="string"&&pinEqual(files[path],pin),path);}
 record("baseline:36-complete-input-preimages",reuse.entries.length===36&&Object.keys(oldInput.pins).length===36);
 for(const row of reuse.entries){record("baseline-input:"+row.name,pinEqual(files[row.current_body_path],row)&&H.canon(oldInput.pins[row.name])===H.canon(Object.fromEntries(Object.entries(row).filter(([k])=>["bytes","sha256","git_blob_sha1","mode"].includes(k)))),row.current_body_path);}
 const line=(s,name)=>s.split("\n").find(x=>x.startsWith(name+" = "));
 const targetText=line(run,"TARGETS").slice(10),targets=JSON.parse(targetText),beforeTargets=JSON.parse(line(old,"TARGETS").slice(10));
 function pythonJSON(v){if(v===null||typeof v==="boolean")return false;if(Array.isArray(v))return v.every(pythonJSON);if(typeof v==="object")return Object.values(v).every(pythonJSON);return ["number","string"].includes(typeof v);}
 record("targets:valid-python-json-subset",pythonJSON(targets));
 record("targets:sole-current-module",targets.length===1&&targets[0].module==="OneEightLow111SmallFourFiniteExit");
 record("targets:all-input-copies-current",H.canon(targets)===H.canon(input.ordered_targets));
 const t=targets[0],q=JSON.parse(files["QUERY_EXPECTATIONS.json"]);
 const source=files["source/"+t.module+".lean.txt"],audit=files["source/"+t.module+"Audit.lean.txt"];
 record("target:source-raw-exact",pinEqual(source,{bytes:t.source_pin[0],sha256:t.source_pin[1],git_blob_sha1:t.source_git_sha1})&&t.source_git_sha1==="a1e97249ff152636b73c38f67d574e0e5677bf2e");
 record("target:whole-audit-exact",pinEqual(audit,{bytes:t.audit_pin[0],sha256:t.audit_pin[1],git_blob_sha1:t.audit_git_sha1})&&t.audit_git_sha1==="65c19c0485990942bab6c94a4d57dda036647a63");
 const cmds=s=>s.split("\n").map(x=>x.trim()).filter(x=>/^#(?:check|print axioms)\s/.test(x));
 for(const k of ["source_commands","source_queries","audit_commands","audit_queries","literal_declarations"]){record("query:unchanged:"+k,H.canon(t[k])===H.canon(beforeTargets[0][k]));}
 record("query:source-all-six",H.canon(cmds(source))===H.canon(t.source_commands)&&t.source_commands.length===6&&t.source_queries.length===6);
 record("query:audit-all-six",H.canon(cmds(audit))===H.canon(t.audit_commands)&&t.audit_commands.length===6&&t.audit_queries.length===6);
 record("query:inventory-doc",["source_commands","source_queries","audit_commands","audit_queries"].every(k=>H.canon(q[k])===H.canon(t[k]))&&q.full_literals===3&&t.literal_declarations===3);
 const sourceImports=source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),auditImports=audit.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 record("source:sole-accepted228-import",H.canon(sourceImports)===H.canon(["OneEightLow111SmallSurvivorSuccessor"])&&H.canon(sourceImports)===H.canon(t.source_imports));
 record("audit:sole-current-leaf-import",H.canon(auditImports)===H.canon([t.module])&&H.canon(auditImports)===H.canon(t.audit_imports));
 const peer=JSON.parse(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]);
 record("source:current-genuine-authority",pinEqual(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"],input.pins.source_peer)&&t.source_review_blob===input.pins.source_peer.git_blob_sha1&&pinEqual(source,peer.candidate.source)&&pinEqual(audit,peer.candidate.audit)&&peer.current_result.comparisons===176&&peer.current_result.proof_interface_assessments===18&&peer.current_result.failed===0);
 record("source:review-not-native",peer.status==="PASS_SOURCE_ONLY_CURRENT_PRIVATE_HELPER_REFACTOR_NATIVE_REQUIRED"&&JSON.parse(files["CURRENT_SOURCE_AUTHORITY.json"]).current_native_admission===null);
 return targets;
}

function reviewClosureAuthority(files,H,record){
 const run=files["HOSTED_RUNNER.py"],old=files["history/original231_inputs/HOSTED_RUNNER.py"],input=JSON.parse(files["INPUT_BINDINGS.json"]),a=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const manifest=JSON.parse(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),identity=JSON.parse(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]),graph=JSON.parse(files["SOURCE_IMPORT_CLOSURE.json"]),oldGraph=JSON.parse(files["history/original231_inputs/SOURCE_IMPORT_CLOSURE.json"]);
 const selected=JSON.parse(run.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
 record("count:recorded52",identity.objects.length===52&&new Set(identity.objects.map(x=>x.module)).size===52&&run.includes('len(recorded) == 52')&&input.count_joins.historical===52);
 record("count:selected36",selected.length===36&&new Set(selected).size===36&&run.includes('len(SELECTED_PROVIDERS) == 36')&&input.count_joins.selected===36);
 record("count:carriers36",manifest.objects.length===36&&new Set(manifest.objects.map(x=>x.module)).size===36&&run.includes('len(carriers) == 36')&&input.count_joins.carriers===36);
 record("count:restored36",run.includes('require(len(self.provider_paths) == 36,')&&input.count_joins.restored===36);
 record("count:finalized36",run.includes('len(self.report["restored_accepted_objects"]) == 36)')&&input.count_joins.finalized===36);
 record("count:authority36",a.provider_restoration.accepted_modules===36&&run.includes('"accepted_modules": 36,')&&input.count_joins.authority===36);
 record("closure:all36-selection-copies",H.canon(selected)===H.canon(input.provider_selection.selected36)&&H.canon(selected)===H.canon(graph.topological_order)&&H.canon([...selected].sort())===H.canon(manifest.objects.map(x=>x.module).sort()));
 record("closure:original-import-graph-exact",H.canon(graph.accepted_imports)===H.canon(oldGraph.accepted_imports)&&H.canon(manifest.accepted_imports)===H.canon(graph.accepted_imports));
 const visits=new Set(),visiting=new Set();let invalid=false;function visit(n){if(n==="Std")return;if(visiting.has(n)){invalid=true;return;}if(visits.has(n))return;if(!Object.hasOwn(graph.accepted_imports,n)){invalid=true;return;}visiting.add(n);for(const dep of graph.accepted_imports[n])visit(dep);visiting.delete(n);visits.add(n);}
 visit("OneEightLow111SmallSurvivorSuccessor");
 record("closure:exact-minimal-reachable36",!invalid&&visits.size===36&&selected.every(n=>visits.has(n)));
 record("closure:topological-order",selected.every((n,i)=>graph.accepted_imports[n].every(dep=>dep==="Std"||selected.indexOf(dep)>=0&&selected.indexOf(dep)<i)));
 record("closure:parts72-bytes81937768",manifest.objects.reduce((s,o)=>s+o.parts.length,0)===72&&manifest.objects.reduce((s,o)=>s+o.expected_object.bytes,0)===81937768&&graph.encoded_parts===72&&graph.total_object_bytes===81937768);
 record("closure:complete-disabled-unresolved-empty",manifest.complete===true&&manifest.unresolved.length===0&&manifest.activation_enabled===false);
 const byModule=Object.fromEntries(identity.objects.map(x=>[x.module,x]));
 for(const o of manifest.objects){const id=byModule[o.module];record("provider-identity:"+o.module,!!id&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>o.expected_object[k]===id[k])&&id.binding_match===true&&id.symlink===false);}
 record("closure:no-leaf-or-diagnostic-object",!selected.includes("OneEightLow111SmallFourFiniteExit")&&!manifest.objects.some(o=>/diagnostic/i.test(o.module))&&input.provider_selection.diagnostic_marked_object_selected===false&&input.provider_selection.original_failed231_object_selected===false);
 record("provider:no-recompile-or-replay",a.provider_restoration.provider_compile_count===0&&a.provider_restoration.provider_replay_count===0&&input.provider_selection.provider_compile_replay_allowed===false);
 record("authority:all-operative-input-slots-null",Object.values(input.authority).every(v=>v===null));
 record("authority:template-disabled",a.enabled===false&&a.status==="DISABLED_PENDING_GENUINE_CURRENT_CONTROL_REVIEW_FRESH_ROOT797_AUTHORITY_AND_CURRENT_ACCOUNTING");
 record("authority:activation-claim-review-null",["activation_id","approved_preparation_commit","approved_task_id","task","current_control_review_pin"].every(k=>a[k]===null));
 record("authority:all-dedup-null",Object.values(a.deduplication).every(v=>v===null));
 record("authority:exact-Root797",input.required_actual_actor.owner==="bowen"&&input.required_actual_actor.agentNumber===797&&a.required_actual_actor.agentNumber===797&&run.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 record("authority:fresh-fence-lease-null",["task","fence","expiresAt"].every(k=>input.required_actual_actor[k]===null&&a.required_actual_actor[k]===null));
 record("authority:current-ledger-null",a.prior_accounting.all_column50_known_lower_bound_seconds===null&&input.accounting.current_operative_ledger===null);
 record("authority:exact-total-unknown-retained",a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&a.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 record("resource:baseline-exact",H.canon(input.resources)===H.canon(JSON.parse(files["reference/original231/INPUT_BINDINGS.json"]).resources)&&H.canon(a.limits)===H.canon(input.resources)&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30);
 record("resource:exact-envelope",H.canon(input.resources)===H.canon({memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1}));
 const wf=files["HOSTED_WORKFLOW.yml.txt"];
 record("workflow:only-current-push-scope",wf.includes('permissions: {}')&&wf.includes('      - research/checkpoints/small-four-finite-high-exit-core-hosted231-repair01/ACTIVATION.json')&&wf.includes('      - p196-custody/f86-v163-recovery')&&wf.includes("cancel-in-progress: false"));
 record("workflow:outer-bounds-and-raw-artifacts",wf.includes("timeout-minutes: 14")&&wf.includes("timeout-minutes: 13")&&wf.includes("if: always()")&&wf.includes("retention-days: 90")&&wf.includes("compression-level: 0")&&wf.includes("if-no-files-found: error"));
 record("workflow:current-runner-and-template-pins",a.approved_runner_sha256===H.fingerprint(run).sha256&&a.approved_workflow_sha256===H.fingerprint(wf).sha256&&wf.split(H.fingerprint(run).sha256).length-1===2);
 record("authority:one-target-three-full-literals",a.maximum_new_targets===1&&H.canon(a.target_order)===H.canon(["OneEightLow111SmallFourFiniteExit"])&&input.ordered_targets[0].literal_declarations===3);
}

function reviewProtectedHistory(files,H,record){
 const r=files["HOSTED_RUNNER.py"],o=files["history/original231_inputs/HOSTED_RUNNER.py"],d=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]);
 function span(s,a,b){const start=s.indexOf(a);if(start<0)throw Error(a);const end=b?s.indexOf(b,start+a.length):s.length;if(end<start)throw Error(b);return s.slice(start,end);}
 const spans=[
 ["closure-validation","def validate_closed_manifest(","\ndef parse_queries("],
 ["query-parser","def parse_queries(","\nclass Run"],
 ["budget-accounting","    def save(","\n    def remaining("],
 ["download","    def download(","\n    def native_environment("],
 ["environment","    def native_environment(","\n    def stop_group("],
 ["subprocess-stage","    def stage(","\n    def fetch_source("],
 ["restore-providers","    def restore_providers(","\n    def execute("],
 ["three-gate-execution","    def execute(","\n    def finalize("],
 ["leaf-error-hook","def emit_leaf_failure_excerpt(","\ndef emit_public_admitted_evidence("],
 ["optional-public-helper","def emit_public_admitted_evidence(","\ndef main("],
 ["main-finalize-placement","def main(",null]];
 for(const [label,a,b] of spans)record("protected-exact:"+label,span(r,a,b)===span(o,a,b));
 const schema=d.runner.groups.find(x=>x.label==="current native receipt schema"),success=d.runner.groups.find(x=>x.label==="current success label"),approval=d.runner.groups.find(x=>x.label==="fresh activation status");
 record("protected:report-init-only-schema",span(r,"    def __init__(","\n    def save(").split(schema.after).join(schema.before)===span(o,"    def __init__(","\n    def save("));
 record("protected:finalization-only-success-label",span(r,"    def finalize(","\ndef validate_activation(").split(success.after).join(success.before)===span(o,"    def finalize(","\ndef validate_activation("));
 record("protected:activation-only-scope-label",span(r,"def validate_activation(","\ndef emit_leaf_failure_excerpt(").split(approval.after).join(approval.before)===span(o,"def validate_activation(","\ndef emit_leaf_failure_excerpt("));
 record("helper:exact-approved-original",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
 record("hook:exact-approved-original",H.fingerprint(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
 const history=JSON.parse(files["CLOSED_231_FAILURE_HISTORY.json"]),a=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const events=[
 ["original231","failure/original231/LEAN_VERIFICATION.redacted.json","625078345715","625.078345715","FAILED_PARTIAL_0_ADMITTED","true"],
 ["first_preleaf","failure/preleaf231diag1/LEAN_VERIFICATION.original-public.json","20164131664","20.164131664","DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED","null"],
 ["diagnostic_retry","failure/diagnostic231transport02/LEAN_VERIFICATION.redacted.json","634730527989","634.730527989","DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED","true"]];
 for(const [name,path,ns,seconds,status,runtime] of events){
  const raw=files[path],pin=H.fingerprint(raw),e=history[name];
  record("failure-receipt-pin:"+name,pin.git_blob_sha1===e.complete_public_receipt.git_blob_sha1&&pin.sha256===e.complete_public_receipt.sha256&&pin.bytes===e.complete_public_receipt.bytes);
  const exactLine=s=>raw.split("\n").includes(s);
  record("failure-opaque-cost:"+name,exactLine('  "current_runner_charge_ns": '+ns+',')&&exactLine('  "current_runner_charge_seconds": "'+seconds+'",'));
  record("failure-no-admission:"+name,exactLine('  "accepted_modules": [],')&&exactLine('  "status": "'+status+'",')&&exactLine('  "runtime_inputs_unchanged": '+runtime+','));
  record("failure-charge-history-once:"+name,e.whole_original_charge_seconds===seconds||e.whole_original_wrapper_seconds===seconds||e.whole_seconds===seconds||e.whole_wrapper_seconds===seconds);
  record("failure-template-receipt-retained:"+name,a.prior_accounting.historical_evidence.some(x=>x.git_blob_sha1===pin.git_blob_sha1&&x.whole_seconds===seconds&&x.counted_once===true));
 }
 record("failure-distinct-complete-history",history.events_distinct===true&&history.all_three_already_counted_once===true&&history.leaf_charges_not_added_again===true&&history.raw_native_receipts_preserved_opaque===true);
 record("failure-no-diagnostic-object-credit",history.diagnostic_retry.marked_object_reusable===false&&history.first_preleaf.runtime_inputs_unchanged===null&&history.current_new_native_admission===null);
 const accounting=JSON.parse(files["CURRENT_PREPARATION_ACCOUNTING.json"]),late=JSON.parse(files["LATE_ROOT236_CLOSED_OBSERVATION.json"]);
 record("accounting:frozen-observation-not-operative",accounting.known_lower_bound_seconds==="7607.8796927499926"&&accounting.current_operative_ledger===null&&accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN");
 record("accounting:late236-reported-separately",late.new_Root_known_lower==="7638.6378165889926"&&late.original_observed_lower==="7607.8796927499926"&&late.original_frozen_controls_and_metadata_unchanged===true&&late.operative_ledger===null);
 const baseline=JSON.parse(files["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]),peer=JSON.parse(files["reference/original231/CURRENT_CONTROL_REVIEW.json"]);
 record("baseline:actual-original231-three-gate-engine",baseline.actual_run===52538384018&&baseline.actual_head==="4dc14ebd313e94c5a01eec0aac34a47b38b7ef69"&&baseline.full_runner.git_blob_sha1===H.fingerprint(o).git_blob_sha1&&baseline.original_complete_three_gate_engine===true&&baseline.diagnostic_mode_used_as_admission_baseline===false);
 record("baseline:retained-genuine-control-authority",peer.approved_runner.git_blob_sha1===baseline.full_runner.git_blob_sha1&&peer.current_independent_comparisons===509&&peer.manual_assessments===16&&peer.current_failed===0);
}

function verifyCurrent231r1(candidateCarrierText,standaloneIndexText,H){
 const carrier=JSON.parse(candidateCarrierText),origin=JSON.parse(standaloneIndexText),files=carrier.files,checks=[];
 const record=(id,pass,evidence=null)=>{if(checks.some(x=>x.id===id))throw Error("Duplicate review observation "+id);checks.push({id,pass,evidence});};
 for(const row of carrier.manifest){const raw=files[row.path],p=typeof raw==="string"?H.fingerprint(raw):{};record("whole-carrier:"+row.path,typeof raw==="string"&&p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1,row.path);}
 for(const row of origin.members){const p=H.fingerprint(files[row.path]);record("standalone-index:"+row.path,p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1&&row.origin.blob_sha===row.git_blob_sha1,row.path);}
 reviewExactDeltas(files,H,record);
 reviewBindings(files,H,record);
 reviewClosureAuthority(files,H,record);
 reviewProtectedHistory(files,H,record);
 const history=JSON.parse(files["CLOSED_231_FAILURE_HISTORY.json"]);
 record("failure:three-explicit-counted-once-flags",["original231","first_preleaf","diagnostic_retry"].every(k=>history[k].counted_once===true));
 return {comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
